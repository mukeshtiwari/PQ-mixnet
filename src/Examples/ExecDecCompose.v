(* ExecDecCompose.v

   The extracted verifier of the decryption proof, composed with
   Theorem 7.1. The counterpart of ExecCompose.v.

   Theorem 7.1 (dec_theorem_7_1, DecFinal.v) counts the challenge tuples
   at which a prover of the interactive model is accepted: functions
   GGG, stratG, zsG, GGT, stratT, zsT, muO, ubO, pvBO, pvSO of the
   challenges and a committed word matrix X. The extracted back end
   xdec_back (ExecDec.v) checks one record.

   agreesD f: the record f is the transcript of the model prover at the
   challenge tuple of f, and its opened entries are those of X on the
   queried columns.

   Theorem xdec_back_RealAccD: if f agrees with the prover and xdec_back
   accepts f, the event RealAccD of Theorem 7.1 holds at the challenge
   tuple of f.

   Theorem xdec_compose: if the tables extracted from X are not a witness,
   the challenge tuples for which some record agreeing with the prover is
   accepted by xdec_back number at most

       dec_bound * |O| + open_bound * |Omega_dec|.

   Theorem xdec_compose_merkle: the same bound for the challenge tuples at
   which the whole extracted verifier accepts (parser on a byte string,
   xdec_front with its Merkle checks, back end), the messages agree with
   the prover (agreesD_msgs), the two roots are the Merkle roots of
   committed salted columns whose entries define X, and no pair of SHA-256
   inputs computed from the run is a collision. The hypothesis on the
   opened entries (agreesD_cols) is then proven (dcols_from_merkle).

   Proximity (HproxB, HproxS): proven in regime Delta = 3 (pn = e + 2,
   3 e < n - k + 1), assumed in regime Delta = 2.

   Still outside: Fiat-Shamir as a random oracle, and the probability that
   a run hits a SHA-256 collision. *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import Counting Card LogDer Mle Negacyclic Bgv Proximity ReedSolomon Opening MatQueries OpenSound SlotKinds OpenClaims Sumcheck SumcheckSound CubeIndex RowLayout ZeroTest DecSound DecLayout DecFinal MixAgree DecAgree.
From Examples Require Import ConcreteField ExecField ExecSumcheck ExecHash ExecClaims ExecOpen ExecPublic ExecDerive ExecVerify ExecDec ExecBind.
From Examples Require ExecDecRelation.
Import ListNotations.
Local Open Scope list_scope.

Section DecCompose.

  Variables n1 ell lo1 kd base : nat.
  Variables (kB nB kS nS : nat) (omB omS : Z).
  Variables (pplain off : Z).
  Variables (a b : list Z) (us ts : list (list Z)).

  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation tau := (2 ^ ell)%nat.
  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation SO := (SOX n1 ell lo1 kd).
  Local Abbreviation rw := (rwX n1 ell lo1).

  Variable lf : list Fq2.
  Variables eb es : nat.

  (* the statement at GF(q^2) *)
  Definition aDF : list Fq2 := map to_F (aDX a).
  Definition bDF : list Fq2 := map to_F (bDX b).
  Definition ppDF : Fq2 := to_F (bx pplain).
  Definition offDF : Fq2 := to_F (bx off).
  Definition usM (i : nat) : list Fq2 := map to_F (nth i (usX us) []).
  Definition tsM : nat -> list Fq2 := tsF (tsX ts).
  Local Abbreviation phiR := (@rangep Fq2 fzero fone fadd fmul fopp base).
  Local Abbreviation omBF := (to_F (bx omB)).
  Local Abbreviation omSF := (to_F (bx omS)).

  (* the prover of the model *)
  Variable X : nat -> nat -> Fq2.
  Variable GGG : @ThT Fq2 -> Fq2.
  Variables stratG zsG : @ThT Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> list Fq2.
  Variable GGT : @P2 Fq2 -> Fq2.
  Variables stratT zsT : @P2 Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> list Fq2.
  Variable muO : @WD Fq2 -> list Fq2 -> Fq2.
  Variable ubO : @WD Fq2 -> list Fq2 -> @cgT Fq2 -> nat -> list Fq2.
  Variables pvBO pvSO : @WD Fq2 -> list Fq2 -> @cgT Fq2 -> list Fq2.

  (* the tables extracted from the committed words *)
  Local Abbreviation dtsx := (@DecFinal.dts Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell kd lo1 omBF omSF nB kB eb nS kS es X).
  Local Abbreviation stabx := (@DecFinal.stab Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell kd lo1 SO omBF omSF nB kB eb nS kS es X).
  Local Abbreviation etabx := (@DecFinal.etab Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell kd lo1 SO omBF omSF nB kB eb nS kS es X).

  (* the challenge tuple of a record *)
  Definition wOfD (f : dfront) : @WD Fq2 :=
    wD (dth f) (dth1 f) (dth2 f) (dtz f) (dkG f) (drz f) (dtt f) (dkT f) (drt f).
  Definition kpOfD (f : dfront) : list Fq2 := map to_F (dkp f).
  Definition cgOfD (f : dfront) : @cgT Fq2 := (to_F (dc f), (map to_F (dgB f), map to_F (dgS f))).
  Definition oOfD (f : dfront) : @DecFinal.OT Fq2 := (kpOfD f, (cgOfD f, (dJB f, dJS f))).

  (* the round polynomials that the record encodes *)
  Definition recG (f : dfront) := stratGF kd (dkG f) (drz f) (dGG f) (dmG f).
  Definition recT (f : dfront) := stratTF (dkT f) (drt f) (dGT f) (dmT f).

  (* the record is the transcript of the prover at its challenge tuple: the messages ... *)
  Definition agreesD_msgs (f : dfront) : Prop :=
    let w := wOfD f in
    (GGG (wTh w) = to_F (dGG f) /\ GGT (fst w) = to_F (dGT f)) /\
    (forall k, (k < length (wrG w))%nat ->
       stratG (wTh w) (wcG w) (firstn k (wrG w)) = recG f (wTh w) (wcG w) (firstn k (wrG w))) /\
    (forall k, (k < length (wrT w))%nat ->
       stratT (fst w) (wcT w) (firstn k (wrT w)) = recT f (fst w) (wcT w) (firstn k (wrT w))) /\
    (zsG (wTh w) (wcG w) (wrG w) = map to_F (dzG f) /\ zsT (fst w) (wcT w) (wrT w) = map to_F (dzT f)) /\
    (muO w (kpOfD f) = to_F (dmu f) /\
     pvBO w (kpOfD f) (cgOfD f) = map to_F (dpvB f) /\ pvSO w (kpOfD f) (cgOfD f) = map to_F (dpvS f) /\
     forall v, In v [1; 2; 3; 4; 5]%nat -> ubO w (kpOfD f) (cgOfD f) v = map to_F (dub f v)).

  (* ... and the opened entries are the committed words on the queried columns *)
  Definition agreesD_cols (f : dfront) : Prop :=
    (forall i j, (i < SO)%nat -> In j (dJB f) -> X i j = to_F (dXe f i j)) /\
    (forall i j, (SO <= i)%nat -> In j (dJS f) -> X i j = to_F (dXe f i j)).

  Definition agreesD (f : dfront) : Prop := agreesD_msgs f /\ agreesD_cols f.

  Local Abbreviation back := (xdec_back n1 ell lo1 kd base kB nB kS nS omB omS pplain off a b us ts).

  Local Abbreviation AccOwD :=
    (@DecFinal.AccOw Fq2 fzero fone fadd fmul fsub fopp finv Fq2_dec lf aDF bDF ppDF offDF n1 ell base kd usM tsM phiR
                     ftg lo1 SO omBF omSF nB kB eb nS kS es X GGG stratG zsG GGT stratT zsT muO ubO pvBO pvSO).

  Local Abbreviation RealAccDM :=
    (@RealAccD Fq2 fzero fone fadd fmul Fq2_dec dtsx stabx etabx GGG stratG zsG GGT stratT zsT
               (@DecFinal.OT Fq2) AccOwD).

  Lemma dG_eq : map (degZ m base) (seq 0 m) = dGX n1 ell base.
  Proof. unfold dGX. apply map_ext. intro i. unfold ZeroTest.degZ. destruct (Nat.eqb (S i) m); lia. Qed.
  Lemma dT_eq : map (degZ n1 3) (seq 0 n1) = dTX n1.
  Proof. unfold dTX. apply map_ext. intro i. unfold ZeroTest.degZ. destruct (Nat.eqb (S i) n1); reflexivity. Qed.

  Theorem xdec_back_RealAccD : forall f, agreesD f -> back f = true -> RealAccDM (wOfD f, oOfD f).
  Proof.
    intros f hag h.
    destruct (xdec_back_sound n1 ell lo1 kd base kB nB kS nS omB omS pplain off a b us ts f dtsx stabx etabx
                (@DecFinal.dts_len Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell kd lo1 omBF omSF nB kB eb nS kS es X) h)
      as (vals & e1 & e2 & e3 & e4).
    assert (hl := h). unfold xdec_back in hl. apply andb_true_iff in hl. destruct hl as [hl _].
    unfold dlengths_ok in hl. repeat rewrite andb_true_iff in hl.
    destruct hl as ((((hz & ht) & h2) & h1) & h0).
    apply Nat.eqb_eq in hz, ht, h2, h1, h0.
    destruct hag as (((gG & gT) & sG & sT & (aG & aT) & (amu & apB & apS & aub)) & aXB & aXS).
    cbv zeta in gG, gT, sG, sT, aG, aT, amu, apB, apS, aub, aXB, aXS.
    unfold DecSound.RealAccD. cbn [fst snd]. split.
    + unfold PreAccDF in e2.
      refine (proj2 (PreAccD_agree (Fdec := Fq2_dec) (sub := fsub) (opp := fopp) (inv := finv) dtsx stabx etabx GGG _ stratG zsG _ _ GGT _ stratT zsT _ _
                       (wOfD f) gG gT sG sT aG aT) e2).
    + assert (hvals : @DecFinal.valsW Fq2 fzero fone fadd fmul fsub fopp finv Fq2_dec lf bDF ppDF offDF n1 ell kd tsM phiR
                        lo1 SO omBF omSF nB kB eb nS kS es X GGG stratG zsG GGT stratT zsT (wOfD f) = map to_F vals).
      { rewrite e1. unfold DecFinal.valsW, valsDF.
        exact (valsD_agree (Fdec := Fq2_dec) (sub := fsub) (opp := fopp) (inv := finv) dtsx stabx etabx phiR _ _
                 GGG _ stratG zsG _ _ GGT _ stratT zsT _ _ (wOfD f) gG gT sG sT aG aT). }
      assert (lpt : length (map to_F (ptX f)) = m) by (unfold ptX; rewrite length_map, length_app; lia).
      assert (l2 : length (map to_F (dth2 f)) = n1) by (rewrite length_map; exact h2).
      assert (lz : length (map to_F (drz f)) = m) by (rewrite length_map; exact hz).
      assert (lt' : length (map to_F (drt f)) = n1) by (rewrite length_map; exact ht).
      assert (hcls : @DecFinal.clsW Fq2 fzero fone fadd fmul fsub fopp aDF ppDF n1 ell base kd usM ftg lo1 SO (wOfD f)
                     = map (map tF) (clsX n1 ell lo1 kd base pplain a us f)).
      { rewrite e3. unfold DecFinal.clsW, DecFinal.dG, DecFinal.dT. rewrite dG_eq, dT_eq. reflexivity. }
      assert (hLt : forall v, @DecFinal.LtW Fq2 fzero fone fadd fmul fsub n1 ell lo1 (wOfD f) v
                              = map to_F (LtX lo1 f v)).
      { intro v. unfold DecFinal.LtW, LtX, LtD, ptX.
        cbn [wOfD wD DecSound.wTh DecSound.wrG fst snd].
        destruct (Nat.eqb v 1); rewrite to_F_lo_vec; [rewrite length_app, h1, h0 | rewrite hz]; reflexivity. }
      assert (hterms : forall cl t,
                In cl (@DecFinal.clsW Fq2 fzero fone fadd fmul fsub fopp aDF ppDF n1 ell base kd usM ftg lo1 SO (wOfD f)) ->
                In t cl -> @term_ok Fq2 n1 ell lo1 SO kd t).
      { intros cl t hcl ht'. rewrite hcls, e3 in hcl.
        exact (@claimsD_terms Fq2 fzero fone fadd fmul fsub fopp ftg n1 ell lo1 SO kd base _ _ _ _ _ _ _ _ _
                 lpt l2 lz lt' (eq_trans (length_map _ _) (length_seq _ _)) (eq_trans (length_map _ _) (length_seq _ _))
                 cl t hcl ht'). }
      assert (hrowsB : forall v i, In v [1; 2]%nat ->
                In i (map fst (@mcbD Fq2 fone n1 ell kd ftg lo1 SO v)
                      ++ map fst (@cbk Fq2 fone fmul kindD (frowD SO) (kpOfD f)
                                    (@DecFinal.clsW Fq2 fzero fone fadd fmul fsub fopp aDF ppDF n1 ell base kd usM ftg lo1 SO (wOfD f)) v)) ->
                (i < SO)%nat).
      { intros v i hin hi. apply in_app_or in hi. destruct hi as [hi | hi].
        + cbn in hin. destruct hin as [<- | [<- | []]]; unfold DecFinal.mcbD in hi; cbn [map fst In] in hi;
            destruct hi as [<- | [<- | []]]; unfold SOX, rwX, DecLayout.rwD; lia.
        + apply cbk_rows in hi. destruct hi as [[hk _] | (cl & t & hcl & ht' & es' & er)].
          - cbn in hin. destruct hin as [<- | [<- | []]]; discriminate.
          - destruct (hterms cl t hcl ht')
              as [[e (d & j & hd & hj & er')] | [[e (d & j & hd & hj & er')] | [[e _] | [[e _] | [e _]]]]].
            * rewrite <-er, er'. unfold SOX, rwX. nia.
            * rewrite <-er, er'. unfold SOX, rwX. nia.
            * rewrite e in es'. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate.
            * rewrite e in es'. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate.
            * rewrite e in es'. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate. }
      assert (hrowsS : forall v i, In v [3; 4; 5]%nat ->
                In i (map fst (@mcbD Fq2 fone n1 ell kd ftg lo1 SO v)
                      ++ map fst (@cbk Fq2 fone fmul kindD (frowD SO) (kpOfD f)
                                    (@DecFinal.clsW Fq2 fzero fone fadd fmul fsub fopp aDF ppDF n1 ell base kd usM ftg lo1 SO (wOfD f)) v)) ->
                (SO <= i)%nat).
      { intros v i hin hi. apply in_app_or in hi. destruct hi as [hi | hi].
        + cbn in hin. destruct hin as [<- | [<- | [<- | []]]]; unfold DecFinal.mcbD in hi; cbn [map fst In] in hi;
            destruct hi as [<- | [<- | []]]; lia.
        + apply cbk_rows in hi. destruct hi as [[hk ->] | (cl & t & hcl & ht' & es' & er)].
          - unfold DecLayout.frowD, DecLayout.rS, DecLayout.rE, DecLayout.rMd.
            destruct (Nat.eqb v 3); [lia |]. destruct (Nat.eqb v 4); lia.
          - destruct (hterms cl t hcl ht')
              as [[e _] | [[e _] | [[e er'] | [[e er'] | [e er']]]]].
            * rewrite e in es'. subst v. cbn in hin. destruct hin as [hh | [hh | [hh | []]]]; discriminate.
            * rewrite e in es'. subst v. cbn in hin. destruct hin as [hh | [hh | [hh | []]]]; discriminate.
            * rewrite <-er, er'. unfold DecLayout.rS. lia.
            * rewrite <-er, er'. unfold DecLayout.rE. lia.
            * rewrite <-er, er'. unfold DecLayout.rMd. lia. }
      unfold DecFinal.AccOw, oOfD. cbn [fst snd]. rewrite hvals.
      refine (AccO_agree _ _ _ _ _ (fun i j => to_F (dXe f i j)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ (dJB f, dJS f) amu apB apS _ _ _ _ _ e4).
      - intros v hin. split; [exact (aub v hin) |]. split; [| split].
        * rewrite hcls. unfold SlotKinds.Lk. destruct (kindD v); [reflexivity | apply hLt].
        * rewrite hcls. reflexivity.
        * cbn in hin. destruct hin as [<- | [<- | [<- | [<- | [<- | []]]]]]; cbn; unfold pairF; cbn [fst snd];
            rewrite to_F_one, to_F_tg; reflexivity.
      - intros j hj. cbn [fst] in hj. unfold DecFinal.xmpB, xmpBX. rewrite to_F_add, to_F_mul, to_F_tg.
        rewrite !aXB; try exact hj; try (unfold SOX, rwX, DecLayout.rwD in *; lia). reflexivity.
      - intros j hj. cbn [snd] in hj. unfold DecFinal.xmpS, xmpSX. rewrite to_F_add, to_F_mul, to_F_tg.
        rewrite !aXS; try exact hj; try lia. reflexivity.
      - intros i j hj [hi | (v & hvv & hi)]; cbn [fst] in hj; apply aXB; try exact hj.
        * unfold DecFinal.rwsB in hi; unfold rwsBX in hi. apply in_seq in hi. unfold SOX, rwX, DecLayout.rwD in *. lia.
        * exact (hrowsB v i hvv hi).
      - intros i j hj [hi | (v & hvv & hi)]; cbn [snd] in hj; apply aXS; try exact hj.
        * unfold DecFinal.rwsS in hi; unfold rwsSX in hi. apply in_map_iff in hi. destruct hi as (x & <- & _).
          unfold SOX, rwX, DecLayout.rwD in *. lia.
        * exact (hrowsS v i hvv hi).
  Qed.

  (* ------------------------------------------------------------------ *)
  (* composition with Theorem 7.1 *)

  Hypothesis Hnd : NoDup lf.
  Hypothesis Hall : forall x : Fq2, In x lf.
  Variables nqB nqS pnb pns : nat.
  Hypothesis Hn1 : (1 <= n1)%nat.

  Hypothesis HkB : (kB <= nB)%nat.
  Hypothesis HkS : (kS <= nS)%nat.
  Hypothesis HnodesB : forall i j, (i < nB)%nat -> (j < nB)%nat ->
    @pw Fq2 fone fmul omBF i = @pw Fq2 fone fmul omBF j -> i = j.
  Hypothesis HnodesS : forall i j, (i < nS)%nat -> (j < nS)%nat ->
    @pw Fq2 fone fmul omSF i = @pw Fq2 fone fmul omSF j -> i = j.
  Hypothesis HeB : (2 * eb < nB - kB + 1)%nat.
  Hypothesis HeS : (2 * es < nS - kS + 1)%nat.
  Local Abbreviation codeB := (@rs_code Fq2 fzero fone fadd fmul omBF nB kB).
  Local Abbreviation codeS := (@rs_code Fq2 fzero fone fadd fmul omSF nS kS).
  Local Abbreviation piF := (@pi Fq2 fzero fadd fmul).
  (* Lemma 4.2 for the big matrix. In regime Delta = 3 (pnb = eb + 2 and 3 eb < nB - kB + 1) it is
     proven (rs_prox_affine); otherwise (Delta = 2) it is the cited proximity gap, assumed. *)
  Hypothesis HproxB : (pnb = (eb + 2)%nat /\ (3 * eb < nB - kB + 1)%nat /\ (eb + 1 < length lf)%nat) \/
    (forall (mw : nat -> Fq2) (rows : list (nat -> Fq2)) (cl : list Fq2 -> bool),
      (forall g, cl g = true -> close nB eb codeB (piF mw rows g)) ->
      (pnb * length lf ^ length rows < length (filter cl (all_lists lf (length rows))) * length lf)%nat ->
      exists (E : list nat) (cm : nat -> Fq2) (cs : list (nat -> Fq2)),
        (length E <= eb)%nat /\ codeB cm /\ agree_out nB E mw cm /\
        Forall2 (fun r c => codeB c /\ agree_out nB E r c) rows cs).
  (* Lemma 4.2 for the small matrix. In regime Delta = 3 (pns = es + 2 and 3 es < nS - kS + 1) it is
     proven (rs_prox_affine); otherwise (Delta = 2) it is the cited proximity gap, assumed. *)
  Hypothesis HproxS : (pns = (es + 2)%nat /\ (3 * es < nS - kS + 1)%nat /\ (es + 1 < length lf)%nat) \/
    (forall (mw : nat -> Fq2) (rows : list (nat -> Fq2)) (cl : list Fq2 -> bool),
      (forall g, cl g = true -> close nS es codeS (piF mw rows g)) ->
      (pns * length lf ^ length rows < length (filter cl (all_lists lf (length rows))) * length lf)%nat ->
      exists (E : list nat) (cm : nat -> Fq2) (cs : list (nat -> Fq2)),
        (length E <= es)%nat /\ codeS cm /\ agree_out nS E mw cm /\
        Forall2 (fun r c => codeS c /\ agree_out nS E r c) rows cs).

  (* the degree bounds on the prover's round polynomials *)
  Hypothesis HmsgG : forall p c4 pre, (length (stratG p c4 pre) <= S (degZ m base (length pre)))%nat.
  Hypothesis HmsgT : forall p c4 pre, (length (stratT p c4 pre) <= S (degZ n1 3 (length pre)))%nat.

  Definition extracted_dec_witness : Prop :=
    @is_dec_witness Fq2 fzero fone fadd fmul fsub fopp aDF bDF ppDF offDF n1 ell base usM tsM dtsx stabx etabx phiR.

  (* the integer range step of Theorem 7.1 for the extracted witness: every noise coefficient is the
     image of an integer in [-off, base^kd - off), unique when base^kd <= q (ExecDecRelation.v) *)
  Theorem extracted_noise_int : extracted_dec_witness -> forall i x,
    exists z, (- off <= z < Z.of_nat (base ^ kd) - off)%Z
      /\ @Ecoef Fq2 fzero fone fadd fmul fsub offDF n1 ell base dtsx i x = to_F (bx z)
      /\ ((Z.of_nat (base ^ kd) <= Q)%Z -> forall z', (- off <= z' < Z.of_nat (base ^ kd) - off)%Z ->
            to_F (bx z') = to_F (bx z) -> z' = z).
  Proof.
    intros hw i x.
    assert (hl : length dtsx = kd) by (unfold DecFinal.dts, DecLayout.dtsT; rewrite length_map, length_seq; reflexivity).
    destruct (ExecDecRelation.range_int n1 ell base Hn1 off aDF bDF ppDF usM tsM dtsx stabx etabx hw i x) as (z & hz & ez).
    rewrite hl in hz. exists z. split; [exact hz | split; [exact ez |]].
    intros hB z' hz' e'. rewrite <-hl in hB, hz, hz'.
    eapply ExecDecRelation.range_int_unique; eassumption.
  Qed.

  (* the extracted verifier accepts the transcript of the prover at this challenge tuple *)
  Definition xacceptsD (x : @WD Fq2 * @DecFinal.OT Fq2) : Prop :=
    exists f, x = (wOfD f, oOfD f) /\ agreesD f /\ back f = true.

  Theorem xdec_compose : ~ extracted_dec_witness ->
    card_le (list_prod (@OmD Fq2 lf n1 ell dtsx stabx etabx) (@DecFinal.Oo Fq2 lf n1 ell kd lo1 SO nB nqB nS nqS)) xacceptsD
            (@dec_bound Fq2 lf n1 ell base dtsx stabx etabx * length (@DecFinal.Oo Fq2 lf n1 ell kd lo1 SO nB nqB nS nqS)
             + @DecFinal.Bo Fq2 fzero lf n1 ell kd lo1 SO nB eb nqB pnb nS es nqS pns
               * length (@OmD Fq2 lf n1 ell dtsx stabx etabx)).
  Proof.
    intro hnw.
    assert (HSO : (kd * DecLayout.rwD n1 ell lo1 + 6 <= SO)%nat) by (unfold SOX, rwX; lia).
    refine (card_le_mono _ _ _ _ _ _ (le_n _)
              (@dec_theorem_7_1 Fq2 fzero fone fadd fmul fsub fdiv fopp finv Fq2_dec Fq2_field lf Hnd Hall aDF bDF ppDF offDF
                 n1 ell base kd Hn1 usM tsM phiR (@rangep_length Fq2 fzero fone fadd fmul fopp base) ftg lo1 SO HSO
                 omBF omSF nB kB eb nqB pnb nS kS es nqS pns HkB HkS HnodesB HnodesS HeB HeS HproxB HproxS X
                 GGG stratG zsG GGT stratT zsT HmsgG HmsgT muO ubO pvBO pvSO hnw)).
    intros x _ (f & -> & hag & hb). exact (xdec_back_RealAccD f hag hb).
  Qed.

  (* ------------------------------------------------------------------ *)
  (* the opened entries from the Merkle paths (ExecBind.v) *)

  Variable tag : list Z.

  (* the committed trees, both sent in the first round: column j of each is a list of entries,
     as integers mod q, with a salt *)
  Variables dB dS : nat.
  Hypothesis HdB : nB = (2 ^ dB)%nat /\ (dB <= 64)%nat.
  Hypothesis HdS : nS = (2 ^ dS)%nat /\ (dS <= 64)%nat.
  Variables (sB sS : nat -> list Z) (cB cS : nat -> list Z).
  Hypothesis HtB : tree_ok nB SO sB cB.
  Hypothesis HtS : tree_ok nS 11 sS cS.
  (* the committed words of the model are the entries of these columns *)
  Hypothesis HXB : forall i j, (i < SO)%nat -> (j < nB)%nat -> X i j = to_F (bx (nth i (cB j) 0%Z)).
  Hypothesis HXS : forall i j, (SO <= i)%nat -> (j < nS)%nat -> X i j = to_F (bx (nth (i - SO) (cS j) 0%Z)).

  Local Abbreviation frontP P :=
    (xdec_front n1 ell lo1 kd base nB nqB nS nqS tag a b us ts (proot_big P) (proot_small P) (pG P) (pmG P)
                (pzG P) (pmT P) (pzT P) (pmu P) (pvS1 P) (pvS2 P) (pvSs P) (pvSe P) (pvSm P) (ppvB P) (ppvS P)
                (pcolsB P) (pcolsS P)).

  (* the record is accepted by the whole extracted verifier (parser, transcript, Merkle paths,
     back end), its messages are those of the prover, the roots are those of the committed trees,
     and the path checks exhibit no collision of SHA-256 *)
  Definition xacceptsDM (x : @WD Fq2 * @DecFinal.OT Fq2) : Prop :=
    exists prf P f,
      bytes_ok prf /\ xdec_parse n1 ell lo1 kd base kB nB nqB kS nS nqS prf = Some P /\
      frontP P = Some f /\ x = (wOfD f, oOfD f) /\ agreesD_msgs f /\ back f = true /\
      proot_big P = troot dB sB cB /\ proot_small P = troot dS sS cS /\
      nocoll (runpairs dB [sB] [cB] (dJB f) (pcolsB P)) /\
      nocoll (runpairs dS [sS] [cS] (dJS f) (pcolsS P)).

  Theorem dcols_from_merkle : forall prf P f,
    bytes_ok prf -> xdec_parse n1 ell lo1 kd base kB nB nqB kS nS nqS prf = Some P -> frontP P = Some f ->
    (List.length (dJB f) = nqB /\ forall j, In j (dJB f) -> (j < nB)%nat) ->
    (List.length (dJS f) = nqS /\ forall j, In j (dJS f) -> (j < nS)%nat) ->
    proot_big P = troot dB sB cB -> proot_small P = troot dS sS cS ->
    nocoll (runpairs dB [sB] [cB] (dJB f) (pcolsB P)) ->
    nocoll (runpairs dS [sS] [cS] (dJS f) (pcolsS P)) ->
    agreesD_cols f.
  Proof.
    intros prf P f hb hp ht [hJB hJB'] [hJS hJS'] hrB hrS hnB hnS.
    destruct (xdec_parse_shape n1 ell lo1 kd base kB nB nqB kS nS nqS prf P hb hp) as (hlB & hfB & hlS & hfS).
    destruct (xdec_front_some n1 ell lo1 kd base nB nqB nS nqS tag a b us ts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f ht)
      as (m1 & m2 & hX).
    destruct HdB as [enB hdB]. destruct HdS as [enS hdS].
    rewrite enB, (log2n_pow dB 64 hdB) in hfB. rewrite enS, (log2n_pow dS 64 hdS) in hfS.
    split.
    + intros i j hi hj. rewrite hX. replace (Nat.ltb i SO) with true by (symmetry; apply Nat.ltb_lt; exact hi).
      destruct (idx_of_spec (dJB f) j 0 hj) as (k & hk1 & hk2 & hk3). rewrite hk1. cbn [Nat.add].
      rewrite (nth_map_lt entries (pcolsB P) [] []) by lia.
      assert (he : map (fun it => fst (fst it)) (nth k (pcolsB P) [])
                   = map (fun b0 => nth b0 [cB] dcol0 (nth k (dJB f) 0%nat)) (seq 0 1)).
      { apply (merkle_ok_bind dB [sB] [cB] [SO] [proot_big P] (dJB f) (pcolsB P) k); try reflexivity; try lia.
        * intros b0 hb0. cbn in hb0. replace b0 with 0%nat by lia. cbn [nth]. rewrite <-enB. exact HtB.
        * cbn. rewrite hrB. reflexivity.
        * exact m1.
        * exact hnB.
        * rewrite <-enB. apply hJB'. apply nth_In. exact hk2.
        * rewrite Forall_forall in hfB. apply hfB, nth_In. lia. }
      rewrite (entries_eq _ _ he). rewrite hk3. cbn [seq map nth List.concat]. rewrite app_nil_r.
      apply HXB; [exact hi | apply hJB'; exact hj].
    + intros i j hi hj. rewrite hX. replace (Nat.ltb i SO) with false by (symmetry; apply Nat.ltb_ge; exact hi).
      destruct (idx_of_spec (dJS f) j 0 hj) as (k & hk1 & hk2 & hk3). rewrite hk1. cbn [Nat.add].
      rewrite (nth_map_lt entries (pcolsS P) [] []) by lia.
      assert (hjS : (j < nS)%nat) by (apply hJS'; exact hj).
      assert (he : map (fun it => fst (fst it)) (nth k (pcolsS P) [])
                   = map (fun b0 => nth b0 [cS] dcol0 (nth k (dJS f) 0%nat)) (seq 0 1)).
      { apply (merkle_ok_bind dS [sS] [cS] [11%nat] [proot_small P] (dJS f) (pcolsS P) k); try reflexivity; try lia.
        * intros b0 hb0. cbn in hb0. replace b0 with 0%nat by lia. cbn [nth]. rewrite <-enS. exact HtS.
        * cbn. rewrite hrS. reflexivity.
        * exact m2.
        * exact hnS.
        * rewrite Forall_forall in hfS. apply hfS, nth_In. lia. }
      rewrite (entries_eq _ _ he). rewrite hk3. cbn [seq map nth List.concat]. rewrite app_nil_r.
      apply HXS; [exact hi | exact hjS].
  Qed.

  Theorem xdec_compose_merkle : ~ extracted_dec_witness ->
    card_le (list_prod (@OmD Fq2 lf n1 ell dtsx stabx etabx) (@DecFinal.Oo Fq2 lf n1 ell kd lo1 SO nB nqB nS nqS)) xacceptsDM
            (@dec_bound Fq2 lf n1 ell base dtsx stabx etabx * length (@DecFinal.Oo Fq2 lf n1 ell kd lo1 SO nB nqB nS nqS)
             + @DecFinal.Bo Fq2 fzero lf n1 ell kd lo1 SO nB eb nqB pnb nS es nqS pns
               * length (@OmD Fq2 lf n1 ell dtsx stabx etabx)).
  Proof.
    intro hnw.
    refine (card_le_mono _ _ _ _ _ _ (le_n _) (xdec_compose hnw)).
    intros x hx (prf & P & f & hb & hp & ht & -> & hmsg & hback & hrB & hrS & hnB & hnS).
    exists f. split; [reflexivity |]. split; [| exact hback]. split; [exact hmsg |].
    apply in_prod_iff in hx. destruct hx as [_ hx]. unfold oOfD, DecFinal.Oo in hx.
    apply in_prod_iff in hx. destruct hx as [_ hx]. apply in_prod_iff in hx. destruct hx as [_ hx].
    unfold OpenSound.OJ in hx. apply in_prod_iff in hx. destruct hx as [hqB hqS].
    unfold OpenSound.QB in hqB. unfold OpenSound.QS in hqS.
    exact (dcols_from_merkle prf P f hb hp ht (qspace_mem _ _ _ hqB) (qspace_mem _ _ _ hqS) hrB hrS hnB hnS).
  Qed.

End DecCompose.
