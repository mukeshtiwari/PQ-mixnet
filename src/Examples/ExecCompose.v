(* ExecCompose.v

   The extracted verifier of the shuffle proof, composed with Theorem 5.2.

   Theorem 5.2 (mix_theorem_5_2, MixFinal.v) counts the challenge tuples
   at which a prover of the interactive model is accepted. The prover is
   a family of functions of the challenges (GA, stratA, eU, ..., muO, ubO,
   pvBO, pvSO) and a committed word matrix (Xfix, Xlate). The extracted
   back end xmix_back (ExecVerify.v) checks one record: the challenges,
   the messages and the opened columns of one transcript.

   agrees f: the record f is the transcript of the model prover at the
   challenge tuple of f. That is, every message of f is the value of the
   prover's function at the challenges of f, and the opened entries of f
   are the committed words on the queried columns (rows of the big matrix
   on the columns J_B, rows of the small matrix on the columns J_S).

   Theorem xmix_back_RealAcc: if f agrees with the prover and xmix_back
   accepts f, the event RealAcc of Theorem 5.2 holds at the challenge
   tuple of f.

   Theorem xmix_compose: if the tables extracted from the committed words
   are not a witness, the challenge tuples for which some record agreeing
   with the prover is accepted by xmix_back number at most

       mix_bound * |O| + open_bound * |Omega_mix|,

   the bound of Theorem 5.2.

   Still outside: the parser, the Fiat-Shamir transcript and the Merkle
   paths (xmix_front), which produce the record; and the binding of the
   Merkle commitment, which is what makes the opened entries those of one
   committed matrix (the hypothesis on fXe in agrees). *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import Counting Card LogDer Mle Negacyclic Bgv Proximity ReedSolomon Opening MatQueries OpenSound SlotKinds OpenClaims Sumcheck SumcheckSound CubeIndex MixMultiset MixSummands MixSound RowLayout MixLayout MixFinal MixAgree.
From Examples Require Import ConcreteField ExecField ExecSumcheck ExecHash ExecClaims ExecOpen ExecPublic ExecDerive ExecVerify.
Import ListNotations.
Local Open Scope list_scope.

Section Compose.

  (* the instance and the parameters *)
  Variables n1 ell lo1 lo2 : nat.
  Variables (kB nB kS nS : nat) (omB omS : Z).
  Variable pplain : Z.
  Variables (a b : list Z) (cin cout : list (list Z * list Z)).

  Local Notation N := (2 ^ n1)%nat.
  Local Notation tau := (2 ^ ell)%nat.
  Local Notation m := (n1 + ell)%nat.
  Local Notation SO := (SOE n1 ell lo1).
  Local Notation rw := (MixLayout.rw n1 ell lo1).
  Local Notation rs := (MixLayout.rs ell lo2).

  (* the statement and the verifier's tables at GF(q^2) *)
  Definition aF : list Fq2 := map to_F (aX a).
  Definition bF : list Fq2 := map to_F (bX b).
  Definition ppF : Fq2 := to_F (bx pplain).
  Definition cinM : nat -> @ctx Fq2 := cinF (cinX cin).
  Definition coutM : nat -> @ctx Fq2 := coutF (cinX cout).
  Local Notation zpT := (@ExecPublic.zpT n1 ell cinM).
  Local Notation zhT := (@ExecPublic.zhT n1 ell coutM).
  Local Notation alT := ExecPublic.alT.
  Local Notation beT := (@ExecPublic.beT n1).
  Local Notation rp1T := (ExecPublic.rp1T aF bF n1).
  Local Notation rp2T := (ExecPublic.rp2T ppF n1).
  Local Notation rp3T := (ExecPublic.rp3T ppF n1).

  (* the prover of the model *)
  Variable Xfix : nat -> nat -> Fq2.
  Variable Xlate : list Fq2 -> nat -> nat -> Fq2.
  Variables GA GB GC : list Fq2 -> Fq2.
  Variable stratA : list Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> list Fq2.
  Variables eU eUh eS eH : list Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> Fq2.
  Variable stratB : @P3 Fq2 -> Fq2 -> list Fq2 -> list Fq2.
  Variable stratC : @P5 Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> list Fq2.
  Variables wz1 wz2 wz3 : @P5 Fq2 -> list Fq2 * list Fq2 -> list Fq2 -> Fq2.
  Variable muO : @Wm Fq2 -> list Fq2 -> Fq2.
  Variable ubO : @Wm Fq2 -> list Fq2 -> @cgT Fq2 -> nat -> list Fq2.
  Variables pvBO pvSO : @Wm Fq2 -> list Fq2 -> @cgT Fq2 -> list Fq2.

  Local Notation Xc := (@Xc Fq2 ell lo2 SO Xfix Xlate).

  (* the challenge tuple of a record *)
  Definition wOf (f : front) : @Wm Fq2 :=
    wF (fru f) (frv f) (fal f) (fbe f) (ftc f) (fkA f) (frA f) (frhoB f) (fry f) (ftz f) (fkC f) (frz f).
  Definition kpOf (f : front) : list Fq2 := map to_F (fkp f).
  Definition cgOf (f : front) : @cgT Fq2 := (to_F (fc f), (map to_F (fgB f), map to_F (fgS f))).
  Definition oOf (f : front) : @OT Fq2 := (kpOf f, (cgOf f, (fJB f, fJS f))).

  (* the round polynomials that the record encodes *)
  Definition recA (f : front) := stratA2 (fkA f) (frA f) (fGA f) (fmA f).
  Definition recB (f : front) :=
    stratB2 (cinX cin) (fru f) (frv f) (fal f) (fbe f) (frA f) (frhoB f) (fry f) (fGB f) (fHd f) (fmB f).
  Definition recC (f : front) := stratC2 (fkC f) (frz f) (fGC f) (fmC f).

  (* the record is the transcript of the prover at its challenge tuple *)
  Definition agrees (f : front) : Prop :=
    let w := wOf f in
    (GA (w1 w) = to_F (fGA f) /\ GB (w1 w) = to_F (fGB f) /\ GC (w1 w) = to_F (fGC f)) /\
    (forall k, (k < length (wA w))%nat ->
       stratA (w1 w) (w2 w) (firstn k (wA w)) = recA f (w1 w) (w2 w) (firstn k (wA w))) /\
    (forall k, (k < length (wY w))%nat ->
       stratB (fst (fst w)) (wB w) (firstn k (wY w)) = recB f (fst (fst w)) (wB w) (firstn k (wY w))) /\
    (forall k, (k < length (wZ w))%nat ->
       stratC (fst w) (w4 w) (firstn k (wZ w)) = recC f (fst w) (w4 w) (firstn k (wZ w))) /\
    (eU (w1 w) (w2 w) (wA w) = to_F (fU f) /\ eUh (w1 w) (w2 w) (wA w) = to_F (fUh f) /\
     eS (w1 w) (w2 w) (wA w) = to_F (fsv f) /\ eH (w1 w) (w2 w) (wA w) = to_F (fHd f)) /\
    (wz1 (fst w) (w4 w) (wZ w) = to_F (fw1 f) /\ wz2 (fst w) (w4 w) (wZ w) = to_F (fw2 f) /\
     wz3 (fst w) (w4 w) (wZ w) = to_F (fw3 f)) /\
    (muO w (kpOf f) = to_F (fmu f) /\
     pvBO w (kpOf f) (cgOf f) = map to_F (fpvB f) /\ pvSO w (kpOf f) (cgOf f) = map to_F (fpvS f) /\
     forall v, In v [1; 2; 3; 4]%nat -> ubO w (kpOf f) (cgOf f) v = map to_F (fub f v)) /\
    (forall i j, (i < SO)%nat -> In j (fJB f) -> Xc (w1 w) i j = to_F (fXe f i j)) /\
    (forall i j, (SO <= i)%nat -> In j (fJS f) -> Xc (w1 w) i j = to_F (fXe f i j)).

  Local Notation back := (xmix_back n1 ell lo1 lo2 kB nB kS nS omB omS pplain a b cin cout).

  Local Notation AccOwM :=
    (@AccOw Fq2 fzero fone fadd fmul fsub finv Fq2_dec n1 ell ftg lo1 lo2 SO (to_F (bx omB)) (to_F (bx omS)) kB kS
            Xfix Xlate rp1T rp2T rp3T zpT zhT alT beT GA GB GC stratA eU eUh eS eH stratB stratC wz1 wz2 wz3
            muO ubO pvBO pvSO).

  Local Notation RealAccM :=
    (@RealAcc Fq2 fzero fone fadd fmul fsub Fq2_dec ell zpT alT beT GA GB GC stratA eH stratB stratC
              (@OT Fq2) AccOwM).

  Lemma dA_eq : @MixFinal.dA ell = dAE ell.
  Proof. unfold MixFinal.dA, dAE. apply map_ext. intro i. reflexivity. Qed.
  Lemma dB_eq : @MixFinal.dB n1 = dBE n1.
  Proof. unfold MixFinal.dB, dBE. apply map_ext. intro i. reflexivity. Qed.
  Lemma dC_eq : @MixFinal.dC n1 ell = dCE n1 ell.
  Proof. unfold MixFinal.dC, dCE. apply map_ext. intro i. reflexivity. Qed.

  Theorem xmix_back_RealAcc : forall f, agrees f -> back f = true -> RealAccM (wOf f, oOf f).
  Proof.
    intros f hag h.
    destruct (xmix_back_sound n1 ell lo1 lo2 kB nB kS nS omB omS pplain a b cin cout f h) as (vals & e1 & e2 & e3 & e4).
    cbv zeta in e1, e2, e3, e4.
    assert (hl := h). unfold xmix_back in hl. apply andb_true_iff in hl. destruct hl as [hl _].
    unfold lengths_ok in hl. repeat rewrite andb_true_iff in hl.
    destruct hl as (((((((hr & hy) & hz) & hu) & hv) & ha0) & ha) & hb).
    apply Nat.eqb_eq in hr, hy, hz, hu, hv, ha, hb.
    destruct hag as ((gA & gB & gC) & sA & sB & sC & (aU & aUh & aS & aH) & (z1 & z2 & z3)
                     & (amu & apB & apS & aub) & aXB & aXS).
    cbv zeta in gA, gB, gC, sA, sB, sC, aU, aUh, aS, aH, z1, z2, z3, amu, apB, apS, aub, aXB, aXS.
    assert (lA : length (wA (wOf f)) = ell) by (cbn; rewrite length_map; exact hr).
    assert (lY : length (wY (wOf f)) = n1) by (cbn; rewrite length_map; exact hy).
    assert (lZ : length (wZ (wOf f)) = m) by (cbn; rewrite length_map; exact hz).
    unfold MixSound.RealAcc. cbn [fst snd]. split.
    + unfold PreAccF in e2.
      refine (proj2 (PreAcc_agree (Fdec:=Fq2_dec) (div:=fdiv) (opp:=fopp) (inv:=finv) ell zpT alT beT
                       GA GB GC _ _ _ stratA _ eH _ stratB _ stratC _ (wOf f)
                       gA gB gC sA sB sC aH) e2).
    + assert (hvals : @valsW Fq2 fzero fone fadd fmul fsub finv Fq2_dec ell zpT zhT alT beT GA GB GC stratA
                        eU eUh eS eH stratB stratC wz1 wz2 wz3 (wOf f) = map to_F vals).
      { rewrite e1. unfold MixFinal.valsW, vals9F.
        exact (vals9_agree (Fdec:=Fq2_dec) (inv:=finv) ell zpT zhT alT beT
                 GA GB GC _ _ _ stratA _ eU eUh eS eH _ _ _ _ stratB _ stratC _ wz1 wz2 wz3 _ _ _ (wOf f)
                 gA gB gC sA sB sC aU aUh aS aH z1 z2 z3). }
      assert (hcls : @clsW Fq2 fzero fone fadd fmul fsub finv n1 ell ftg lo1 lo2 SO rp1T rp2T rp3T (wOf f)
                     = map (map tF) (clsE n1 ell lo1 lo2 pplain a b f)).
      { rewrite e3. unfold MixFinal.clsW, MixFinal.invN. rewrite dA_eq, dB_eq, dC_eq. reflexivity. }
      assert (hLt : forall v, @LtW Fq2 fzero fone fadd fmul fsub n1 ell lo1 lo2 (wOf f) v
                              = map to_F (LtE lo1 lo2 f v)).
      { intro v. unfold MixFinal.LtW, LtE, LtM. cbn [wOf wF MixSound.wA MixSound.wY MixSound.wZ fst snd].
        destruct (Nat.eqb v 1); [| destruct (Nat.eqb v 2)]; rewrite to_F_lo_vec.
        + rewrite length_app, hy, hr, map_app. reflexivity.
        + rewrite hz. reflexivity.
        + rewrite hr. reflexivity. }
      assert (hrowsB : forall v i, In v [1; 2]%nat ->
                In i (map fst (@mcbM Fq2 fone n1 ell ftg lo1 lo2 SO v)
                      ++ map fst (@cbk Fq2 fone fmul kindM (frowM ell lo2 SO) (kpOf f)
                                    (@clsW Fq2 fzero fone fadd fmul fsub finv n1 ell ftg lo1 lo2 SO rp1T rp2T rp3T (wOf f)) v)) ->
                (i < SO)%nat).
      { intros v i hin hi. apply in_app_or in hi. destruct hi as [hi | hi].
        + cbn in hin. destruct hin as [<- | [<- | []]]; unfold MixFinal.mcbM in hi; cbn [map fst In] in hi;
            destruct hi as [<- | [<- | []]]; unfold SOE, rwE; lia.
        + apply cbk_rows in hi. destruct hi as [[hk _] | (cl & t & hcl & ht & es & er)].
          - cbn in hin. destruct hin as [<- | [<- | []]]; discriminate.
          - destruct (@claims9_terms Fq2 fzero fone fadd fmul fsub ftg _ n1 ell lo1 lo2 SO _ _ _ _ _ _ _ _ _ _
                        lA lY lZ (@MixFinal.dA_len ell) (@MixFinal.dB_len n1) (@MixFinal.dC_len n1 ell) cl t hcl ht)
              as [[e (k & j & hk & hj & er')] | [[e (k & j & hk & hj & er')] | [[e _] | [e _]]]].
            * rewrite <-er, er'. unfold SOE, rwE. nia.
            * rewrite <-er, er'. unfold SOE, rwE. nia.
            * rewrite e in es. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate.
            * rewrite e in es. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate. }
      assert (hrowsS : forall v i, In v [3; 4]%nat ->
                In i (map fst (@mcbM Fq2 fone n1 ell ftg lo1 lo2 SO v)
                      ++ map fst (@cbk Fq2 fone fmul kindM (frowM ell lo2 SO) (kpOf f)
                                    (@clsW Fq2 fzero fone fadd fmul fsub finv n1 ell ftg lo1 lo2 SO rp1T rp2T rp3T (wOf f)) v)) ->
                (SO <= i)%nat).
      { intros v i hin hi. apply in_app_or in hi. destruct hi as [hi | hi].
        + cbn in hin. destruct hin as [<- | [<- | []]]; unfold MixFinal.mcbM in hi; cbn [map fst In] in hi;
            destruct hi as [<- | [<- | []]]; lia.
        + apply cbk_rows in hi. destruct hi as [[hk ->] | (cl & t & hcl & ht & es & er)].
          - unfold MixLayout.frowM, MixLayout.rM. lia.
          - destruct (@claims9_terms Fq2 fzero fone fadd fmul fsub ftg _ n1 ell lo1 lo2 SO _ _ _ _ _ _ _ _ _ _
                        lA lY lZ (@MixFinal.dA_len ell) (@MixFinal.dB_len n1) (@MixFinal.dC_len n1 ell) cl t hcl ht)
              as [[e _] | [[e _] | [[e (j & hj & er')] | [e er']]]].
            * rewrite e in es. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate.
            * rewrite e in es. subst v. cbn in hin. destruct hin as [hh | [hh | []]]; discriminate.
            * rewrite <-er. destruct er' as [-> | (a0 & _ & ->)]; lia.
            * rewrite <-er, er'. unfold MixLayout.rM. lia. }
      unfold MixFinal.AccOw, oOf. cbn [fst snd]. rewrite hvals.
      refine (AccO_agree _ _ _ _ _ (fun i j => to_F (fXe f i j)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ (fJB f, fJS f) amu apB apS _ _ _ _ _ e4).
      - intros v hin. split; [exact (aub v hin) |]. split; [| split].
        * rewrite hcls. unfold SlotKinds.Lk. change (kindM v) with (kindE v). destruct (kindE v); [reflexivity | apply hLt].
        * rewrite hcls. reflexivity.
        * cbn in hin. destruct hin as [<- | [<- | [<- | [<- | []]]]]; cbn; unfold pairF; cbn [fst snd];
            rewrite to_F_one, to_F_tg; reflexivity.
      - intros j hj. cbn [fst] in hj. unfold MixFinal.xmpB, xmpBE. rewrite to_F_add, to_F_mul, to_F_tg.
        rewrite !aXB; try exact hj; try (unfold SOE, rwE; lia). reflexivity.
      - intros j hj. cbn [snd] in hj. unfold MixFinal.xmpS, xmpSE. rewrite to_F_add, to_F_mul, to_F_tg.
        rewrite !aXS; try exact hj; try (unfold rsE; lia). reflexivity.
      - intros i j hj [hi | (v & hvv & hi)]; cbn [fst] in hj; apply aXB; try exact hj.
        * unfold MixFinal.rwsB in hi; unfold rwsBE in hi. apply in_seq in hi. unfold SOE, rwE in *. lia.
        * exact (hrowsB v i hvv hi).
      - intros i j hj [hi | (v & hvv & hi)]; cbn [snd] in hj; apply aXS; try exact hj.
        * unfold MixFinal.rwsS in hi; unfold rwsSE in hi. apply in_map_iff in hi. destruct hi as (x & <- & _). unfold SOE, rwE in *. lia.
        * exact (hrowsS v i hvv hi).
  Qed.

  (* ------------------------------------------------------------------ *)
  (* composition with Theorem 5.2 *)

  Variable lf : list Fq2.
  Hypothesis Hnd : NoDup lf.
  Hypothesis Hall : forall x : Fq2, In x lf.

  Variables nqB nqS eb pnb es pns : nat.

  (* the instance *)
  Hypothesis Hell : (1 <= ell)%nat.
  Hypothesis HQ : (Z.of_nat (N + tau) < Q)%Z.
  Hypothesis Hcin : length cin = tau /\ forall c, In c cin -> length (fst c) = N /\ length (snd c) = N.
  Hypothesis Hcout : length cout = tau /\ forall c, In c cout -> length (fst c) = N /\ length (snd c) = N.

  (* the two row codes *)
  Local Notation omBF := (to_F (bx omB)).
  Local Notation omSF := (to_F (bx omS)).
  Hypothesis HkB : (kB <= nB)%nat.
  Hypothesis HkS : (kS <= nS)%nat.
  Hypothesis HnodesB : forall i j, (i < nB)%nat -> (j < nB)%nat ->
    @pw Fq2 fone fmul omBF i = @pw Fq2 fone fmul omBF j -> i = j.
  Hypothesis HnodesS : forall i j, (i < nS)%nat -> (j < nS)%nat ->
    @pw Fq2 fone fmul omSF i = @pw Fq2 fone fmul omSF j -> i = j.
  Hypothesis HeB : (2 * eb < nB - kB + 1)%nat.
  Hypothesis HeS : (2 * es < nS - kS + 1)%nat.
  Local Notation codeB := (@rs_code Fq2 fzero fone fadd fmul omBF nB kB).
  Local Notation codeS := (@rs_code Fq2 fzero fone fadd fmul omSF nS kS).
  Local Notation piF := (@pi Fq2 fzero fadd fmul).
  Hypothesis ProxB : forall (mw : nat -> Fq2) (rows : list (nat -> Fq2)) (cl : list Fq2 -> bool),
    (forall g, cl g = true -> close nB eb codeB (piF mw rows g)) ->
    (pnb * length lf ^ length rows < length (filter cl (all_lists lf (length rows))) * length lf)%nat ->
    exists (E : list nat) (cm : nat -> Fq2) (cs : list (nat -> Fq2)),
      (length E <= eb)%nat /\ codeB cm /\ agree_out nB E mw cm /\
      Forall2 (fun r c => codeB c /\ agree_out nB E r c) rows cs.
  Hypothesis ProxS : forall (mw : nat -> Fq2) (rows : list (nat -> Fq2)) (cl : list Fq2 -> bool),
    (forall g, cl g = true -> close nS es codeS (piF mw rows g)) ->
    (pns * length lf ^ length rows < length (filter cl (all_lists lf (length rows))) * length lf)%nat ->
    exists (E : list nat) (cm : nat -> Fq2) (cs : list (nat -> Fq2)),
      (length E <= es)%nat /\ codeS cm /\ agree_out nS E mw cm /\
      Forall2 (fun r c => codeS c /\ agree_out nS E r c) rows cs.

  (* the degree bounds on the prover's round polynomials *)
  Hypothesis HmsgA : forall c1 c2 pre, (length (stratA c1 c2 pre) <= S (@degA ell (length pre)))%nat.
  Hypothesis HmsgB : forall p rB pre, (length (stratB p rB pre) <= S (degB (length pre)))%nat.
  Hypothesis HmsgC : forall p c4 pre, (length (stratC p c4 pre) <= S (@degC m (length pre)))%nat.

  (* the tables extracted from the words committed in the first round *)
  Local Notation W1x := (@MixFinal.W1 Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell lo1 lo2 SO omBF omSF nB kB eb nS kS es Xfix Xlate).
  Local Notation W2x := (@MixFinal.W2 Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell lo1 lo2 SO omBF omSF nB kB eb nS kS es Xfix Xlate).
  Local Notation W3x := (@MixFinal.W3 Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell lo1 lo2 SO omBF omSF nB kB eb nS kS es Xfix Xlate).
  Local Notation sgx := (@MixFinal.sg Fq2 fzero fone fadd fmul Fq2_dec lf n1 ell lo1 lo2 SO omBF omSF nB kB eb nS kS es Xfix Xlate).

  Definition extracted_witness : Prop :=
    @is_witness Fq2 fzero fone fadd fmul fopp aF bF ppF n1 ell cinM coutM W1x W2x W3x sgx.

  (* the extracted verifier accepts the transcript of the prover at this challenge tuple *)
  Definition xaccepts (x : @Wm Fq2 * @OT Fq2) : Prop :=
    exists f, x = (wOf f, oOf f) /\ agrees f /\ back f = true.

  Lemma ctx_len : forall (l : list (list Z * list Z)),
    length l = tau /\ (forall c, In c l -> length (fst c) = N /\ length (snd c) = N) ->
    forall i, (i < tau)%nat ->
      length (fst (ctxF (nth i (cinX l) ([], [])))) = N /\ length (snd (ctxF (nth i (cinX l) ([], [])))) = N.
  Proof.
    intros l [hl hc] i hi. unfold cinX.
    change (@nil xf, @nil xf) with (ctxX ([], [])). rewrite map_nth.
    destruct (hc (nth i l ([], [])) ltac:(apply nth_In; lia)) as [h1 h2].
    unfold ctxF, ctxX. cbn [fst snd]. rewrite !length_map. split; assumption.
  Qed.

  Theorem xmix_compose : ~ extracted_witness ->
    card_le (list_prod (@Om Fq2 lf n1 ell) (@Oo Fq2 lf n1 ell lo1 lo2 SO nB nqB nS nqS)) xaccepts
            (@mix_bound Fq2 lf n1 ell * length (@Oo Fq2 lf n1 ell lo1 lo2 SO nB nqB nS nqS)
             + @Bo Fq2 fzero lf n1 ell lo1 lo2 SO nB eb nqB pnb nS es nqS pns * length (@Om Fq2 lf n1 ell)).
  Proof.
    intro hnw.
    assert (Hchar : forall k, (0 < k <= tau)%nat -> @nF Fq2 fzero fone fadd k <> fzero).
    { intros k hk. apply (Fq2_char_upto (N + tau)); [exact HQ | lia]. }
    assert (HN : @nF Fq2 fzero fone fadd N <> fzero).
    { apply (Fq2_char_upto (N + tau)); [exact HQ |]. split; [apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia | lia]. }
    assert (HSO : (3 * rw + 6 <= SO)%nat) by (unfold SOE, rwE; lia).
    refine (card_le_mono _ _ _ _ _ _ (le_n _)
              (@mix_theorem_5_2 Fq2 fzero fone fadd fmul fsub fdiv fopp finv Fq2_dec Fq2_field lf Hnd Hall aF bF ppF n1 ell
                 Hell Hchar HN cinM coutM (ctx_len cin Hcin) (ctx_len cout Hcout) ftg lo1 lo2 SO HSO omBF omSF
                 nB kB eb nqB pnb nS kS es nqS pns HkB HkS HnodesB HnodesS HeB HeS ProxB ProxS Xfix Xlate
                 rp1T rp2T rp3T zpT zhT alT beT (Hver_tables aF bF ppF n1 ell cinM coutM lf)
                 GA GB GC stratA eU eUh eS eH stratB stratC wz1 wz2 wz3 HmsgA HmsgB HmsgC muO ubO pvBO pvSO hnw)).
    intros x _ (f & -> & hag & hb). exact (xmix_back_RealAcc f hag hb).
  Qed.

End Compose.
