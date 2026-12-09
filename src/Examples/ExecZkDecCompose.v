(* ExecZkDecCompose.v -- zero knowledge of the extracted decryption prover, as one theorem
   (the counterpart of ExecZkCompose.v for the shuffle).

   The challenges are fixed: a table answers every challenge by name (gFt, gIt of
   ExecZkCompose.v). Three results are joined:

     xdec_prove_refines (ExecZkDecM.v)   a run's field elements are the model's honest
                                         transcript, at the run's challenges;
     drun_chal                           every run with the table challenger has the
                                         table's challenges (TcD);
     dec_zk (ZkDecJoin.v)                over all model coins, the honest transcripts are a
                                         permutation of the simulated ones;
     dcoins_onto / dcoins_back           the prover's coin records and the model's coins
       (ExecZkDecC.v)                    correspond one to one, for fixed salts.

   xdec_zk_extracted. Over every list that enumerates the prover's coin records once each,
   the field elements of the proofs the extracted decryption prover returns are a
   permutation of the simulated ones.

   Assumed: the statement and witness are valid as completeness assumes it (Hdv: dvalid, the
   hypothesis of xdec_complete); from it dvalid_witW derives the model's witness
   (is_dec_witness on the witness tables, which dec_zk assumes). Also assumed: the challenges are those the prover accepts (good_tabD) and those the
   simulation needs (goodspecs), the column indices are a possible output of get_I.
   Not modelled: hashes, salts, Merkle roots and paths, and the Fiat-Shamir challenger. *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith Permutation String setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots Counting LogDer Mle Negacyclic CubeIndex Sumcheck SumcheckMask MaskedExt RowLayout
  SlotKinds ZeroTest DecSound DecLayout ZkSumcheck ZkTranscript ZkDecLayer ZkOpen ZkOpenTranscript ZkJoin Opening
  OpenClaims.
From Examples Require Import ConcreteField ExecField ExecSumcheck ExecHash ExecOpen ExecPublic ExecDerive ExecVerify
  ExecProveBase ExecFold ExecRows ExecFront ExecDec ExecDecProve ExecDecComplete ExecSerial ZkOpenMix ZkMixJoin
  ZkDecOpen ZkDecJoin ExecZkDecL ExecZkDecO ExecZkDecM ExecZkDecC ExecZkCompose.
From Examples Require ExecZkMain ExecFFT ExecNadj ExecZkTables.
From Crypto Require Bgv.
From Examples Require Import ExecShape.
From Crypto Require ZkMix.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation F := Fq2.

(* two traces with the same challenges (they may differ in the prover's messages) *)
Definition dchal_eq (T T' : dtrace) : Prop :=
  dt_th T = dt_th T' /\ dt_th1 T = dt_th1 T' /\ dt_th2 T = dt_th2 T' /\ dt_tz T = dt_tz T' /\ dt_kG T = dt_kG T'
  /\ dt_rhoG T = dt_rhoG T' /\ dt_rz T = dt_rz T' /\ dt_tt T = dt_tt T' /\ dt_kT T = dt_kT T'
  /\ dt_rhoT T = dt_rhoT T' /\ dt_rt T = dt_rt T' /\ dt_kp T = dt_kp T' /\ dt_cl T = dt_cl T'
  /\ dt_gB T = dt_gB T' /\ dt_gS T = dt_gS T' /\ dt_JB T = dt_JB T' /\ dt_JS T = dt_JS T'.

Lemma dfmk_chal : forall n1 ell lo1 kd P T T', dchal_eq T T' -> dfmk n1 ell lo1 kd P T = dfmk n1 ell lo1 kd P T'.
Proof.
  intros n1 ell lo1 kd P [] [] h. unfold dchal_eq in h. cbn in h.
  destruct h as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17).
  subst. reflexivity.
Qed.

Section DRun.

  Variables n1 ell lo1 lo2 kd base : nat.
  Variables (nB nqB nS nqS : nat) (omB omS : Z).
  Variable tag : bytes.
  Variables (pplain off : Z).
  Variables (a b : list Z) (us ts : list (list Z)).
  Variables (s e : list Z) (E : list (list Z)).
  Variable tF : bytes -> list xf.
  Variable tI : bytes -> list Z.

  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation rw := (rwX n1 ell lo1).
  Local Abbreviation ch := (fun nm n => fitF n (tF (sb nm))).

  (* the challenges of the table, as a trace (the prover's messages left empty) *)
  Definition TcD : dtrace :=
    mk_dtrace (ch "theta" ell) (ch "theta1" n1) (ch "theta2" n1) (ch "tz" m) (ch "kG" kd) (ch "rhoG" 1%nat)
              [] (map (rpt tF "G") (seq 0 m)) []
              (ch "tt" n1) (ch "kT" 2%nat) (ch "rhoT" 1%nat) [] (map (rpt tF "T") (seq 0 n1)) []
              (ch "pcs.kappa" (kd + 6)%nat) (ch "pcs.c" 1%nat) (ch "pcs.gamma.big" (kd * rw + 6)%nat)
              (ch "pcs.gamma.small" 11%nat)
              (fitI (Z.of_nat nB) (tI (sb "pcs.J.big"))) (fitI (Z.of_nat nS) (tI (sb "pcs.J.small"))).

  (* the checks the prover makes on its challenges *)
  Definition good_tabD : Prop :=
    xnz (nth 0 (dt_rhoG TcD) xzero) = true /\ xnz (nth 0 (dt_rhoT TcD) xzero) = true.

  Variable k : dcoins.

  Local Abbreviation proveT :=
    (xdec_prove_partsG n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS tag pplain off a b us ts s e E k (gFt tF) (gIt tI)).

  Ltac step := repeat (rewrite gFt_eq || rewrite gIt_eq || rewrite bindo_some; cbv beta zeta; cbn [fst snd]).

  Lemma dprove_some : good_tabD -> exists P, proveT = Some P.
  Proof.
    intros (hG & hT). unfold xdec_prove_partsG. step.
    match goal with |- context [if negb (xnz ?x) then _ else _] =>
      assert (E1 : xnz x = true) by exact hG; rewrite E1 end.
    cbv beta iota. unfold xsc_proveG.
    match goal with |- context [sc_loop ?dr ?nm ?tm ?te ?a0 ?cs ?rho ?ds 0 ?tb [] ?c] =>
      destruct (sc_loop_tab tF nm tm te a0 cs rho ds 0 tb [] c) as (msG & finG & chG & eG) end.
    rewrite eG. step. cbv beta iota. step.
    match goal with |- context [if negb (xnz ?x) then _ else _] =>
      assert (E2 : xnz x = true) by exact hT; rewrite E2 end.
    cbv beta iota.
    match goal with |- context [sc_loop ?dr ?nm ?tm ?te ?a0 ?cs ?rho ?ds 0 ?tb [] ?c] =>
      destruct (sc_loop_tab tF nm tm te a0 cs rho ds 0 tb [] c) as (msT & finT & chT & eT) end.
    rewrite eT. step. cbv beta iota. step.
    eexists. reflexivity.
  Qed.

  Local Abbreviation ptransT := (dptransG n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS pplain off a us s e E k (gFt tF) (gIt tI)).

  (* every run with the table challenger has the challenges of the table *)
  Lemma drun_chal : forall P T, ptransT P T -> dchal_eq T TcD.
  Proof.
    intros P T hT.
    destruct hT as (_ & hdr & _ & _ & (c0G & c1G & eG) & (c0T & c1T & eT)).
    apply sc_tab_pt in eG, eT. rewrite dGX_len in eG. rewrite dTX_len in eT.
    unfold ddrawnG in hdr. cbv zeta in hdr.
    destruct hdr as (d1 & d2 & d3 & d4 & d5 & d6 & d7 & d8 & d9 & d10 & d11 & d12 & d13 & d14 & d15).
    apply dF_tab in d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13.
    apply dI_tab in d14, d15.
    unfold dchal_eq.
    rewrite d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, eG, eT.
    repeat split.
  Qed.

End DRun.

(* ------------------------------------------------------------------ *)
(* the witness of the model from dvalid, the hypothesis of completeness (ExecDecComplete.v):
   the digit tables are roots of the range polynomial, s and e are ternary, and the defects
   D and K vanish on the cube, for the tables the zero-knowledge model reads off the witness rows *)

Add Field fieldF2w : (@field_theory_for_stdlib_tactic Fq2 eq fzero fone fopp fadd fmul fsub finv fdiv Fq2_field).

Section DWit.

  Variables n1 ell lo1 lo2 kd base : nat.
  Variables (pplain off : Z).
  Variables (a b : list Z) (us ts : list (list Z)).
  Variables (s e : list Z) (E : list (list Z)).

  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation tau := (2 ^ ell)%nat.
  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation pt2 := (@pt Fq2 fzero fone).
  Local Abbreviation PwDx := (ExecZkDecL.PwD n1 ell lo1 lo2 kd base off s e E).
  Local Abbreviation dtsWx := (ExecZkDecL.dtsW n1 ell lo1 lo2 kd base off s e E).
  Local Abbreviation stabWx := (ExecZkDecL.stabW n1 ell lo1 lo2 kd base off s e E).
  Local Abbreviation etabWx := (ExecZkDecL.etabW n1 ell lo1 lo2 kd base off s e E).

  Hypothesis Hw : dwshape n1 ell s e E.
  Hypothesis Hbase : (1 <= base)%nat.

  Lemma tern_bx : forall l x, ternZ l -> @Bgv.tern Fq2 fzero fone fopp (to_F (bx (nth x l 0%Z))).
  Proof.
    intros l x hl. unfold Bgv.tern.
    destruct (Nat.lt_ge_cases x (List.length l)) as [hx | hx].
    - rewrite <-to_F_bx_zm.
      unfold ternZ in hl. rewrite Forall_forall in hl. destruct (hl _ (nth_In l 0%Z hx)) as [-> | [-> | ->]].
      + left. change (bx 0%Z) with (bz 0%Z). apply ExecFFT.xfft_bz0.
      + right; left. change (bx 1%Z) with (bz 1%Z). apply ExecFFT.xfft_to_F_bx1.
      + right; right. change (bx (Q - 1)%Z) with (bz (Q - 1)%Z). apply ExecNadj.to_F_bz_Qm1.
    - rewrite nth_overflow by exact hx. left. change (bx 0%Z) with (bz 0%Z). apply ExecFFT.xfft_bz0.
  Qed.

  Lemma sK_W : @DecSound.sK Fq2 fzero fone n1 stabWx = map to_F (map bx s).
  Proof.
    pose proof Hw as (_ & _ & hs & _).
    apply nth_ext with (d := fzero) (d' := fzero).
    - unfold DecSound.sK. rewrite !length_map, length_seq, hs. reflexivity.
    - intros x hx. unfold DecSound.sK in hx. rewrite length_map, length_seq in hx.
      unfold DecSound.sK. rewrite nth_map_seq by exact hx. rewrite (stabW_pt n1 ell lo1 lo2 kd base off s e E Hw x hx).
      rewrite (nth_map_dflt to_F _ x xzero fzero to_F_zero), (nth_map_dflt bx _ x 0%Z xzero eq_refl). reflexivity.
  Qed.

  Lemma eK_W : @DecSound.eK Fq2 fzero fone n1 etabWx = map to_F (map bx e).
  Proof.
    pose proof Hw as (_ & _ & _ & he).
    apply nth_ext with (d := fzero) (d' := fzero).
    - unfold DecSound.eK. rewrite !length_map, length_seq, he. reflexivity.
    - intros x hx. unfold DecSound.eK in hx. rewrite length_map, length_seq in hx.
      unfold DecSound.eK. rewrite nth_map_seq by exact hx. rewrite (etabW_pt n1 ell lo1 lo2 kd base off s e E Hw x hx).
      rewrite (nth_map_dflt to_F _ x xzero fzero to_F_zero), (nth_map_dflt bx _ x 0%Z xzero eq_refl). reflexivity.
  Qed.

  Lemma Esum_digitsW : forall i x, (i < tau)%nat -> (x < N)%nat -> forall j s0, (s0 + j <= kd)%nat ->
    @Esum Fq2 fzero fone fadd fmul base (map (@digT Fq2 fzero fone Fq2_dec PwDx n1 ell lo1) (seq s0 j)) s0 (pt2 m (x + N * i))
    = to_F (bx (fold_right Z.add 0%Z (map (fun d => Z.of_nat base ^ Z.of_nat d * digit base off d (nth x (nth i E []) 0%Z))%Z
                                            (seq s0 j)))).
  Proof.
    intros i x hi hx j; induction j as [| j ih]; intros s0 hj.
    - cbn. change (bx 0%Z) with (bz 0%Z). symmetry. apply ExecFFT.xfft_bz0.
    - cbn [seq map Esum fold_right]. rewrite ih by lia.
      pose proof (digW_tab n1 ell lo1 lo2 kd base off s e E Hw s0 (x + N * i) ltac:(lia)
                    ltac:(rewrite Nat.pow_add_r; nia)) as hd.
      unfold dtsW, dtsT in hd. rewrite nth_map_seq in hd by lia. rewrite hd.
      rewrite (Tdig_nth n1 ell base off s e E Hw s0 i x hi hx).
      change (bx (Z.of_nat base ^ Z.of_nat s0 * digit base off s0 (nth x (nth i E []) 0) + _)%Z)
        with (bz (Z.of_nat base ^ Z.of_nat s0 * digit base off s0 (nth x (nth i E []) 0) + fold_right Z.add 0%Z
                (map (fun d => Z.of_nat base ^ Z.of_nat d * digit base off d (nth x (nth i E []) 0))%Z (seq (S s0) j)))%Z).
      rewrite ExecFFT.xfft_to_F_bx_add, ExecFFT.xfft_to_F_bx_mul, <-Nat2Z.inj_pow, ExecNadj.to_F_bz_nat. reflexivity.
  Qed.

  (* dvalid (the hypothesis of completeness) gives the model's witness on the tables of the zero-knowledge model *)
  Theorem dvalid_witW : dvalid n1 ell kd base pplain off a b us ts s e E ->
    @is_dec_witness Fq2 fzero fone fadd fmul fsub fopp (map to_F (aDX a)) (map to_F (bDX b)) (to_F (bx pplain))
      (to_F (bx off)) n1 ell base (fun i => map to_F (nth i (usX us) [])) (fun i => map to_F (nth i (tsX ts) []))
      dtsWx stabWx etabWx (@rangep Fq2 fzero fone fadd fmul fopp base).
  Proof.
    intros hv. destruct hv as (hts & hte & hrange & hD & hK).
    unfold DecSound.is_dec_witness. split; [| split; [| split]].
    - intros T hT bq hbq.
      destruct (In_nth _ _ (fun _ => fzero) hT) as (d & hd & <-).
      assert (hd' : (d < kd)%nat) by (unfold dtsW, dtsT in hd; rewrite length_map, length_seq in hd; exact hd).
      destruct (ExecZkTables.cube_pt_ex m bq hbq) as (X & hX & ->).
      rewrite (digW_tab n1 ell lo1 lo2 kd base off s e E Hw d X hd' hX).
      destruct (Tdig_digit base off E d X Hbase) as (v & hv & ->).
      pose proof (peval_rcoefs_F base (to_F (bx (Z.of_nat v)))) as h. cbv beta in h. rewrite <-h.
      rewrite peval_rcoefs. apply xrangep_root. exact hv.
    - intros bq hbq. destruct (ExecZkTables.cube_pt_ex n1 bq hbq) as (x & hx & ->).
      rewrite (stabW_pt n1 ell lo1 lo2 kd base off s e E Hw x hx), (etabW_pt n1 ell lo1 lo2 kd base off s e E Hw x hx).
      split; apply tern_bx; assumption.
    - intros i x hi hx.
      unfold DecSound.Dcoef, DecSound.Ecoef. rewrite sK_W.
      unfold dtsW, dtsT. rewrite <-(pt_split n1 ell x i hx).
      rewrite (Esum_digitsW i x hi hx kd 0) by lia.
      assert (hb1 : (1 <= Z.of_nat base)%Z) by lia.
      assert (hv0 : (0 <= (nth x (nth i E []) 0 + off) mod Q)%Z) by (apply Z.mod_pos_bound; unfold Q; lia).
      unfold digit. rewrite (digits_sum (Z.of_nat base) kd) by (exact hb1 || (split; [exact hv0 | exact (hrange i x hi hx)])).
      change (bx ((nth x (nth i E []) 0 + off) mod Q)%Z) with (bx (zm (nth x (nth i E []) 0 + off)%Z)).
      rewrite to_F_bx_zm. change (bx (nth x (nth i E []) 0 + off)%Z) with (bz (nth x (nth i E []) 0 + off)%Z).
      rewrite ExecFFT.xfft_to_F_bx_add. unfold tsX, usX.
      rewrite (nth_map_dflt (map bx) _ i [] [] eq_refl), (nth_map_dflt to_F _ x xzero fzero to_F_zero),
              (nth_map_dflt bx _ x 0%Z xzero eq_refl).
      rewrite (nth_map_dflt (map bx) us i [] [] eq_refl).
      rewrite (hD i x hi hx). change (bz off) with (bx off). change (bz (nth x (nth i E []) 0%Z)) with (bx (nth x (nth i E []) 0%Z)).
      field.
    - intros x hx.
      unfold DecSound.Kcoef. rewrite sK_W, eK_W.
      unfold aDX, bDX. rewrite (nth_map_dflt to_F _ x xzero fzero to_F_zero), (nth_map_dflt bx _ x 0%Z xzero eq_refl).
      rewrite (hK x hx). rewrite (nth_map_dflt to_F (map bx e) x xzero fzero to_F_zero), (nth_map_dflt bx e x 0%Z xzero eq_refl).
      field.
  Qed.

End DWit.

(* the eight mask rows of the small matrix in the opening transcript *)
Definition eightD (e : list (list F)) (eq : list F) : list (list F) :=
  [map ZkOpenMix.re (nth 0 e []); map ZkOpenMix.im (nth 0 e []); map ZkOpenMix.re (nth 1 e []);
   map ZkOpenMix.im (nth 1 e []); map ZkOpenMix.re (nth 2 e []); map ZkOpenMix.im (nth 2 e []);
   map ZkOpenMix.re eq; map ZkOpenMix.im eq].

Section DZk.

  Variables n1 ell lo1 lo2 kd base : nat.
  Variables (kB nB nqB kS nS nqS : nat) (omB omS : Z).
  Variable tag : bytes.
  Variables (pplain off : Z).
  Variables (a b : list Z) (us ts : list (list Z)).
  Variables (s e : list Z) (E : list (list Z)).
  Variable k0 : dcoins.                   (* only its salts are used *)
  Variable tF : bytes -> list xf.
  Variable tI : bytes -> list Z.

  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation C1 := (2 ^ lo1)%nat.
  Local Abbreviation C2 := (2 ^ lo2)%nat.
  Local Abbreviation rw := (rwX n1 ell lo1).
  Local Abbreviation SO := (SOX n1 ell lo1 kd).
  Local Abbreviation T := (TcD n1 ell lo1 kd nB nS tF tI).
  Local Abbreviation JBn := (map Z.to_nat (dt_JB T)).
  Local Abbreviation JSn := (map Z.to_nat (dt_JS T)).
  Local Abbreviation fv := (map to_F).
  Local Abbreviation rhoGF := (to_F (nth 0 (dt_rhoG T) xzero)).
  Local Abbreviation rhoTF := (to_F (nth 0 (dt_rhoT T) xzero)).
  Local Abbreviation clF := (to_F (nth 0 (dt_cl T) xzero)).
  Local Abbreviation dBx := (dBr lo1 kd base off E).
  Local Abbreviation sRx := (sRowZ lo2 s).
  Local Abbreviation eRx := (eRowZ lo2 e).
  Local Abbreviation dtsWx := (ExecZkDecL.dtsW n1 ell lo1 lo2 kd base off s e E).
  Local Abbreviation stabWx := (ExecZkDecL.stabW n1 ell lo1 lo2 kd base off s e E).
  Local Abbreviation etabWx := (ExecZkDecL.etabW n1 ell lo1 lo2 kd base off s e E).
  (* the statement, in GF(q^2) *)
  Local Abbreviation aF := (map to_F (aDX a)).
  Local Abbreviation bF := (map to_F (bDX b)).
  Local Abbreviation ppF := (to_F (bx pplain)).
  Local Abbreviation offF := (to_F (bx off)).
  Local Abbreviation usFD := (fun i => map to_F (nth i (usX us) [])).
  Local Abbreviation tsFD := (fun i => map to_F (nth i (tsX ts) [])).
  Local Abbreviation specsJ := (ZkDecLayer.specsD n1 ell dtsWx stabWx etabWx (fv (dt_rz T)) (fv (dt_rt T))).
  Local Abbreviation dGm := (map (degZ m base) (seq 0 m)).
  Local Abbreviation dTm := (map (degZ n1 3) (seq 0 n1)).
  Local Abbreviation RLD := (RL2 lf2 specsJ dGm dTm).
  Local Abbreviation coinsK := (coinsDO n1 ell lo1 lo2 kd nqB nqS dBx (dSw lo2 sRx eRx) JBn JSn).
  Local Abbreviation honLJ := (@honDL Fq2 fzero fone fadd fmul fsub fopp finv n1 ell base dtsWx stabWx etabWx
                                 (fv (dt_tz T)) (fv (dt_kG T)) (fv (dt_rz T)) (fv (dt_tt T)) (fv (dt_kT T)) (fv (dt_rt T))
                                 rhoGF rhoTF).
  Local Abbreviation simLJ := (@simDL Fq2 fzero fone fadd fmul fsub finv (fv (dt_rz T)) (fv (dt_rt T)) rhoGF rhoTF).
  Local Abbreviation hon2J := (hon2D n1 ell lo1 lo2 kd base (zq_of omB) (zq_of omS) dBx sRx eRx aF ppF usFD
                                 (fv (dt_th T)) (fv (dt_th1 T)) (fv (dt_th2 T)) (fv (dt_rz T)) (fv (dt_rt T)) (fv (dt_kp T))
                                 clF (fv (dt_gB T)) (fv (dt_gS T)) (dt_JB T) (dt_JS T)).
  Local Abbreviation sim2J := (sim2D n1 ell lo1 kd base (zq_of omB) (zq_of omS) aF bF ppF offF usFD tsFD
                                 (fv (dt_th T)) (fv (dt_th1 T)) (fv (dt_th2 T)) (fv (dt_tz T)) (fv (dt_kG T)) (fv (dt_rz T))
                                 (fv (dt_tt T)) (fv (dt_kT T)) (fv (dt_rt T)) rhoGF rhoTF (fv (dt_kp T)) clF
                                 (fv (dt_gB T)) (fv (dt_gS T)) (dt_JB T) (dt_JS T)).

  (* the extracted prover with the table challenger, on prover coins k *)
  Definition proveD (k : dcoins) : option dparts :=
    xdec_prove_partsG n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS tag pplain off a b us ts s e E k (gFt tF) (gIt tI).

  (* the prover coins of model coins: layer coins x (mask table) and opening coins y (pads, masks) *)
  Definition kcOfD (x : @rand2 F) (y : @o3 Zq F) : dcoins :=
    dkz lo1 lo2 k0 (kmOf x) (fst (fst y)) (snd (fst y)) (fst (fst (snd y))) (snd (fst (snd y)))
        (fst (snd (snd y))) (snd (snd (snd y))).

  (* what the verifier sees of a proof, as field elements: the layer messages, and mu, the slot and
     proximity vectors and the opened column entries (as the verifier reads them, row by row) *)
  Definition XePD (P : dparts) (i j : nat) : F := to_F (dXe (dfmk n1 ell lo1 kd P T) i j).
  Definition viewPD (P : dparts) :=
    ((map to_F (pzG P ++ pzT P), map to_F (pG P), map (map to_F) (pmG P), map (map to_F) (pmT P)),
     (to_F (pmu P), [map to_F (pvS1 P); map to_F (pvS2 P)], [map to_F (pvSs P); map to_F (pvSe P); map to_F (pvSm P)],
      map to_F (ppvB P), map to_F (ppvS P),
      map (fun i => map (XePD P i) JBn) (seq 0 SO),
      map (fun i => map (XePD P (SO + i)) JSn) (seq 0 11))).

  (* the same values, from a transcript of the model (layer view, opening transcript) *)
  Definition ELD (v : @view2 F) :=
    (fst v, [fst (fst (snd v)); fst (snd (snd v))],
     ExecZkMain.encM (dGX n1 ell base) (snd (fst (snd v))), ExecZkMain.encM (dTX n1) (snd (snd (snd v)))).
  Definition EOD (o : @otr3 Zq F) :=
    let '(mu, ((vB, pvB0), (vS, pvS0)), (ysB, ysS), ((eB, eqB), (eS, eqS))) := o in
    (mu, vB, vS, pvB0, pvS0,
     map (fun i => if Nat.ltb i (kd * rw) then map emb (nth i ysB []) else nth (i - kd * rw) (six eB eqB) []) (seq 0 SO),
     map (fun i => if Nat.ltb i 3 then map emb (nth i ysS []) else nth (i - 3) (eightD eS eqS) []) (seq 0 11)).

  Hypothesis Hp : dpok n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS.
  Hypothesis Hk0 : dcok n1 ell lo1 lo2 kd base nB nqB nS nqS k0.
  Hypothesis Hw : dwshape n1 ell s e E.
  Hypothesis Hn1 : (1 <= n1)%nat.
  Hypothesis HbaseQ : (Z.of_nat (Nat.max (2 * base + 2) 8) < Q)%Z.
  Hypothesis Hdmax : (2 * base + 1 <= DMAX)%nat.
  Hypothesis Hlo1 : (lo1 <= m)%nat.
  (* the statement and witness satisfy the relation, as completeness assumes it (ExecDecComplete.v) *)
  Hypothesis Hdv : dvalid n1 ell kd base pplain off a b us ts s e E.
  Lemma Hts : ternZ s.
  Proof. exact (proj1 Hdv). Qed.
  Lemma Hte : ternZ e.
  Proof. exact (proj1 (proj2 Hdv)). Qed.
  (* hence the model's witness on the witness tables (DecSound.v) *)
  Lemma Hwit : @is_dec_witness Fq2 fzero fone fadd fmul fsub fopp aF bF ppF offF n1 ell base usFD tsFD
                 dtsWx stabWx etabWx (@rangep Fq2 fzero fone fadd fmul fopp base).
  Proof.
    apply (dvalid_witW n1 ell lo1 lo2 kd base pplain off a b us ts s e E Hw); [| exact Hdv].
    destruct Hp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & hb). exact hb.
  Qed.
  (* the challenges: those the prover accepts (good_tabD), and those the simulation of Theorem 7.1
     needs (ZkDecJoin.dec_zk); the column indices are a possible output of the challenger get_I *)
  Hypothesis Hgt : good_tabD n1 ell lo1 kd nB nS tF tI.
  Hypothesis Hgood : @ZkMix.goodspecs Fq2 fzero fone fmul fsub specsJ.
  Hypothesis HnB : forall i j, (i < nB)%nat -> (j < nB)%nat -> @pw Zq qone qmul (zq_of omB) i = @pw Zq qone qmul (zq_of omB) j -> i = j.
  Hypothesis HnS : forall i j, (i < nS)%nat -> (j < nS)%nat -> @pw Zq qone qmul (zq_of omS) i = @pw Zq qone qmul (zq_of omS) j -> i = j.
  Hypothesis HomB0 : zq_of omB <> qzero.
  Hypothesis HomS0 : zq_of omS <> qzero.
  Hypothesis HdJB : exists c nm c', get_I c (sb nm) nqB (Z.of_nat nB) = Some (dt_JB T, c').
  Hypothesis HdJS : exists c nm c', get_I c (sb nm) nqS (Z.of_nat nS) = Some (dt_JS T, c').

  Lemma JBlenD : List.length JBn = nqB.
  Proof.
    destruct HdJB as (c & nm & c' & h). rewrite length_map.
    exact (drawn_count _ _ _ nm _ (proj1 (proj2 (proj2 Hp))) (ex_intro _ c (ex_intro _ c' h))).
  Qed.
  Lemma JSlenD : List.length JSn = nqS.
  Proof.
    destruct HdJS as (c & nm & c' & h). rewrite length_map.
    exact (drawn_count _ _ _ nm _ (proj1 (proj2 (proj2 (proj2 (proj2 Hp))))) (ex_intro _ c (ex_intro _ c' h))).
  Qed.

  Lemma specsJ_len : List.length specsJ = (kd + 2)%nat.
  Proof. unfold specsD. rewrite length_app, length_map, dtsW_len. reflexivity. Qed.

  Lemma o3_shapedD : forall pB pS mB qB mS qS, In (pB, pS, (mB, qB, (mS, qS))) coinsK ->
    shapedD n1 ell lo1 kd kB nqB kS nqS pB pS mB qB mS qS.
  Proof.
    intros pB pS mB qB mS qS hy. unfold coinsDO in hy.
    apply (proj1 (O3L_In lq lq_all lf2 lf2_all _ _ _ _ _ _ _ _ _ _ _)) in hy.
    destruct hy as ((lpB & hpB) & (lpS & hpS) & (lmB & hmB) & lqB & (lmS & hmS) & lqS).
    unfold ZkOpen.lens in hpB, hpS. rewrite JBlenD in hpB. rewrite JSlenD in hpS.
    unfold ZkDecOpen.datasB in lpB. unfold ZkDecOpen.datasS in lpS. rewrite length_map, length_seq in lpB, lpS.
    pose proof Hp as (hkB & hkS & _). rewrite hkB, hkS.
    unfold shapedD. repeat split; assumption.
  Qed.

  Lemma shapedD_o3 : forall pB pS mB qB mS qS, shapedD n1 ell lo1 kd kB nqB kS nqS pB pS mB qB mS qS ->
    In (pB, pS, (mB, qB, (mS, qS))) coinsK.
  Proof.
    intros pB pS mB qB mS qS (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10).
    pose proof Hp as (hkB & hkS & _). rewrite hkB in h6, h7. rewrite hkS in h9, h10.
    unfold coinsDO. apply (proj2 (O3L_In lq lq_all lf2 lf2_all _ _ _ _ _ _ _ _ _ _ _)).
    unfold shaped_o3, shapedP, shapedM, ZkOpen.lens. rewrite JBlenD, JSlenD.
    unfold ZkDecOpen.datasB, ZkDecOpen.datasS. rewrite !length_map, !length_seq. repeat split; assumption.
  Qed.

  Ltac pairs := repeat match goal with |- (_, _) = (_, _) => apply (f_equal2 pair) end.

  (* one run: the view of the proof is the model's honest transcript *)
  Theorem run_viewD : forall x y, In x RLD -> In y coinsK ->
    exists P, proveD (kcOfD x y) = Some P /\ viewPD P = (ELD (honLJ x), EOD (hon2J x y)).
  Proof.
    intros x y hx hy.
    pose proof (proj1 (RL2_In lf2 lf2_all specsJ dGm dTm x) hx) as hsh.
    destruct x as [avs [[aG csG] [aT csT]]]. destruct hsh as (h0 & hG & hT). cbn [fst snd] in h0, hG, hT.
    rewrite specsJ_len in h0. rewrite <-dGX_eq in hG. rewrite <-dTX_eq in hT.
    destruct y as [[pB pS] [[mB qB] [mS qS]]]. pose proof (o3_shapedD _ _ _ _ _ _ hy) as hZ.
    unfold kcOfD. cbn [fst snd].
    set (kc := dkz lo1 lo2 k0 (kmOf (avs, ((aG, csG), (aT, csT)))) pB pS mB qB mS qS).
    destruct (dprove_some n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS tag pplain off a b us ts s e E tF tI kc Hgt)
      as [P eP].
    exists P. split; [exact eP |].
    destruct (dprove_transcriptG n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS tag pplain off a b us ts s e E kc
                (gFt tF) (gIt tI) P eP) as [T' hT'].
    pose proof (drun_chal n1 ell lo1 lo2 kd base nB nqB nS nqS omB omS pplain off a us s e E tF tI kc P T' hT') as hc.
    destruct (xdec_prove_refines n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS omB omS pplain off a us s e E k0
                (gFt tF) (gIt tI) (gFt_shape tF) (gIt_range tI) avs aG aT csG csT pB pS mB qB mS qS
                Hp Hk0 Hw Hn1 HbaseQ Hdmax Hlo1 Hts Hte h0 hG hT hZ P T' hT') as [hL hO].
    cbv beta in hL, hO.
    rewrite (dfmk_chal n1 ell lo1 kd P T' _ hc) in hO.
    destruct hc as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17).
    rewrite ?e1, ?e2, ?e3, ?e4, ?e5, ?e6, ?e7, ?e8, ?e9, ?e10, ?e11, ?e12, ?e13, ?e14, ?e15, ?e16, ?e17 in hL.
    rewrite ?e1, ?e2, ?e3, ?e4, ?e5, ?e6, ?e7, ?e8, ?e9, ?e10, ?e11, ?e12, ?e13, ?e14, ?e15, ?e16, ?e17 in hO.
    destruct hL as (l1 & l2 & l3 & l4).
    unfold viewPD, ELD. cbn [fst snd].
    revert hO. generalize (hon2J (avs, ((aG, csG), (aT, csT))) (pB, pS, ((mB, qB), (mS, qS)))).
    intros [[[mu [[vB pvB0] [vS pvS0]]] [ysB ysS]] [[eB eqB] [eS eqS]]] hO.
    destruct hO as (o1 & o2 & o3 & o4 & o5 & o6 & o7 & o8 & o9).
    unfold EOD. pairs.
    - exact l1.
    - exact l2.
    - exact l3.
    - exact l4.
    - exact o1.
    - exact o2.
    - exact o3.
    - exact o4.
    - exact o5.
    - apply map_ext_in. intros i hi. apply in_seq in hi. unfold SOX in hi.
      destruct (Nat.ltb i (kd * rw)) eqn:ei.
      + apply Nat.ltb_lt in ei. exact (o6 i ei).
      + apply Nat.ltb_ge in ei.
        replace (XePD P i) with (XePD P (kd * rw + (i - kd * rw))) by (f_equal; lia).
        exact (o7 (i - kd * rw)%nat ltac:(lia)).
    - apply map_ext_in. intros i hi. apply in_seq in hi.
      destruct (Nat.ltb i 3) eqn:ei.
      + apply Nat.ltb_lt in ei. exact (o8 i ei).
      + apply Nat.ltb_ge in ei.
        replace (XePD P (SO + i)) with (XePD P (SO + 3 + (i - 3))) by (f_equal; lia).
        exact (o9 (i - 3)%nat ltac:(lia)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* over all model coins *)

  Local Abbreviation Kx := (list_prod RLD coinsK).

  Lemma TD_lengths :
    List.length (dt_th T) = ell /\ List.length (dt_th1 T) = n1 /\ List.length (dt_th2 T) = n1
    /\ List.length (dt_rz T) = m /\ List.length (dt_rt T) = n1 /\ List.length (dt_kp T) = (kd + 6)%nat.
  Proof.
    cbn [TcD dt_th dt_th1 dt_th2 dt_rz dt_rt dt_kp]. rewrite !length_map, !length_seq, !(fun n v => proj1 (fitF_shape n v)).
    repeat split.
  Qed.

  Lemma HdBx : forall i, (i < kd * DecLayout.rwD n1 ell lo1)%nat -> List.length (dBx i) = C1.
  Proof.
    intros i hi. unfold dBr. rewrite length_map, padrow_length; [cbn [List.length]; lia |].
    assert (hi' : (i < List.length (digrows lo1 kd base off E))%nat)
      by (unfold digrows; rewrite (digrows_len n1 ell lo1 kd base off s e E Hw); exact hi).
    pose proof (nth_In _ [] hi') as hin. unfold digrows in hin. apply in_flat_map in hin.
    destruct hin as (d & _ & hd).
    exact (proj1 (Forall_forall _ _) (proj2 (dig_split n1 ell lo1 base off s e E Hw d)) _ hd).
  Qed.

  Lemma HsRx : List.length sRx = C2.
  Proof.
    pose proof Hw as (_ & _ & hs & _). pose proof Hp as (_ & _ & _ & _ & _ & _ & _ & hNC & _).
    unfold sRowZ. rewrite length_map, padrow_length; [cbn [List.length]; lia |].
    unfold sZ. rewrite length_map. lia.
  Qed.
  Lemma HeRx : List.length eRx = C2.
  Proof.
    pose proof Hw as (_ & _ & _ & he). pose proof Hp as (_ & _ & _ & _ & _ & _ & _ & hNC & _).
    unfold eRowZ. rewrite length_map, padrow_length; [cbn [List.length]; lia |].
    unfold eZ. rewrite length_map. lia.
  Qed.

  Lemma HmaskD : (2 * (kd + 2 + (1 + dsumL dGm) + (1 + dsumL dTm)) <= C2)%nat.
  Proof.
    pose proof Hp as (_ & _ & _ & _ & _ & _ & hm & _).
    rewrite <-dGX_eq, <-dTX_eq, !dsumL_list_sum. exact hm.
  Qed.

  (* dec_zk at the table's challenges, through the encoding *)
  Lemma dhon_sim : Permutation (map (fun p => Some (ELD (honLJ (fst p)), EOD (hon2J (fst p) (snd p)))) Kx)
                               (map (fun v => Some (ELD (simLJ (fst v)), EOD (sim2J (fst v) (snd v)))) Kx).
  Proof.
    destruct TD_lengths as (Hth & Hth1 & Hth2 & Hrz & Hrt & Hkp).
    destruct Hgt as (HrG & HrT).
    pose proof Hp as (_ & _ & HnBp & _ & HnSp & _ & _ & HNC2 & _).
    pose proof (dec_zk n1 ell lo1 lo2 kd base nqB nB nqS nS (zq_of omB) (zq_of omS) dBx sRx eRx HdBx HsRx HeRx
                  aF bF ppF offF usFD tsFD (fv (dt_th T)) (fv (dt_th1 T)) (fv (dt_th2 T)) (fv (dt_tz T)) (fv (dt_kG T))
                  (fv (dt_rz T)) (fv (dt_tt T)) (fv (dt_kT T)) (fv (dt_rt T)) rhoGF rhoTF Hn1 Hlo1
                  ltac:(rewrite length_map; exact Hth) ltac:(rewrite length_map; exact Hth1)
                  ltac:(rewrite length_map; exact Hth2) ltac:(rewrite length_map; exact Hrz)
                  ltac:(rewrite length_map; exact Hrt) Hwit (fv (dt_kp T)) clF HbaseQ
                  (xnz_sound _ HrG) (xnz_sound _ HrT) HNC2 HmaskD
                  (fv (dt_gB T)) (fv (dt_gS T)) (dt_JB T) (dt_JS T) _ _ HnBp HnSp HdJB HdJS HnB HnS HomB0 HomS0
                  ltac:(rewrite length_map; exact Hkp) Hgood) as hz.
    cbv beta in hz.
    apply (Permutation_map (fun lo => Some (ELD (fst lo), EOD (snd lo)))) in hz. rewrite !map_map in hz.
    cbv beta in hz. cbn [fst snd] in hz. exact hz.
  Qed.

  (* the runs, coin by coin, are the model's honest transcripts *)
  Lemma druns_hon :
    map (fun p => option_map viewPD (proveD (kcOfD (fst p) (snd p)))) Kx
    = map (fun p => Some (ELD (honLJ (fst p)), EOD (hon2J (fst p) (snd p)))) Kx.
  Proof.
    apply map_ext_in. intros [x y] hin. apply in_prod_iff in hin. destruct hin as [hx hy].
    destruct (run_viewD x y hx hy) as (P & eP & eV). cbn [fst snd]. rewrite eP. cbn [option_map]. rewrite eV. reflexivity.
  Qed.

  Theorem xdec_zk_runs :
    Permutation (map (fun p => option_map viewPD (proveD (kcOfD (fst p) (snd p)))) Kx)
                (map (fun v => Some (ELD (simLJ (fst v)), EOD (sim2J (fst v) (snd v)))) Kx).
  Proof. rewrite druns_hon. exact dhon_sim. Qed.

  (* ---------------------------------------------------------------- *)
  (* the prover's coins: the records of the prover's shapes, entries in [0, q), salts of k0 *)

  Definition PCokD (k : dcoins) : Prop :=
    dcok n1 ell lo1 lo2 kd base nB nqB nS nqS k /\ dcoins_red k /\ dsB k = dsB k0 /\ dsS k = dsS k0.

  Lemma kcOf_okD : forall x y, In x RLD -> In y coinsK -> PCokD (kcOfD x y).
  Proof.
    intros x y hx hy.
    pose proof (proj1 (RL2_In lf2 lf2_all specsJ dGm dTm x) hx) as hsh.
    destruct x as [avs [[aG csG] [aT csT]]]. destruct hsh as (h0 & hG & hT). cbn [fst snd] in h0, hG, hT.
    rewrite specsJ_len in h0. rewrite <-dGX_eq in hG. rewrite <-dTX_eq in hT.
    destruct y as [[pB pS] [[mB qB] [mS qS]]]. pose proof (o3_shapedD _ _ _ _ _ _ hy) as hZ.
    unfold kcOfD. cbn [fst snd].
    split; [| split; [| split]]; try reflexivity.
    - exact (dkz_ok n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS k0 Hp Hk0 _ pB pS mB qB mS qS
               (km_lenD n1 ell kd base avs aG aT csG csT h0 hG hT) hZ).
    - unfold dcoins_red, drowsRed, dkz. cbn [dfB dpB dfS dpS dmask]. unfold LBd, LSd.
      repeat split;
        first [ apply red_of_F
              | apply Forall_app; split;
                  [ apply Forall_map, Forall_forall; intros r _; apply red_mapZof
                  | apply Forall_map; repeat constructor; apply Forall_skipn'; first [apply red_reZ | apply red_imZ] ]
              | apply Forall_map; repeat constructor; apply Forall_firstn'; first [apply red_reZ | apply red_imZ] ].
  Qed.

  Lemma kcOf_ontoD : forall k, PCokD k -> exists x y, In x RLD /\ In y coinsK /\ k = kcOfD x y.
  Proof.
    intros k (hk & hr & s1 & s2).
    destruct (ddecode_shaped n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS k Hp hk hr) as (h7 & hG & hT & hZ).
    exists (xDd n1 ell kd base k).
    exists (pBDd n1 ell lo1 kd k, pSDd k, ((mBDd n1 ell lo1 kd k, qBDd n1 ell lo1 kd k), (mSDd k, qSDd k))).
    split; [| split].
    - apply (proj2 (RL2_In lf2 lf2_all specsJ dGm dTm _)).
      unfold shaped_rand2, xDd. cbn [fst snd]. rewrite specsJ_len, <-dGX_eq, <-dTX_eq. repeat split; assumption.
    - apply shapedD_o3. exact hZ.
    - rewrite (dcoins_onto n1 ell lo1 lo2 kd base nB nqB nS nqS k hk hr) at 1.
      unfold kcOfD. cbn [fst snd]. unfold dkz. rewrite s1, s2. reflexivity.
  Qed.

  Lemma kcOf_injD : forall p p', In p Kx -> In p' Kx -> kcOfD (fst p) (snd p) = kcOfD (fst p') (snd p') -> p = p'.
  Proof.
    intros [x y] [x' y'] hp hp' ee. apply in_prod_iff in hp, hp'. destruct hp as [hx hy]. destruct hp' as [hx' hy'].
    pose proof (proj1 (RL2_In lf2 lf2_all specsJ dGm dTm x) hx) as hsh.
    pose proof (proj1 (RL2_In lf2 lf2_all specsJ dGm dTm x') hx') as hsh'.
    destruct x as [avs [[aG csG] [aT csT]]]. destruct hsh as (h0 & hG & hT). cbn [fst snd] in h0, hG, hT.
    destruct x' as [avs' [[aG' csG'] [aT' csT']]]. destruct hsh' as (h0' & hG' & hT'). cbn [fst snd] in h0', hG', hT'.
    rewrite specsJ_len in h0, h0'. rewrite <-dGX_eq in hG, hG'. rewrite <-dTX_eq in hT, hT'.
    destruct y as [[pB pS] [[mB qB] [mS qS]]]. destruct y' as [[pB' pS'] [[mB' qB'] [mS' qS']]].
    pose proof (o3_shapedD _ _ _ _ _ _ hy) as hZ. pose proof (o3_shapedD _ _ _ _ _ _ hy') as hZ'.
    unfold kcOfD in ee. cbn [fst snd] in ee.
    pose proof (dcoins_back n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS k0 avs aG aT csG csT pB pS mB qB mS qS
                  Hp h0 hG hT hZ) as (b1 & b2 & b3 & b4 & b5 & b6 & b7).
    pose proof (dcoins_back n1 ell lo1 lo2 kd base kB nB nqB kS nS nqS k0 avs' aG' aT' csG' csT' pB' pS' mB' qB' mS' qS'
                  Hp h0' hG' hT' hZ') as (b1' & b2' & b3' & b4' & b5' & b6' & b7').
    rewrite ee in b1, b2, b3, b4, b5, b6, b7.
    congruence.
  Qed.

  (* Theorem 7.1 (zero knowledge) for the extracted decryption prover: fix the challenges (a table,
     by name). Over every list PC that enumerates the prover's coin records once each (shapes of
     dcok, entries in [0, q), the salts of k0), the field elements of the proofs the extracted
     prover returns are a permutation of the simulated ones over the simulator's coins. The
     simulator takes the statement and the challenges, not the witness (simDL, sim2D). The
     witness hypothesis is dvalid, the one of completeness. *)
  Theorem xdec_zk_extracted : forall PC, NoDup PC -> (forall k, In k PC <-> PCokD k) ->
    Permutation (map (fun k => option_map viewPD (proveD k)) PC)
                (map (fun v => Some (ELD (simLJ (fst v)), EOD (sim2J (fst v) (snd v)))) Kx).
  Proof.
    intros PC hnd hin.
    assert (ndK : NoDup Kx).
    { apply NoDup_list_prod.
      - apply RL2_NoDup. exact lf2_NoDup.
      - exact (O3L_NoDup lq lq_NoDup lf2 lf2_NoDup JBn JSn (ZkDecOpen.datasB n1 ell lo1 kd dBx)
                 (ZkDecOpen.datasS (dSw lo2 sRx eRx)) (C1 + nqB) 2 (C1 + nqB) (C2 + nqS) 3 (C2 + nqS)). }
    assert (hperm : Permutation PC (map (fun p => kcOfD (fst p) (snd p)) Kx)).
    { apply NoDup_Permutation; [exact hnd | |].
      - apply NoDup_map_NoDup_ForallPairs; [| exact ndK]. intros p p' hp hp' ee. exact (kcOf_injD p p' hp hp' ee).
      - intro k. rewrite hin. split.
        + intro hk. destruct (kcOf_ontoD k hk) as (x & y & hx & hy & ->).
          apply in_map_iff. exists (x, y). split; [reflexivity | apply in_prod; assumption].
        + intro h. apply in_map_iff in h. destruct h as ([x y] & <- & h). apply in_prod_iff in h.
          exact (kcOf_okD x y (proj1 h) (proj2 h)). }
    apply Permutation_trans with (map (fun k => option_map viewPD (proveD k)) (map (fun p => kcOfD (fst p) (snd p)) Kx)).
    - apply Permutation_map. exact hperm.
    - rewrite map_map. exact xdec_zk_runs.
  Qed.

End DZk.
