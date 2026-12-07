(* ExecDecRelation.v

   Completeness of the extracted decryption prover (ExecDecComplete.v:
   xdec_complete) assumes dvalid: a witness (s, e, E) with coefficients in Z.
   Soundness (DecFinal.v: dec_theorem_7_1) speaks of is_dec_witness, which
   DecRelation.v shows to be the list relation Rdec on the extracted tables.

   Theorem dvalid_iff_Rdec. For a witness and a statement of the right
   shapes, dvalid holds exactly when the images in GF(q^2) of s, e, E
   satisfy Rdec with window size B = base^kd and offset off; the direction
   from Rdec to dvalid needs base^kd <= q.

   So the relation for which completeness is proven and the relation whose
   witness the extractor outputs are the same relation Rdec. *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots Counting LogDer Mle Negacyclic Bgv DecSound DecRelation.
From Examples Require Import ConcreteField ExecField ExecFFT ExecNadj ExecNtt ExecVerify ExecProveBase ExecRows ExecDec ExecDecComplete.
Import ListNotations.

Add Field fq2_field_rel : (@field_theory_for_stdlib_tactic Fq2 eq fzero fone fopp fadd fmul fsub finv fdiv Fq2_field).

Definition imf (z : Z) : Fq2 := to_F (bx z).
Definition imL (l : list Z) : list Fq2 := map to_F (map bx l).

Lemma imf_add : forall x y, imf (x + y) = fadd (imf x) (imf y).
Proof. intros x y. exact (xfft_to_F_bx_add x y). Qed.

Lemma imf_mod : forall z, imf (z mod Q) = imf z.
Proof. intro z. exact (to_F_bx_zm z). Qed.

Lemma imf_nat : forall n, imf (Z.of_nat n) = @nF Fq2 fzero fone fadd n.
Proof. intro n. exact (to_F_bz_nat n). Qed.

Lemma imf_inj : forall x y, (0 <= x < Q)%Z -> (0 <= y < Q)%Z -> imf x = imf y -> x = y.
Proof. exact bx_inj. Qed.

Lemma imL_nth : forall l x, nth x (imL l) fzero = imf (nth x l 0%Z).
Proof.
  intros l x. unfold imL, imf.
  rewrite (nth_map_dflt to_F _ x xzero fzero to_F_zero), (nth_map_dflt bx _ x 0%Z xzero eq_refl). reflexivity.
Qed.

Lemma imLL_nth : forall (ll : list (list Z)) i, nth i (map imL ll) [] = imL (nth i ll []).
Proof. intros ll i. exact (nth_map_dflt imL ll i [] [] eq_refl). Qed.

Lemma Q_pos : (1 < Q)%Z.
Proof. unfold Q. lia. Qed.

Lemma tern_imf : forall z,
  (zm z = 0%Z \/ zm z = 1%Z \/ zm z = (Q - 1)%Z) <-> @tern Fq2 fzero fone fopp (imf z).
Proof.
  intro z. pose proof Q_pos as hQ.
  assert (hz : (0 <= zm z < Q)%Z) by (apply Z.mod_pos_bound; lia).
  assert (e0 : imf 0 = fzero) by exact xfft_bz0.
  assert (e1 : imf 1 = fone) by exact xfft_to_F_bx1.
  assert (em : imf (Q - 1) = fopp fone) by exact to_F_bz_Qm1.
  unfold tern. rewrite <-(imf_mod z). fold (zm z). split.
  - intros [-> | [-> | ->]]; [left; exact e0 | right; left; exact e1 | right; right; exact em].
  - intros [h | [h | h]].
    + left. apply imf_inj; [exact hz | lia | rewrite h, e0; reflexivity].
    + right; left. apply imf_inj; [exact hz | lia | rewrite h, e1; reflexivity].
    + right; right. apply imf_inj; [exact hz | lia | rewrite h, em; reflexivity].
Qed.

Section DecRel.

  Variables n1 ell kd base : nat.
  Variables (pplain off : Z).
  Variables (a b : list Z) (us ts : list (list Z)).
  Variables (s e : list Z) (E : list (list Z)).

  Local Notation N := (2 ^ n1)%nat.
  Local Notation tau := (2 ^ ell)%nat.

  Hypothesis Hw : dwshape n1 ell s e E.
  Hypothesis Hus : List.length us = tau.
  Hypothesis Hts : List.length ts = tau.

  Definition Rdec_images : Prop :=
    @Rdec Fq2 fzero fone fadd fmul fsub fopp N tau (base ^ kd) (imL a) (imL b) (imf pplain) (imf off)
      (map imL us) (map imL ts) (imL s) (imL e) (map imL E).

  Lemma ternZ_imL : forall l, ternZ l <-> @ternary Fq2 fzero fone fopp (imL l).
  Proof.
    intro l. unfold ternZ, Bgv.ternary, imL. rewrite !Forall_forall. split.
    - intros h c hc. apply in_map_iff in hc. destruct hc as (y & <- & hy).
      apply in_map_iff in hy. destruct hy as (z & <- & hz). apply (tern_imf z), h, hz.
    - intros h z hz. apply tern_imf. apply h. unfold imf. apply in_map, in_map, hz.
  Qed.

  Lemma window_imf : forall z v, ((z + off) mod Q = Z.of_nat v)%Z ->
    imf z = fsub (@nF Fq2 fzero fone fadd v) (imf off).
  Proof.
    intros z v h. rewrite <-imf_nat, <-h, imf_mod, imf_add. field.
  Qed.

  Theorem dvalid_Rdec : dvalid n1 ell kd base pplain off a b us ts s e E -> Rdec_images.
  Proof.
    intros (hs & he & hr & hD & hK). destruct Hw as (hE1 & hE2 & hsl & hel).
    pose proof Q_pos as hQ. unfold Rdec_images, Rdec.
    split; [rewrite length_map; exact Hus |]. split; [rewrite length_map; exact Hts |].
    split; [rewrite length_map; exact hE1 |].
    split; [unfold imL; rewrite !length_map; exact hsl |]. split; [unfold imL; rewrite !length_map; exact hel |].
    split; [apply ternZ_imL; exact hs |]. split; [apply ternZ_imL; exact he |].
    split.
    { intros E0 hE0. apply in_map_iff in hE0. destruct hE0 as (l & <- & hl).
      rewrite Forall_forall in hE2. pose proof (hE2 l hl) as hll.
      split; [unfold imL; rewrite !length_map; exact hll |].
      destruct (In_nth E l [] hl) as (i & hi & <-). rewrite hE1 in hi.
      apply Forall_forall. intros c hc.
      destruct (In_nth _ c fzero hc) as (x & hx & <-). unfold imL in hx. rewrite !length_map, hll in hx.
      rewrite imL_nth.
      specialize (hr i x hi hx).
      assert (h0 : (0 <= (nth x (nth i E []) 0 + off) mod Q)%Z) by (apply Z.mod_pos_bound; lia).
      exists (Z.to_nat ((nth x (nth i E []) 0 + off) mod Q)%Z). split.
      - apply Nat2Z.inj_lt. rewrite Z2Nat.id, Nat2Z.inj_pow by exact h0. exact hr.
      - apply window_imf. rewrite Z2Nat.id by exact h0. reflexivity. }
    split.
    { intros i x hi hx. rewrite !imLL_nth, !imL_nth. exact (hD i x hi hx). }
    { intros x hx. rewrite !imL_nth. exact (hK x hx). }
  Qed.

  Theorem Rdec_dvalid : (Z.of_nat base ^ Z.of_nat kd <= Q)%Z ->
    Rdec_images -> dvalid n1 ell kd base pplain off a b us ts s e E.
  Proof.
    intros hB (_ & _ & _ & _ & _ & hs & he & hr & hD & hK). destruct Hw as (hE1 & hE2 & hsl & hel).
    pose proof Q_pos as hQ. unfold dvalid.
    split; [apply ternZ_imL; exact hs |]. split; [apply ternZ_imL; exact he |].
    split.
    { intros i x hi hx.
      assert (hin : In (nth i E []) E) by (apply nth_In; lia).
      rewrite Forall_forall in hE2. pose proof (hE2 _ hin) as hll.
      destruct (hr (imL (nth i E [])) (in_map imL _ _ hin)) as (_ & hf).
      rewrite Forall_forall in hf.
      destruct (hf (nth x (imL (nth i E [])) fzero)) as (v & hv & ev).
      { apply nth_In. unfold imL. rewrite !length_map, hll. exact hx. }
      rewrite imL_nth in ev.
      assert (hvZ : (Z.of_nat v < Z.of_nat base ^ Z.of_nat kd)%Z) by (rewrite <-Nat2Z.inj_pow; apply Nat2Z.inj_lt; exact hv).
      assert (e2 : ((nth x (nth i E []) 0 + off) mod Q = Z.of_nat v)%Z).
      { apply imf_inj; [apply Z.mod_pos_bound; lia | lia |].
        rewrite imf_mod, imf_add, ev, imf_nat. field. }
      rewrite e2. exact hvZ. }
    split.
    { intros i x hi hx. specialize (hD i x hi hx). rewrite !imLL_nth, !imL_nth in hD. exact hD. }
    { intros x hx. specialize (hK x hx). rewrite !imL_nth in hK. exact hK. }
  Qed.

  Theorem dvalid_iff_Rdec : (Z.of_nat base ^ Z.of_nat kd <= Q)%Z ->
    dvalid n1 ell kd base pplain off a b us ts s e E <-> Rdec_images.
  Proof. intro hB. split; [exact dvalid_Rdec | exact (Rdec_dvalid hB)]. Qed.

End DecRel.
