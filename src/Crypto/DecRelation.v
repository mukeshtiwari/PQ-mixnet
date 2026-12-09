(* DecRelation.v

   The soundness theorem of the decryption proof speaks of is_dec_witness
   (DecSound.v): digit tables dts on the cube {0,1}^(n1+ell) and tables
   stab, etab on {0,1}^n1. The paper's decryption relation speaks of
   polynomials: ternary s, e and noise polynomials E_i with

       (K)  b = a s + p e,        (D)  t_i = s u_i + p E_i,

   every coefficient of E_i in a window of B = base^kd consecutive values.

   Rdec is that relation with lists of coefficients. Over a field the
   window reads: the coefficient is nF v - offB for some v < B (offB = B/2
   in the protocol).

   Theorem dec_witness_iff_Rdec. Read the tables as lists,

       sK = [stab (pt x)]_{x < N},   eK = [etab (pt x)]_{x < N},
       E_i = [sum_d base^d * dts_d (pt x ++ pt i) - offB]_{x < N}.

   Then

       is_dec_witness  <->  every digit is nF v for some v < base
                            /\ Rdec us ts sK eK [E_i]_{i < tau}.

   So what the extractor of Theorem 7.1 outputs is a witness of Rdec. *)

From Stdlib Require Import Utf8 List Lia Bool setoid_ring.Field Permutation PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots.
From Crypto Require Import Counting LogDer Mle Negacyclic Bgv CubeIndex DecSound MixRelation.
Import ListNotations.

Section DecRelation.

  Context
    {F : Type} {zero one : F} {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hf : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field field : (@field_theory_for_stdlib_tactic F eq zero one opp add mul sub inv div Hf).

  Local Infix "+" := add.
  Local Infix "*" := mul.
  Local Infix "-" := sub.
  Local Abbreviation nF := (@nF F zero one add).
  Local Abbreviation cube := (@cube F zero one).
  Local Abbreviation pt := (@pt F zero one).
  Local Abbreviation ternary := (@ternary F zero one opp).
  Local Abbreviation nmul := (@nmul F zero add mul opp).
  Local Abbreviation peval := (@eval F zero add mul).
  Local Abbreviation rangep := (@rangep F zero one add mul opp).

  (* The decryption relation. Statement: a, b, us, ts. Witness: s, e, Es. *)
  Definition Rdec (N tau B : nat) (a b : list F) (pp offB : F) (us ts : list (list F))
      (s e : list F) (Es : list (list F)) : Prop :=
    length us = tau /\ length ts = tau /\ length Es = tau /\
    length s = N /\ length e = N /\ ternary s /\ ternary e /\
    (forall E, In E Es ->
       length E = N /\ Forall (fun c => exists v, (v < B)%nat /\ c = nF v - offB) E) /\
    (forall i x, (i < tau)%nat -> (x < N)%nat ->
       nth x (nth i ts []) zero = nth x (nmul (nth i us []) s) zero + pp * nth x (nth i Es []) zero) /\
    (forall x, (x < N)%nat -> nth x b zero = nth x (nmul a s) zero + pp * nth x e zero).

  Variables (a b : list F) (pp offB : F).
  Variables n1 ell base kd : nat.
  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation tau := (2 ^ ell)%nat.
  Local Abbreviation m := (n1 + ell)%nat.

  Variables us ts : nat -> list F.
  Variable dts : list (list F -> F).
  Variables stab etab : list F -> F.
  Hypothesis Hdts : length dts = kd.

  Local Abbreviation sK := (@sK F zero one n1 stab).
  Local Abbreviation eK := (@eK F zero one n1 etab).
  Local Abbreviation Ecoef := (@Ecoef F zero one add mul sub offB n1 ell base dts).
  Local Abbreviation Esum := (@Esum F zero one add mul base).

  Definition usL : list (list F) := map us (seq 0 tau).
  Definition tsL : list (list F) := map ts (seq 0 tau).
  Definition EL : list (list F) := map (fun i => map (Ecoef i) (seq 0 N)) (seq 0 tau).

  Definition digits_ok : Prop :=
    forall T, In T dts -> forall bq, In bq (cube m) -> exists v, (v < base)%nat /\ T bq = nF v.

  Lemma EL_nth : forall i x, (i < tau)%nat -> (x < N)%nat -> nth x (nth i EL []) zero = Ecoef i x.
  Proof.
    intros i x hi hx. unfold EL. rewrite nth_map_seq by exact hi. exact (nth_map_seq (Ecoef i) N x zero hx).
  Qed.

  Lemma sK_nth : forall x, (x < N)%nat -> nth x sK zero = stab (pt n1 x).
  Proof. intros x hx. unfold DecSound.sK. exact (nth_map_seq (fun x => stab (pt n1 x)) N x zero hx). Qed.

  Lemma eK_nth : forall x, (x < N)%nat -> nth x eK zero = etab (pt n1 x).
  Proof. intros x hx. unfold DecSound.eK. exact (nth_map_seq (fun x => etab (pt n1 x)) N x zero hx). Qed.

  Theorem dec_witness_iff_Rdec :
    @is_dec_witness F zero one add mul sub opp a b pp offB n1 ell base us ts dts stab etab (rangep base)
    <-> digits_ok /\ Rdec N tau (base ^ kd) a b pp offB usL tsL sK eK EL.
  Proof.
    unfold DecSound.is_dec_witness, digits_ok, Rdec. split.
    + intros (hd & ht & hD & hK).
      assert (hdig : forall T, In T dts -> forall bq, In bq (cube m) -> exists v, (v < base)%nat /\ T bq = nF v).
      { intros T hT bq hbq. apply (@rangep_root F zero one add mul sub div opp inv Fdec Hf). exact (hd T hT bq hbq). }
      split; [exact hdig |].
      split; [unfold usL; rewrite length_map, length_seq; reflexivity |].
      split; [unfold tsL; rewrite length_map, length_seq; reflexivity |].
      split; [unfold EL; rewrite length_map, length_seq; reflexivity |].
      split; [unfold DecSound.sK; rewrite length_map, length_seq; reflexivity |].
      split; [unfold DecSound.eK; rewrite length_map, length_seq; reflexivity |].
      split.
      { unfold Bgv.ternary. apply Forall_forall. intros c hc. unfold DecSound.sK in hc.
        apply in_map_iff in hc. destruct hc as (x & <- & _). exact (proj1 (ht _ (pt_cube n1 x))). }
      split.
      { unfold Bgv.ternary. apply Forall_forall. intros c hc. unfold DecSound.eK in hc.
        apply in_map_iff in hc. destruct hc as (x & <- & _). exact (proj2 (ht _ (pt_cube n1 x))). }
      split.
      { intros E hE. unfold EL in hE. apply in_map_iff in hE. destruct hE as (i & <- & _).
        split; [rewrite length_map, length_seq; reflexivity |].
        apply Forall_forall. intros c hc. apply in_map_iff in hc. destruct hc as (x & <- & _).
        destruct (@Esum_digits F zero one add mul sub div opp inv Hf 1%nat base (le_n 1) [] (Nat.le_0_l _) dts 0%nat (pt n1 x ++ pt ell i)) as (v & hv & ev).
        { intros T hT. apply (hdig T hT). apply cube_app; apply pt_cube. }
        exists v. split; [rewrite <-Hdts; exact hv |].
        unfold DecSound.Ecoef. rewrite ev. cbn [Nat.pow]. rewrite Nat.mul_1_l. reflexivity. }
      split.
      { intros i x hi hx. unfold tsL, usL. rewrite !nth_map_seq by exact hi. rewrite EL_nth by assumption.
        specialize (hD i x hi hx). unfold DecSound.Dcoef in hD.
        transitivity ((nth x (ts i) zero - nth x (nmul (us i) sK) zero - pp * Ecoef i x)
                      + (nth x (nmul (us i) sK) zero + pp * Ecoef i x)); [field |].
        rewrite hD. field. }
      { intros x hx. specialize (hK x hx). unfold DecSound.Kcoef in hK.
        transitivity ((nth x b zero - nth x (nmul a sK) zero - pp * nth x eK zero)
                      + (nth x (nmul a sK) zero + pp * nth x eK zero)); [field |].
        rewrite hK. field. }
    + intros (hdig & _ & _ & _ & _ & _ & hts & hte & _ & hD & hK).
      unfold Bgv.ternary in hts, hte. rewrite Forall_forall in hts, hte.
      split.
      { intros T hT bq hbq. apply (@rangep_root F zero one add mul sub div opp inv Fdec Hf). exact (hdig T hT bq hbq). }
      split.
      { intros bq hbq. destruct (cube_pt n1 bq hbq) as (x & hx & ->).
        assert (hin : In x (seq 0 N)) by (apply in_seq; lia). split.
        - apply hts. unfold DecSound.sK. exact (in_map (fun x => stab (pt n1 x)) _ _ hin).
        - apply hte. unfold DecSound.eK. exact (in_map (fun x => etab (pt n1 x)) _ _ hin). }
      split.
      { intros i x hi hx. specialize (hD i x hi hx). unfold tsL, usL in hD.
        rewrite !nth_map_seq in hD by exact hi. rewrite EL_nth in hD by assumption.
        unfold DecSound.Dcoef. rewrite hD. field. }
      { intros x hx. unfold DecSound.Kcoef. rewrite (hK x hx). field. }
  Qed.

End DecRelation.
