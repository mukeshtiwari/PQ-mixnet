(* MixRelation.v

   The soundness theorems speak of is_witness (MixSound.v): tables W1, W2,
   W3 on the cube {0,1}^(n1+ell) and sg on {0,1}^ell. The completeness and
   zero-knowledge theorems speak of Rmix (Bgv.v): lists of ciphertexts, a
   permutation as a list, and a list of re-randomisers.

   Theorem witness_iff_Rmix. The two say the same thing. Read row i of the
   tables as the re-randomiser

       ws_i = (wr i, we1 i, we2 i),   wr i = [W1(pt y ++ pt i)]_{y < N},

   and read sg as the index table of a permutation. Then

       is_witness  <->  exists sigma, Rmix cin cout sigma ws
                                      /\ forall j < tau, sg (pt j) = nF (sigma j).

   So what the extractor of Theorem 5.2 outputs is a witness of the
   relation for which completeness and zero knowledge are proven. *)

From Stdlib Require Import Utf8 List Lia Bool setoid_ring.Field Permutation PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots.
From Crypto Require Import Counting LogDer Mle Negacyclic Bgv CubeIndex MixMultiset MixSummands MixIdentities MixSoundA MixBridge MixSound.
Import ListNotations.

Section MixRelation.

  Context
    {F : Type} {zero one : F} {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hf : @field F (@eq F) zero one opp add sub mul inv div}.

  Local Notation nF := (@nF F zero one add).
  Local Notation cube := (@cube F zero one).
  Local Notation pt := (@pt F zero one).
  Local Notation ctx := (@ctx F).
  Local Notation tern := (@tern F zero one opp).
  Local Notation ternary := (@ternary F zero one opp).

  Variables (a b : list F) (pp : F).
  Variables n1 ell : nat.
  Local Notation N := (2 ^ n1)%nat.
  Local Notation tau := (2 ^ ell)%nat.
  Local Notation m := (n1 + ell)%nat.

  Variables cin cout : nat -> ctx.
  Variables W1 W2 W3 sg : list F -> F.

  Local Notation wr := (@wr F zero one n1 ell W1).
  Local Notation we1 := (@we1 F zero one n1 ell W2).
  Local Notation we2 := (@we2 F zero one n1 ell W3).

  (* the statement and the tables, as lists *)
  Definition cinL : list ctx := map cin (seq 0 tau).
  Definition coutL : list ctx := map cout (seq 0 tau).
  Definition wsL : list (@rand F) := map (fun i => (wr i, we1 i, we2 i)) (seq 0 tau).

  Lemma nth_map_seq0 : forall {A : Type} (f : nat -> A) (n i : nat) (d : A), (i < n)%nat ->
    nth i (map f (seq 0 n)) d = f i.
  Proof.
    intros A f n i d hi.
    rewrite (nth_indep _ d (f 0%nat)) by (rewrite length_map, length_seq; exact hi).
    rewrite (map_nth f (seq 0 n) 0%nat i), seq_nth by exact hi. reflexivity.
  Qed.

  (* every point of the cube is pt l i for an index i *)
  Lemma cube_pt : forall l bq, In bq (cube l) -> exists i, (i < 2 ^ l)%nat /\ bq = pt l i.
  Proof.
    intros l bq h.
    apply (Permutation_in bq (Permutation_sym (@pt_perm F zero one add mul sub div opp inv Hf l))) in h.
    apply in_map_iff in h. destruct h as (i & e & hi). apply in_seq in hi.
    exists i. split; [lia | symmetry; exact e].
  Qed.

  Lemma cube_app : forall k l x y, In x (cube k) -> In y (cube l) -> In (x ++ y) (cube (k + l)).
  Proof.
    intros k l x y hx hy. unfold Mle.cube in *.
    apply all_lists_In in hx. apply all_lists_In in hy. apply all_lists_In.
    destruct hx as [lx fx]. destruct hy as [ly fy]. split.
    + rewrite length_app. lia.
    + apply Forall_app. split; assumption.
  Qed.

  Lemma cube_split : forall bq, In bq (cube m) ->
    exists y i, (y < N)%nat /\ (i < tau)%nat /\ bq = pt n1 y ++ pt ell i.
  Proof.
    intros bq h. unfold Mle.cube in h. apply all_lists_In in h. destruct h as [hl hF].
    rewrite <-(firstn_skipn n1 bq) in hF. apply Forall_app in hF. destruct hF as [f1 f2].
    assert (h1 : In (firstn n1 bq) (cube n1)).
    { unfold Mle.cube. apply all_lists_In. split; [rewrite length_firstn; lia | exact f1]. }
    assert (h2 : In (skipn n1 bq) (cube ell)).
    { unfold Mle.cube. apply all_lists_In. split; [rewrite length_skipn; lia | exact f2]. }
    destruct (cube_pt n1 _ h1) as (y & hy & ey). destruct (cube_pt ell _ h2) as (i & hi & ei).
    exists y, i. split; [exact hy |]. split; [exact hi |].
    rewrite <-ey, <-ei. symmetry. apply firstn_skipn.
  Qed.

  Lemma perm_lt : forall (sigma : list nat) j, Permutation sigma (seq 0 tau) -> (j < tau)%nat ->
    (nth j sigma 0 < tau)%nat.
  Proof.
    intros sigma j hp hj.
    assert (hl : length sigma = tau) by (rewrite (Permutation_length hp), length_seq; reflexivity).
    assert (hin : In (nth j sigma 0%nat) sigma) by (apply nth_In; lia).
    apply (Permutation_in _ hp) in hin. apply in_seq in hin. lia.
  Qed.

  Theorem witness_iff_Rmix :
    @is_witness F zero one add mul opp a b pp n1 ell cin cout W1 W2 W3 sg
    <-> exists sigma : list nat,
          @Rmix F zero one add mul opp a b pp N tau cinL coutL sigma wsL
          /\ forall j, (j < tau)%nat -> sg (pt ell j) = nF (nth j sigma 0%nat).
  Proof.
    unfold MixSound.is_witness, MixMultiset.is_shuffle, Bgv.Rmix. split.
    + intros [(sigma & hp & hs) ht]. exists sigma. split.
      - split; [unfold cinL; rewrite length_map, length_seq; reflexivity |].
        split; [unfold coutL; rewrite length_map, length_seq; reflexivity |].
        split; [unfold wsL; rewrite length_map, length_seq; reflexivity |].
        split; [exact hp |]. split.
        * intros r e1 e2 hin. unfold wsL in hin. apply in_map_iff in hin. destruct hin as (i & e & hi).
          injection e as <- <- <-. unfold MixBridge.wr, MixBridge.we1, MixBridge.we2.
          rewrite !length_map, !length_seq. repeat split; try reflexivity;
            unfold Bgv.ternary; apply Forall_forall; intros x hx; apply in_map_iff in hx;
            destruct hx as (y & <- & _);
            apply (ht (pt n1 y ++ pt ell i)); apply cube_app; apply pt_cube.
        * intros j hj. pose proof (perm_lt sigma j hp hj) as hlt.
          unfold coutL, cinL, wsL. rewrite !nth_map_seq0 by assumption.
          exact (proj1 (hs j hj)).
      - intros j hj. exact (proj2 (hs j hj)).
    + intros (sigma & (_ & _ & _ & hp & ht & hc) & hsg). split.
      - exists sigma. split; [exact hp |]. intros j hj. pose proof (perm_lt sigma j hp hj) as hlt.
        specialize (hc j hj). unfold coutL, cinL, wsL in hc. rewrite !nth_map_seq0 in hc by assumption.
        split; [exact hc | exact (hsg j hj)].
      - intros bq hb. destruct (cube_split bq hb) as (y & i & hy & hi & ->).
        assert (hin : In (wr i, we1 i, we2 i) wsL).
        { unfold wsL. apply (in_map (fun i => (wr i, we1 i, we2 i))). apply in_seq. lia. }
        destruct (ht _ _ _ hin) as (_ & _ & _ & t1 & t2 & t3).
        unfold Bgv.ternary in t1, t2, t3. rewrite Forall_forall in t1, t2, t3.
        assert (hyin : In y (seq 0 N)) by (apply in_seq; lia).
        repeat split.
        * apply t1. unfold MixBridge.wr. exact (in_map (fun y => W1 (pt n1 y ++ pt ell i)) _ _ hyin).
        * apply t2. unfold MixBridge.we1. exact (in_map (fun y => W2 (pt n1 y ++ pt ell i)) _ _ hyin).
        * apply t3. unfold MixBridge.we2. exact (in_map (fun y => W3 (pt n1 y ++ pt ell i)) _ _ hyin).
  Qed.

End MixRelation.
