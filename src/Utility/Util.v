From Stdlib Require Import 
  Vector Fin Bool Utf8
  Psatz BinIntDef Arith.

Import VectorNotations EqNotations. 

Notation "'existsT' x .. y , p" :=
  (sigT (fun x => .. (sigT (fun y => p)) ..))
    (at level 200, x binder, right associativity,
     format "'[' 'existsT' '/ ' x .. y , '/ ' p ']'") : type_scope.

Section Vect.

  Context 
    {R : Type}
    {Hdec : forall x y : R, {x = y} + {x <> y}}.

  Lemma vector_inv_S : 
      forall {n : nat} (v : Vector.t R (S n)), 
      existsT h t, v = h :: t.
  Proof.
    intros n v.
    refine 
      (match v as v' in Vector.t _ n' return
        (match n' return Vector.t R n' -> Type  
        with 
        | 0 => fun _ => IDProp
        | S n'' => fun (ea : Vector.t R (S n'')) => 
            existsT (h : R) (t : Vector.t R n''), ea = h :: t 
        end v')
      with
      | cons _ h _ t => existT _ h (existT _ t eq_refl)
      end).
  Defined.

  Definition zip_with {P T U : Type} : 
    forall {n : nat}, (P -> T -> U) ->  
    Vector.t P n -> Vector.t T n -> Vector.t U n.
  Proof.
    refine(
      fix zip_with n f u {struct u} :=
      match u as u' in Vector.t _ n'  
        return
          forall (pf : n' = n), 
            u = eq_rect n' _ u' n pf -> 
            Vector.t T n' -> Vector.t U n'  
      with 
      | nil _ => 
          fun pf H v => @nil _ 
      | cons _ hu m tu => 
          fun pf H v => 
          match v as v' in Vector.t _ (S m')
            return 
              forall (pf : m' = m),
                v = eq_rect m' (fun w => Vector.t T (S w)) v' m pf ->
                Vector.t U (S m') 
          with 
          | nil _ => idProp
          | cons _ hv n tv => 
              fun pfv Hv => 
                cons _ 
                  (f hu hv) _ 
                  _ 
          end eq_refl eq_refl 
      end eq_refl eq_refl
    ).
    subst.
    exact (zip_with _ f tu tv).
  Defined.
  
 
  Definition take : forall (n : nat) {m : nat}, 
    Vector.t R (n + m) -> Vector.t R n.
  Proof.
    refine(
      fix Fn n {struct n} :=
      match n with 
      | 0 => fun _ _ => []
      | S n' => fun _ v => _
      end).
    cbn in v.
    destruct (vector_inv_S v) as (vh & vtl & _).
    exact (vh :: Fn _ _ vtl).
  Defined.

  
End Vect. 

From Stdlib Require Import List.

Section TransProofs. 

    (* begin proofs for computations *)
    Lemma add_0_r : forall (n : nat), (n + 0 = n)%nat.
    Proof.
      induction n as [|n ihn].
      - reflexivity.
      - simpl. rewrite ihn. reflexivity.
    Defined.

    (* Second helper lemma: right successor *)
    Lemma add_succ_r : forall (n m : nat), (n + S m = S (n + m))%nat.
    Proof.
      induction n as [|n ihn].
      - intro m. reflexivity.
      - intro m. simpl. 
        rewrite ihn. 
        reflexivity.
    Defined.

    (* Main theorem using the helper lemmas *)
    Theorem add_comm : forall (n m : nat), (n + m = m + n)%nat.
    Proof.
      induction n as [|n ihn].
      - intro m. simpl. rewrite add_0_r. reflexivity.
      - intro m. simpl. rewrite ihn. rewrite add_succ_r. reflexivity.
    Defined.

    Theorem add_assoc : ∀ (n m o : nat), 
      (n + m + o = n + (m + o))%nat.
    Proof.
      induction n as [|n ihn].
      - (* Case n = 0 *)
        simpl.
        reflexivity.
      - (* Case n = S n' *)
        simpl; intros *.
        rewrite ihn.
        reflexivity.
    Defined.

    (* Helper lemma 1: Right zero property *)
    Lemma mul_0_r : ∀ (n : nat), (n * 0 = 0)%nat.
    Proof.
      induction n as [|n ihn].
      - reflexivity.
      - simpl. rewrite ihn. 
        reflexivity.
    Defined.

    (* Helper lemma 2: Right successor property *)
    Lemma mul_succ_r : ∀ (n m : nat), 
      (n * (S m) = n * m + n)%nat.
    Proof.
      induction n as [|n ihn]; intro m.
      - reflexivity.
      - simpl. rewrite ihn.
        assert(ha : (m + n * m + S n = S n + (m + n * m))%nat).
        eapply add_comm.
        rewrite ha; clear ha; 
        cbn. f_equal.
        rewrite add_comm.
        assert (ha : (n * m + n = n + n * m)%nat) 
        by (eapply add_comm).
        rewrite ha; clear ha.
        rewrite add_assoc.
        assert(ha : (n * m + m = m + n * m)%nat) 
        by (eapply add_comm).
        rewrite ha; clear ha.
        reflexivity.
    Defined.

    (* Main theorem *)
    Theorem mul_comm : forall (n m : nat), (n * m = m * n)%nat.
    Proof.
      induction n as [|n ihn]; 
      intro m.
      - (* Base case: a = 0 *)
        simpl. rewrite mul_0_r. 
        reflexivity.
      - (* Inductive case: a = S a' *)
        simpl.
        rewrite ihn, mul_succ_r,
        add_comm;
        reflexivity.
    Defined.

    Theorem add_mul_dist : forall (n m o : nat), 
      (n * (m + o) = n * m + n * o)%nat.
    Proof.
      induction n as [|n ihn].
      - (* Base case: a = 0 *)
        intros *.
        reflexivity.
      - (* Inductive case: a = S a' *)
        intros *. cbn.
        rewrite ihn.
        rewrite <- add_assoc.
        rewrite <-add_assoc.
        f_equal.
        rewrite add_assoc.
        rewrite add_assoc.
        f_equal.
        eapply add_comm.
    Defined.

  
    
    Lemma divmod_simplification : 
      forall (x y q u : nat),
      fst (Nat.divmod x y q u) = (q + fst (Nat.divmod x y 0 u))%nat.
    Proof.
      induction x;
      intros *; simpl;
      [ | destruct u; rewrite IHx;
      [erewrite IHx with (q := 1%nat) | erewrite IHx]].
      rewrite add_comm. reflexivity.
      cbn.
      assert (ha : (q + S (fst (Nat.divmod x y 0 y)) = 
        S (fst (Nat.divmod x y 0 y)) + q)%nat).
      rewrite add_comm; reflexivity.
      rewrite ha; cbn. f_equal.
      eapply add_comm.
      reflexivity.
    Defined.

    Theorem div_add_ind : ∀ (n m : nat),
      (fst (Nat.divmod (2 * n + m) 1 0 1) =  
      n + fst (Nat.divmod m 1 0 1))%nat.
    Proof.
      induction n as [|n ihn].
      +
        cbn; intro m; 
        reflexivity.
      +
        intros *.
        replace (2 * S n)%nat with 
        (2 + 2 * n)%nat.
        cbn.
        rewrite divmod_simplification.
        replace (n + (n + 0))%nat with 
        (2 * n)%nat. 
        rewrite ihn. 
        reflexivity.
        reflexivity.
        cbn. 
        f_equal.
        assert (ha : (n + S (n + 0) = S (n + 0) + n)%nat).
        now rewrite add_comm.
        rewrite ha. cbn. f_equal.
        rewrite add_comm.
        reflexivity.
    Defined.

    Theorem div_add : ∀ (n m : nat),
      (m + (m * n) / 2 = (m * (2 + n)) / 2)%nat.
    Proof.
      destruct m as [|m]; cbn.
      +
        reflexivity.
      +
        change (S (S n)) with (2 + n)%nat.
        assert (ha : (fst (Nat.divmod (n + m * (2 + n)) 1 1 1) = 
          S (fst (Nat.divmod (n + m * (2 + n)) 1 0 1)))%nat).
        rewrite divmod_simplification.
        reflexivity. rewrite ha; clear ha.
        f_equal. 
        replace (n + m * (2 + n))%nat with 
        (2 * m + n + m * n)%nat.
        rewrite add_assoc.
        remember (n + m * n)%nat as a.
        rewrite div_add_ind.
        reflexivity.
        rewrite add_mul_dist, <-add_assoc.
        assert (ha : (n + m * 2 = m * 2 + n)%nat) 
        by (now eapply add_comm).
        rewrite ha; clear ha.
        assert (ha : (2 * m = m * 2)%nat) by 
        (eapply mul_comm).
        rewrite ha. reflexivity.
    Defined.

End TransProofs.

From Stdlib Require Import Vector Fin.
Import VectorNotations EqNotations.

From Stdlib Require Import PArith.PArith 
  ZArith.ZArith Lia
  ZArith.Znumtheory
  Zpow_facts.

Section Modutil.

  Context 
      {p : Z}
      {Hp : prime p}.

  
  Fact Hp_2_p : 2 <= p.
  Proof.
    pose proof (prime_ge_2 p Hp) as Ht.
    nia.
  Qed.

  Fact H_0_p : 0 < p.
  Proof.
    pose proof (prime_ge_2 p Hp).
    nia.
  Qed.
  
  Lemma mod_eq_custom : 
    forall (a b : Z), 
    (0 < b)%Z -> 
    Z.modulo a b = (a - b * (a / b))%Z.
  Proof.
    intros a b Hb.
    rewrite Zmod_eq; nia.
  Qed. 

  Lemma mod_not_zero_one : 
    forall w,
    (0 < w < p)%Z -> Z.modulo w p = w.
  Proof.
    intros ? Hw.
    rewrite mod_eq_custom.
    assert (Hwp: (w/p = 0)%Z).
    apply Zdiv_small; nia.
    rewrite Hwp. nia. nia.
  Qed.

  Lemma mod_more_gen_bound : 
    forall w,
    (0 <= w < p)%Z <-> Z.modulo w p = w.
  Proof.
    intros ?. split; intro Hw.
    +
    rewrite mod_eq_custom.
    assert (Hwp: (w/p = 0)%Z).
    apply Zdiv_small; nia.
    rewrite Hwp. nia. nia.
    + rewrite <-Hw.
      apply Z_mod_lt.
      pose proof (Hp_2_p).
      nia. 
  Qed.

  Lemma mod_not_eq_zero : 
    forall m, 
    m mod p <> 0 <-> 
    exists k w, m = k * p + w /\ 1 <= w < p.
  Proof.
    intros ?; split; intros Hm.
    exists (Z.div m p), (Z.modulo m p). 
    split.
    rewrite mod_eq_custom. nia.
    apply H_0_p. 
    remember (m mod p) as mp.
    assert (Hpt : 0 <= mp < p)
      by (rewrite Heqmp; 
      apply Z.mod_pos_bound; apply H_0_p). 
    nia.
    destruct Hm as [k [w [Hk Hw]]].
    rewrite Hk, Z.add_comm, Z.mod_add.
    rewrite mod_eq_custom.
    assert (Hwp: w / p = 0). 
    apply Zdiv_small; nia.
    intro. rewrite Hwp in H. nia.
    apply H_0_p. pose Hp_2_p. nia.
  Qed.

  Lemma mod_exists_pos : 
    forall m,
    0 <= m -> 
    exists k w, m = k * p + w /\ 0 <= w < p 
    /\ 0 <= k.
  Proof.
    intros ? Hm.
    exists (Z.div m p), (Z.modulo m p). 
    split.
    rewrite mod_eq_custom. nia.
    apply H_0_p.
    split.
    apply Z.mod_pos_bound.
    apply H_0_p.
    pose proof Hp_2_p as Hw.
    apply Z.div_pos;
    try nia.
  Qed.
 
  
  Lemma mod_not_zero : 
    forall w₁ w₂,  
    1 <= w₁ < p ->  
    1 <= w₂ < p -> 
    (w₁ * w₂) mod p <> 0.
  Proof.
    intros ? ? Hw₁ Hw₂.
    assert (Hwm: 1 <= w₁ * w₂ < p * p) by nia.
    pose proof Hp_2_p.
    pose proof (rel_prime_le_prime w₁ p Hp Hw₁) as Hwp1.
    pose proof (rel_prime_le_prime w₂ p Hp Hw₂) as Hwp2.
    apply rel_prime_sym in Hwp1; 
    apply rel_prime_sym in Hwp2.
    pose proof (rel_prime_mult _ _ _ Hwp1 Hwp2) as Hwpp.
    apply rel_prime_sym in Hwpp.
    apply Zrel_prime_neq_mod_0. 
    nia. exact Hwpp.
  Qed. 

  Lemma mod_single_not_zero : 
    forall w : Z,
    1 <= w < p ->
    w mod p <> 0.
  Proof.
    intros ? Hw.
    pose proof (rel_prime_le_prime w p Hp Hw) as Hwp.
    apply Zrel_prime_neq_mod_0.
    nia.
    exact Hwp.
  Qed.
      

  Lemma znot_zero_mul_proof: 
    forall vx vy, 
    1 <= vx < p -> 
    1 <= vy < p -> 
    1 <= (vx * vy) mod p < p.
  Proof.
    intros ? ? Hvx Hvy.
    assert (Hwt: 0 <= (vx * vy) mod p < p) by 
    apply (Z.mod_pos_bound (vx * vy) p H_0_p).
    assert ((vx * vy) mod p <> 0).
    pose proof (@mod_not_zero vx vy Hvx Hvy).
    exact H.
    nia.
  Qed.

  Lemma multiplication_bound : 
    forall vx vy, 
    0 < vx < p -> 
    0 < vy < p -> 
    0 < (vx * vy) mod p < p.
  Proof.
    intros ? ? Ha Hb.
    assert (Hc : 1 <= vx < p) by
    nia.
    assert (Hd : 1 <= vy < p) by 
    nia.
    pose proof (znot_zero_mul_proof _ _ Hc Hd) as He.
    nia. 
  Qed.

End Modutil. 
