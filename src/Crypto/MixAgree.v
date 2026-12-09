(* MixAgree.v

   The acceptance events of the soundness theorems (PreAcc, vals9, AccO)
   are stated for a prover given as functions of the challenges and for
   committed words given as functions of the column index. At one
   challenge tuple they read only finitely many values of these functions:

     - the sumcheck replay sc_run reads the strategy on the prefixes of
       the challenge vector (sc_run_ext);
     - PreAcc and vals9 read the messages at the tuple (PreAcc_agree,
       vals9_agree);
     - AccO reads the committed words on the queried columns, and only
       the rows that the proximity test and the slots refer to (macc_ext,
       AccO_agree).

   So two provers that send the same messages at a tuple and whose
   committed words agree on the opened entries are accepted or rejected
   together at that tuple. ExecCompose.v uses this to pass from the record
   checked by the extracted verifier to the events of Theorem 5.2. *)

From Stdlib Require Import Utf8 List Lia Bool setoid_ring.Field Permutation PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots.
From Crypto Require Import Counting Card LogDer Mle Negacyclic Bgv Proximity ReedSolomon Opening MatQueries OpenSound Sumcheck SumcheckSound CubeIndex MixMultiset MixSound.
Import ListNotations.

Section Agree.

  Context
    {F : Type} {zero one : F} {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  Local Abbreviation sc_run := (@sc_run F zero one add mul Fdec).

  Lemma sc_run_ext : forall (strat strat' : list F -> list F) chals pre claim,
    (forall k, (k < length chals)%nat -> strat (pre ++ firstn k chals) = strat' (pre ++ firstn k chals)) ->
    sc_run strat pre chals claim = sc_run strat' pre chals claim.
  Proof.
    intros strat strat'. induction chals as [| r cs ih]; intros pre claim h; [reflexivity |].
    cbn [SumcheckSound.sc_run].
    pose proof (h 0%nat ltac:(cbn; lia)) as h0. cbn [firstn] in h0. rewrite app_nil_r in h0.
    rewrite <-h0. rewrite (ih (pre ++ [r])); [reflexivity |].
    intros k hk. specialize (h (S k) ltac:(cbn; lia)). cbn [firstn] in h.
    rewrite <-app_assoc. exact h.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* the sumcheck layer *)

  Section Layer.

    Variable ell : nat.
    Variables zpT zhT : list F -> list F -> F.
    Variables alT beT : list F -> F.
    Variables GA GB GC GA' GB' GC' : list F -> F.
    Variables stratA stratA' : list F -> list F * list F -> list F -> list F.
    Variables eU eUh eS eH eU' eUh' eS' eH' : list F -> list F * list F -> list F -> F.
    Variables stratB stratB' : @P3 F -> F -> list F -> list F.
    Variables stratC stratC' : @P5 F -> list F * list F -> list F -> list F.
    Variables wz1 wz2 wz3 wz1' wz2' wz3' : @P5 F -> list F * list F -> list F -> F.

    Variable w : @Wm F.
    Local Abbreviation w1 := (@w1 F w).
    Local Abbreviation w2 := (@w2 F w).
    Local Abbreviation wA := (@wA F w).
    Local Abbreviation wB := (@wB F w).
    Local Abbreviation wY := (@wY F w).
    Local Abbreviation w4 := (@w4 F w).
    Local Abbreviation wZ := (@wZ F w).

    Hypothesis HGA : GA w1 = GA' w1.
    Hypothesis HGB : GB w1 = GB' w1.
    Hypothesis HGC : GC w1 = GC' w1.
    Hypothesis HsA : forall k, (k < length wA)%nat -> stratA w1 w2 (firstn k wA) = stratA' w1 w2 (firstn k wA).
    Hypothesis HsB : forall k, (k < length wY)%nat ->
      stratB (fst (fst w)) wB (firstn k wY) = stratB' (fst (fst w)) wB (firstn k wY).
    Hypothesis HsC : forall k, (k < length wZ)%nat -> stratC (fst w) w4 (firstn k wZ) = stratC' (fst w) w4 (firstn k wZ).
    Hypothesis HeU : eU w1 w2 wA = eU' w1 w2 wA.
    Hypothesis HeUh : eUh w1 w2 wA = eUh' w1 w2 wA.
    Hypothesis HeS : eS w1 w2 wA = eS' w1 w2 wA.
    Hypothesis HeH : eH w1 w2 wA = eH' w1 w2 wA.
    Hypothesis Hz1 : wz1 (fst w) w4 wZ = wz1' (fst w) w4 wZ.
    Hypothesis Hz2 : wz2 (fst w) w4 wZ = wz2' (fst w) w4 wZ.
    Hypothesis Hz3 : wz3 (fst w) w4 wZ = wz3' (fst w) w4 wZ.

    Lemma runA_agree :
      @runA F zero one add mul Fdec GA stratA w = @runA F zero one add mul Fdec GA' stratA' w.
    Proof.
      unfold MixSound.runA. rewrite HGA. apply sc_run_ext. intros k hk. cbn [app]. exact (HsA k hk).
    Qed.

    Lemma runB_agree :
      @runB F zero one add mul sub Fdec ell zpT alT beT GB eH stratB w
      = @runB F zero one add mul sub Fdec ell zpT alT beT GB' eH' stratB' w.
    Proof.
      unfold MixSound.runB. rewrite HGB, HeH. apply sc_run_ext. intros k hk. cbn [app]. exact (HsB k hk).
    Qed.

    Lemma runC_agree :
      @runC F zero one add mul Fdec GC stratC w = @runC F zero one add mul Fdec GC' stratC' w.
    Proof.
      unfold MixSound.runC. rewrite HGC. apply sc_run_ext. intros k hk. cbn [app]. exact (HsC k hk).
    Qed.

    Theorem PreAcc_agree :
      @PreAcc F zero one add mul sub Fdec ell zpT alT beT GA GB GC stratA eH stratB stratC w
      <-> @PreAcc F zero one add mul sub Fdec ell zpT alT beT GA' GB' GC' stratA' eH' stratB' stratC' w.
    Proof. unfold MixSound.PreAcc. rewrite runA_agree, runB_agree, runC_agree. tauto. Qed.

    Theorem vals9_agree :
      @vals9 F zero one add mul sub inv Fdec ell zpT zhT alT beT GA GB GC stratA eU eUh eS eH stratB stratC wz1 wz2 wz3 w
      = @vals9 F zero one add mul sub inv Fdec ell zpT zhT alT beT GA' GB' GC' stratA' eU' eUh' eS' eH' stratB' stratC'
               wz1' wz2' wz3' w.
    Proof.
      unfold MixSound.vals9, MixSound.fAv, MixSound.fCv.
      rewrite runA_agree, runB_agree, runC_agree, HeU, HeUh, HeS, HeH, Hz1, Hz2, Hz3. reflexivity.
    Qed.

  End Layer.

  (* ------------------------------------------------------------------ *)
  (* the opening *)

  Local Abbreviation wsum := (@wsum F zero add mul).
  Local Abbreviation macc := (@macc F zero one add mul).

  Lemma wsum_ext : forall (X X' : nat -> nat -> F) cb j,
    (forall i, In i (map fst cb) -> X i j = X' i j) -> wsum X cb j = wsum X' cb j.
  Proof.
    intros X X' cb j. induction cb as [| iw cb ih]; intro h; [reflexivity |].
    cbn [Opening.wsum]. rewrite (h (fst iw)) by (left; reflexivity).
    rewrite ih; [reflexivity |]. intros i hi. apply h. right. exact hi.
  Qed.

  Lemma macc_ext : forall omega k (X X' : nat -> nat -> F) (xmp xmp' : nat -> F) rws gam pv svM
                          (ubv ubv' : nat -> list F) (mcbv mcbv' cbv cbv' : nat -> list (nat * F)) c J,
    (forall j, In j J -> xmp j = xmp' j) ->
    (forall i j, In i rws -> In j J -> X i j = X' i j) ->
    (forall v, In v svM -> ubv v = ubv' v /\ mcbv v = mcbv' v /\ cbv v = cbv' v) ->
    (forall v i j, In v svM -> In i (map fst (mcbv v) ++ map fst (cbv v)) -> In j J -> X i j = X' i j) ->
    macc omega k X' xmp' rws gam pv svM ubv' mcbv' cbv' c J ->
    macc omega k X xmp rws gam pv svM ubv mcbv cbv c J.
  Proof.
    intros omega k X X' xmp xmp' rws gam pv svM ubv ubv' mcbv mcbv' cbv cbv' c J hm hr hu hs.
    unfold MatQueries.macc. intros (h1 & h2 & h3). split; [exact h1 |]. split.
    + intros j hj. rewrite (h2 j hj). unfold Proximity.pi, Proximity.lin.
      rewrite (hm j hj), !map_map. f_equal. f_equal. apply map_ext_in. intros i hi. symmetry. exact (hr i j hi hj).
    + intros v hv. destruct (hu v hv) as (eu & em & ec). destruct (h3 v hv) as [hl he]. rewrite eu. split; [exact hl |].
      intros j hj. rewrite (he j hj). unfold Opening.xw. rewrite <-ec, <-em.
      rewrite (wsum_ext X X' (mcbv v) j), (wsum_ext X X' (cbv v) j); [reflexivity | |];
        intros i hi; apply (hs v i j hv); try exact hj; apply in_or_app; [right | left]; exact hi.
  Qed.

  Theorem AccO_agree : forall omB omS kb ks (X X' : nat -> nat -> F) rwsB rwsS (xmpB xmpS xmpB' xmpS' : nat -> F)
      vals (Lk Lk' : list F -> nat -> list F) (cbk cbk' : list F -> nat -> list (nat * F))
      (mcb mcb' : nat -> list (nat * F)) svB svS
      (mu mu' : list F -> F) (ub ub' : list F -> @cgT F -> nat -> list F)
      (pvB pvS pvB' pvS' : list F -> @cgT F -> list F) kp cg (J : jT),
    mu kp = mu' kp -> pvB kp cg = pvB' kp cg -> pvS kp cg = pvS' kp cg ->
    (forall v, In v (svB ++ svS) ->
       ub kp cg v = ub' kp cg v /\ Lk kp v = Lk' kp v /\ cbk kp v = cbk' kp v /\ mcb v = mcb' v) ->
    (forall j, In j (fst J) -> xmpB j = xmpB' j) ->
    (forall j, In j (snd J) -> xmpS j = xmpS' j) ->
    (forall i j, In j (fst J) ->
       In i rwsB \/ (exists v, In v svB /\ In i (map fst (mcb v) ++ map fst (cbk kp v))) -> X i j = X' i j) ->
    (forall i j, In j (snd J) ->
       In i rwsS \/ (exists v, In v svS /\ In i (map fst (mcb v) ++ map fst (cbk kp v))) -> X i j = X' i j) ->
    @AccO F zero one add mul omB omS kb ks X' rwsB rwsS xmpB' xmpS' vals Lk' cbk' mcb' svB svS mu' ub' pvB' pvS' kp cg J ->
    @AccO F zero one add mul omB omS kb ks X rwsB rwsS xmpB xmpS vals Lk cbk mcb svB svS mu ub pvB pvS kp cg J.
  Proof.
    intros omB omS kb ks X X' rwsB rwsS xmpB xmpS xmpB' xmpS' vals Lk Lk' cbk cbk' mcb mcb' svB svS mu mu' ub ub'
           pvB pvS pvB' pvS' kp cg J hmu hpB hpS hv hmB hmS hXB hXS.
    unfold OpenSound.AccO, OpenSound.maccB, OpenSound.maccS. intros (h1 & h2 & h3). split; [| split].
    + rewrite hmu, <-h1. f_equal. apply map_ext_in. intros v hin. destruct (hv v hin) as (e1 & e2 & _).
      rewrite e1, e2. reflexivity.
    + rewrite hpB. apply (macc_ext omB kb X X' xmpB xmpB' rwsB _ _ svB _ (ub' kp cg) mcb mcb' _ (cbk' kp)); try exact h2.
      - exact hmB.
      - intros i j hi hj. apply (hXB i j hj). left. exact hi.
      - intros v hin. destruct (hv v (in_or_app _ _ _ (or_introl hin))) as (e1 & _ & e3 & e4). repeat split; assumption.
      - intros v i j hin hi hj. apply (hXB i j hj). right. exists v. split; assumption.
    + rewrite hpS. apply (macc_ext omS ks X X' xmpS xmpS' rwsS _ _ svS _ (ub' kp cg) mcb mcb' _ (cbk' kp)); try exact h3.
      - exact hmS.
      - intros i j hi hj. apply (hXS i j hj). left. exact hi.
      - intros v hin. destruct (hv v (in_or_app _ _ _ (or_intror hin))) as (e1 & _ & e3 & e4). repeat split; assumption.
      - intros v i j hin hi hj. apply (hXS i j hj). right. exists v. split; assumption.
  Qed.

End Agree.
