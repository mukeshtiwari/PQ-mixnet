(* ExecZkCompose.v -- zero knowledge of the extracted shuffle prover, as one theorem.

   The challenges are fixed: a table answers every challenge by name (gFt, gIt). Three
   results are joined:

     xmix_prove_refines (ExecZkMain.v)   a run's field elements are the model's honest
                                         transcript, at the run's challenges;
     run_chal                            every run with the table challenger has the
                                         table's challenges (Tc);
     mix_zk (ZkMixJoin.v)                over all model coins, the honest transcripts are a
                                         permutation of the simulated ones;
     coins_onto / coins_back             the prover's coin records and the model's coins
       (ExecZkCoins.v)                   correspond one to one, for fixed salts.

   xmix_zk_extracted. Over every list that enumerates the prover's coin records once each,
   the field elements of the proofs the extracted shuffle prover returns are a permutation
   of the simulated ones.

   Assumed: the statement is valid (valid, for the permutation sigma), the challenges are
   those the prover accepts (good_tab) and those the simulation needs (goodspecs,
   rhoB <> 0), the column indices are a possible output of get_I. Not modelled: hashes,
   salts, Merkle roots and paths, and the Fiat-Shamir challenger.

   The table challenger, gFt_shape / gIt_range and sc_loop_tab are reused by
   ExecZkDecCompose.v. *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith Permutation String.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots.
From Utility Require Import Zpstar.
From Crypto Require Import Counting LogDer Mle Negacyclic Bgv CubeIndex Sumcheck SumcheckMask MaskedExt PolyFun MixSummands Interp ZkBlocks ZkSumcheck ZkMix ZkTranscript ZkOpen ZkOpenTranscript ZkJoin LayoutLemmas RowLayout MixBridge Opening MixLayout OpenClaims.
From Examples Require Import ConcreteField ExecField ExecSumcheck ExecHash ExecClaims ExecOpen ExecPublic ExecDerive ExecVerify ExecProveBase ExecFold ExecDec ExecProve ExecRows ExecNtt ExecBack ExecBackD ExecBackO ZkLayer ZkOpenMix ExecFront ExecSerial ZkMixJoin ExecZkMain ExecZkCoins.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation F := Fq2.

(* two traces with the same challenges (they may differ in the prover's messages) *)
Definition chal_eq (T T' : ptrace) : Prop :=
  tru T = tru T' /\ trv T = trv T' /\ tab T = tab T' /\ ttc T = ttc T' /\ tkA T = tkA T'
  /\ trhoA T = trhoA T' /\ trA T = trA T' /\ trhoB T = trhoB T' /\ try T = try T'
  /\ ttz T = ttz T' /\ tkC T = tkC T' /\ trhoC T = trhoC T' /\ trz T = trz T'
  /\ tkp T = tkp T' /\ tcl T = tcl T' /\ tgB T = tgB T' /\ tgS T = tgS T' /\ tJB T = tJB T' /\ tJS T = tJS T'.

Lemma honMix_chal : forall n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 k T T' y,
  chal_eq T T' ->
  honMix n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 k T y
  = honMix n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 k T' y.
Proof.
  intros n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 k [] [] y h.
  unfold chal_eq in h. cbn in h.
  destruct h as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17 & e18 & e19).
  subst. reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* a challenger that answers every challenge from a fixed table, by name *)

Definition nx (x : xf) : xf := ((fst x mod Q)%Z, (snd x mod Q)%Z).
Definition fitF (n : nat) (v : list xf) : list xf := firstn n (map nx v ++ repeat xzero n).
Definition fitI (bd : Z) (v : list Z) : list Z := map (fun z => (z mod bd)%Z) v.

Lemma in_firstn' : forall {A : Type} n (l : list A) x, In x (firstn n l) -> In x l.
Proof. intros A n l x h. rewrite <-(firstn_skipn n l). apply in_or_app. left. exact h. Qed.

Lemma nx_red : forall x, reduced (nx x).
Proof. intros x. unfold nx, reduced. cbn [fst snd]. split; apply Z.mod_pos_bound; exact Q_pos. Qed.

Lemma nx_id : forall x, reduced x -> nx x = x.
Proof. intros [x1 x2] [h1 h2]. unfold nx. cbn [fst snd] in *. rewrite !Z.mod_small by lia. reflexivity. Qed.

Lemma fitF_shape : forall n v, List.length (fitF n v) = n /\ Forall reduced (fitF n v).
Proof.
  intros n v. unfold fitF. split.
  - rewrite length_firstn, length_app, repeat_length. lia.
  - apply Forall_forall. intros x hx. apply in_firstn' in hx. apply in_app_or in hx. destruct hx as [hx | hx].
    + apply in_map_iff in hx. destruct hx as (y & <- & _). apply nx_red.
    + apply repeat_spec in hx. subst x. unfold reduced, xzero. cbn. pose proof Q_pos. lia.
Qed.

Lemma fitF_id : forall n v, List.length v = n -> Forall reduced v -> fitF n v = v.
Proof.
  intros n v hl hr. unfold fitF. rewrite firstn_app, length_map, hl, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite firstn_all2 by (rewrite length_map; lia).
  rewrite <-(map_id v) at 2. apply map_ext_in. intros x hx. rewrite Forall_forall in hr. apply nx_id, hr, hx.
Qed.

Lemma fitI_id : forall bd v, Forall (fun z => 0 <= z < bd)%Z v -> fitI bd v = v.
Proof.
  intros bd v h. unfold fitI. rewrite <-(map_id v) at 2. apply map_ext_in. intros z hz.
  rewrite Forall_forall in h. apply Z.mod_small, h, hz.
Qed.

Section Table.

  Variable tF : bytes -> list xf.         (* the challenge vectors, by name *)
  Variable tI : bytes -> list Z.          (* the column indices, by name *)

  Definition gFt (c : chal) (nm : bytes) (n : nat) : option (list xf * chal) := Some (fitF n (tF nm), c).
  Definition gIt (c : chal) (nm : bytes) (nq : nat) (bd : Z) : option (list Z * chal) := Some (fitI bd (tI nm), c).

  Lemma gFt_shape : forall ch nm n r ch', gFt ch nm n = Some (r, ch') -> List.length r = n /\ Forall reduced r.
  Proof. intros ch nm n r ch' h. unfold gFt in h. injection h as <- _. apply fitF_shape. Qed.

  Lemma gIt_range : forall ch nm nq d r ch', gIt ch nm nq (Z.of_nat (2 ^ d)) = Some (r, ch') ->
    Forall (fun j => (j < 2 ^ d)%nat) (map Z.to_nat r).
  Proof.
    intros ch nm nq d r ch' h. unfold gIt in h. injection h as <- _. unfold fitI.
    apply Forall_map, Forall_map, Forall_forall. intros z _.
    assert (hp : (0 < Z.of_nat (2 ^ d))%Z) by (pose proof (Nat.pow_nonzero 2 d ltac:(lia)); lia).
    pose proof (Z.mod_pos_bound z _ hp). apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
  Qed.

  (* the challenge of round j of the sumcheck called name *)
  Definition rpt (name : string) (j : nat) : xf := nth 0 (fitF 1 (tF (sb name ++ sb ".r" ++ dec j))) xzero.

  Lemma sc_loop_tab : forall name tmask terms a0 cs rho ds j tables point ch,
    exists ms fin ch', sc_loop (fun c nm => gFt c nm 1) name tmask terms a0 cs rho ds j tables point ch
                       = Some (ms, point ++ map (rpt name) (seq j (List.length ds)), fin, ch').
  Proof.
    intros name tmask terms a0 cs rho ds. induction ds as [| d ds ih]; intros j tables point ch.
    - exists [], [], ch. cbn. rewrite app_nil_r. reflexivity.
    - cbn [sc_loop]. unfold gFt at 1. rewrite bindo_some. cbn [fst snd].
      destruct ds as [| d' ds'].
      + eexists _, _, _. cbn [List.length seq map]. reflexivity.
      + match goal with |- context [sc_loop _ _ _ _ _ _ _ _ (S j) ?tb ?pt ?c] =>
          destruct (ih (S j) tb pt c) as (ms & fin & ch' & e) end.
        rewrite e, bindo_some. eexists _, _, _. f_equal. f_equal. f_equal.
        rewrite <-app_assoc. reflexivity.
  Qed.

End Table.

Lemma gFt_eq : forall tF c nm n, gFt tF c nm n = Some (fitF n (tF nm), c).
Proof. reflexivity. Qed.
Lemma gIt_eq : forall tI c nm nq bd, gIt tI c nm nq bd = Some (fitI bd (tI nm), c).
Proof. reflexivity. Qed.

Section Run.

  Variables n1 ell lo1 lo2 : nat.
  Variables (nB nqB nS nqS : nat) (omB omS : Z).
  Variable tag : bytes.
  Variable pplain : Z.
  Variables (a b : list Z) (cin cout : list (list Z * list Z)).
  Variable sig : list Z.
  Variables wr we1 we2 : list (list Z).
  Variable tF : bytes -> list xf.
  Variable tI : bytes -> list Z.

  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation rw := (rwE n1 ell lo1).
  Local Abbreviation rs := (rsE ell lo2).
  Local Abbreviation ch := (fun nm n => fitF n (tF (sb nm))).

  (* the challenges of the table, as a trace (the prover's messages left empty) *)
  Definition Tc : ptrace :=
    mk_ptrace (ch "rho_u" N) (ch "rho_v" N) (ch "ab" 2%nat) (ch "tc" ell) (ch "kA" 3%nat) (ch "rhoA" 1%nat)
              [] (map (rpt tF "A") (seq 0 ell)) [] (ch "rhoB" 1%nat) [] (map (rpt tF "B") (seq 0 n1))
              (ch "tz" m) (ch "kC" 3%nat) (ch "rhoC" 1%nat) [] (map (rpt tF "C") (seq 0 m)) []
              (ch "pcs.kappa" 9%nat) (ch "pcs.c" 1%nat) (ch "pcs.gamma.big" (3 * rw + 6)%nat)
              (ch "pcs.gamma.small" (rs + 6 + (4 * rs + 1))%nat)
              (fitI (Z.of_nat nB) (tI (sb "pcs.J.big"))) (fitI (Z.of_nat nS) (tI (sb "pcs.J.small"))).

  (* the checks the prover makes on its challenges *)
  Definition good_tab : Prop :=
    existsb (fun x => negb (xnz x))
      (hP ell pplain a b cin wr we1 we2 (tru Tc) (trv Tc) (ExecProve.alT Tc) (ExecProve.beT Tc)
       ++ hhP cout sig (tru Tc) (trv Tc) (ExecProve.alT Tc) (ExecProve.beT Tc)) = false
    /\ xnz (nth 0 (trhoA Tc) xzero) = true /\ xnz (nth 0 (trhoC Tc) xzero) = true.

  Variable k : coins.

  Local Abbreviation proveT :=
    (xmix_prove_partsG n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 k (gFt tF) (gIt tI)).

  Ltac step := repeat (rewrite gFt_eq || rewrite gIt_eq || rewrite bindo_some; cbv beta zeta; cbn [fst snd]).

  Lemma prove_some : good_tab -> exists P, proveT = Some P.
  Proof.
    intros (hnz & hA & hC). unfold xmix_prove_partsG. step.
    match goal with |- context [if existsb ?f ?l then _ else _] =>
      assert (E : existsb f l = false) by exact hnz; rewrite E end.
    step.
    match goal with |- context [if negb (xnz ?x) then _ else _] =>
      assert (E1 : xnz x = true) by exact hA; rewrite E1 end.
    cbv beta iota. unfold xsc_proveG.
    match goal with |- context [sc_loop ?dr ?nm ?tm ?te ?a0 ?cs ?rho ?ds 0 ?tb [] ?c] =>
      destruct (sc_loop_tab tF nm tm te a0 cs rho ds 0 tb [] c) as (msA & finA & chA & eA) end.
    rewrite eA. step. cbv beta iota. step.
    match goal with |- context [sc_loop ?dr ?nm ?tm ?te ?a0 ?cs ?rho ?ds 0 ?tb [] ?c] =>
      destruct (sc_loop_tab tF nm tm te a0 cs rho ds 0 tb [] c) as (msB & finB & chB & eB) end.
    rewrite eB. step. cbv beta iota. step.
    match goal with |- context [if negb (xnz ?x) then _ else _] =>
      assert (E2 : xnz x = true) by exact hC; rewrite E2 end.
    cbv beta iota.
    match goal with |- context [sc_loop ?dr ?nm ?tm ?te ?a0 ?cs ?rho ?ds 0 ?tb [] ?c] =>
      destruct (sc_loop_tab tF nm tm te a0 cs rho ds 0 tb [] c) as (msC & finC & chC & eC) end.
    rewrite eC. step. cbv beta iota. step.
    eexists. reflexivity.
  Qed.

  Lemma dF_tab : forall nm n x, (exists c c', gFt tF c nm n = Some (x, c')) -> x = fitF n (tF nm).
  Proof. intros nm n x (c & c' & h). unfold gFt in h. injection h as <- _. reflexivity. Qed.
  Lemma dI_tab : forall nm nq bd x, (exists c c', gIt tI c nm nq bd = Some (x, c')) -> x = fitI bd (tI nm).
  Proof. intros nm nq bd x (c & c' & h). unfold gIt in h. injection h as <- _. reflexivity. Qed.

  Lemma sc_tab_pt : forall name tmask terms a0 cs rho ds tables c0 ms pt fin c1,
    sc_loop (fun c nm => gFt tF c nm 1) name tmask terms a0 cs rho ds 0 tables [] c0 = Some (ms, pt, fin, c1) ->
    pt = map (rpt tF name) (seq 0 (List.length ds)).
  Proof.
    intros name tmask terms a0 cs rho ds tables c0 ms pt fin c1 h.
    destruct (sc_loop_tab tF name tmask terms a0 cs rho ds 0 tables [] c0) as (ms' & fin' & c' & e).
    rewrite h in e. injection e as _ e _ _. exact e.
  Qed.

  Local Abbreviation ptransT := (ptrans n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 k (gFt tF) (gIt tI)).

  (* every run with the table challenger has the challenges of the table *)
  Lemma run_chal : forall P T, ptransT P T -> chal_eq T Tc.
  Proof.
    intros P T hT.
    destruct hT as (_ & hdr & _ & _ & _ & (c0A & c1A & eA) & (c0B & fB0 & c1B & eB) & (c0C & c1C & eC) & _).
    apply sc_tab_pt in eA, eB, eC.
    rewrite (ExecBackD.dA_len ell) in eA. rewrite (ExecBackD.dB_len n1) in eB. rewrite (ExecBackD.dC_len n1 ell) in eC.
    unfold drawn in hdr. cbv zeta in hdr.
    destruct hdr as (d1 & d2 & d3 & d4 & d5 & d6 & d7 & d8 & d9 & d10 & d11 & d12 & d13 & d14 & d15 & d16).
    apply dF_tab in d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14.
    apply dI_tab in d15, d16.
    unfold chal_eq.
    rewrite d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, eA, eB, eC.
    repeat split.
  Qed.

End Run.

Lemma fT_chal : forall n1 ell lo1 lo2 P T T', chal_eq T T' -> fT n1 ell lo1 lo2 P T = fT n1 ell lo1 lo2 P T'.
Proof.
  intros n1 ell lo1 lo2 P [] [] h. unfold chal_eq in h. cbn in h.
  destruct h as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17 & e18 & e19).
  subst. reflexivity.
Qed.

(* the six mask rows of a matrix in the opening transcript *)
Definition six (e : list (list F)) (eq : list F) : list (list F) :=
  [map ZkOpenMix.re (nth 0 e []); map ZkOpenMix.im (nth 0 e []); map ZkOpenMix.re (nth 1 e []);
   map ZkOpenMix.im (nth 1 e []); map ZkOpenMix.re eq; map ZkOpenMix.im eq].

Lemma Forall_firstn' : forall {A : Type} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros A P n l h. rewrite Forall_forall in *. intros x hx. apply h, (in_firstn' n), hx. Qed.
Lemma Forall_skipn' : forall {A : Type} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l h. rewrite Forall_forall in *. intros x hx. apply h.
  rewrite <-(firstn_skipn n l). apply in_or_app. right. exact hx.
Qed.
Lemma zred_Zof : forall x, zred (Zof x).
Proof. intro x. unfold zred, Zof. apply zq_bound. Qed.
Lemma red_mapZof : forall l, Forall zred (map Zof l).
Proof. intro l. apply Forall_map, Forall_forall. intros x _. apply zred_Zof. Qed.
Lemma red_reZ : forall m : list F, Forall zred (reZ m).
Proof. intro m. unfold reZ. apply Forall_map, Forall_forall. intros x _. apply zred_Zof. Qed.
Lemma red_imZ : forall m : list F, Forall zred (imZ m).
Proof. intro m. unfold imZ. apply Forall_map, Forall_forall. intros x _. apply zred_Zof. Qed.
Lemma red_of_F : forall l : list F, Forall reduced (map of_F l).
Proof.
  intro l. apply Forall_map, Forall_forall. intros y _. unfold of_F, reduced. cbn [fst snd].
  split; apply zred_Zof.
Qed.

Section Zk.

  Variables n1 ell lo1 lo2 : nat.
  Variables (kB nB nqB kS nS nqS : nat) (omB omS : Z).
  Variable tag : bytes.
  Variable pplain : Z.
  Variables (a b : list Z) (cin cout : list (list Z * list Z)).
  Variable sig : list Z.
  Variables wr we1 we2 : list (list Z).
  Variable sigma : list nat.
  Variable k0 : coins.                    (* only its salts are used *)
  Variable tF : bytes -> list xf.
  Variable tI : bytes -> list Z.

  Local Abbreviation N := (2 ^ n1)%nat.
  Local Abbreviation m := (n1 + ell)%nat.
  Local Abbreviation rw := (rwE n1 ell lo1).
  Local Abbreviation rs := (rsE ell lo2).
  Local Abbreviation SO := (SOE n1 ell lo1).
  Local Abbreviation T := (Tc n1 ell lo1 lo2 nB nS tF tI).
  Local Abbreviation JBn := (map Z.to_nat (tJB T)).
  Local Abbreviation JSn := (map Z.to_nat (tJS T)).
  Local Abbreviation dsA := (map (MixSummands.degA ell) (seq 0 ell)).
  Local Abbreviation dsC := (map (MixSummands.degC m) (seq 0 m)).
  Local Abbreviation specsJ := (specsL n1 ell pplain a b cin cout sig wr we1 we2 (tru T) (trv T) (ExecProve.alT T) (ExecProve.beT T) (trA T) (trz T)).
  Local Abbreviation RL1 := (ZkTranscript.RL lf2 specsJ dsA (map dgB (seq 0 n1)) dsC).
  Local Abbreviation coinsK := (coinsMix n1 ell lo1 lo2 kB kS pplain a b cin cout sig wr we1 we2 k0 T).
  Local Abbreviation honLJ := (honLx n1 ell pplain a b cin cout sig wr we1 we2 (tru T) (trv T) (ExecProve.alT T) (ExecProve.beT T)
                                 (ttc T) (tkA T) (nth 0 (trhoA T) xzero) (nth 0 (trhoB T) xzero) (nth 0 (trhoC T) xzero)
                                 (trA T) (try T) (ttz T) (tkC T) (trz T)).
  Local Abbreviation simLJ := (simLx cin (tru T) (trv T) (ExecProve.alT T) (ExecProve.beT T) (tkA T)
                                 (nth 0 (trhoA T) xzero) (nth 0 (trhoB T) xzero) (nth 0 (trhoC T) xzero) (trA T) (try T) (trz T)).
  Local Abbreviation hon2J := (hon2 n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 k0 T).
  Local Abbreviation sim2J := (sim2 n1 ell lo1 lo2 omB omS pplain a b cin cout sig k0 T).

  (* the extracted prover with the table challenger, on prover coins k *)
  Definition proveT (k : coins) : option mparts :=
    xmix_prove_partsG n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 k (gFt tF) (gIt tI).

  (* the prover coins of model coins: layer coins x (mask table) and opening coins y (pads, masks) *)
  Definition kcOf (x : @rand F) (y : @o3 Zq F) : coins :=
    kz ell lo1 lo2 (kOf k0 x) (fst (fst y)) (snd (fst y)) (fst (fst (snd y))) (snd (fst (snd y)))
       (fst (snd (snd y))) (snd (snd (snd y))).

  (* what the verifier sees of a proof, as field elements: the layer messages, and mu, the slot and
     proximity vectors and the opened column entries (as the verifier reads them, row by row) *)
  Definition XeP (P : mparts) (i j : nat) : F := to_F (fXe (fT n1 ell lo1 lo2 P T) i j).
  Definition viewP (P : mparts) :=
    ((map to_F (qevA P ++ qevC P), map to_F (qG P), map (map to_F) (qmA P), map (map to_F) (qmB P), map (map to_F) (qmC P)),
     (to_F (qmu P), [map to_F (qv1 P); map to_F (qv2 P)], [map to_F (qv3 P); map to_F (qv4 P)],
      map to_F (qpvB P), map to_F (qpvS P),
      map (fun i => map (XeP P i) JBn) (seq 0 SO),
      map (fun i => map (XeP P (SO + i)) JSn) (seq 0 (rs + 6 + (4 * rs + 1))))).

  (* the same values, from a transcript of the model (layer view, opening transcript) *)
  Definition EL (v : @view F) :=
    (fst v, [fst (fst (snd v)); fst (fst (snd (snd v))); fst (snd (snd (snd v)))],
     encM (ExecProve.dA ell) (snd (fst (snd v))), encM (ExecProve.dB n1) (snd (fst (snd (snd v)))),
     encM (ExecProve.dC n1 ell) (snd (snd (snd (snd v))))).
  Definition EO (o : @otr3 Zq F) :=
    let '(mu, ((vB, pvB0), (vS, pvS0)), (ysB, ysS), ((eB, eqB), (eS, eqS))) := o in
    (mu, vB, vS, pvB0, pvS0,
     map (fun i => if Nat.ltb i (3 * rw) then map emb (nth i ysB []) else nth (i - 3 * rw) (six eB eqB) []) (seq 0 SO),
     map (fun i => if Nat.ltb i rs then map emb (nth i ysS [])
                   else if Nat.ltb i (rs + 6) then nth (i - rs) (six eS eqS) [] else map emb (nth (i - 6) ysS []))
         (seq 0 (rs + 6 + (4 * rs + 1)))).

  Hypothesis Hval : valid n1 ell pplain a b cin cout sig wr we1 we2 sigma.
  Hypothesis Hw : witness_shape n1 ell cout sig wr we1 we2.
  Hypothesis Hs : stmt_ok n1 ell a b cin.
  Hypothesis Hp : params_ok n1 ell lo1 lo2 kB nB nqB kS nS nqS.
  Hypothesis Hk0 : coins_ok n1 ell lo1 lo2 nB nqB nS nqS k0.
  (* the challenges: those the prover accepts (good_tab), and those the simulation of Theorem 5.3
     needs (ZkMixJoin.mix_zk); the column indices are a possible output of the challenger get_I *)
  Hypothesis Hgt : good_tab n1 ell lo1 lo2 nB nS pplain a b cin cout sig wr we1 we2 tF tI.
  Hypothesis Hgood : @goodspecs Fq2 fzero fone fmul fsub specsJ.
  Hypothesis HrhoB : to_F (nth 0 (trhoB T) xzero) <> fzero.
  Hypothesis HnB : forall i j, (i < nB)%nat -> (j < nB)%nat -> @pw Zq qone qmul (zq_of omB) i = @pw Zq qone qmul (zq_of omB) j -> i = j.
  Hypothesis HnS : forall i j, (i < nS)%nat -> (j < nS)%nat -> @pw Zq qone qmul (zq_of omS) i = @pw Zq qone qmul (zq_of omS) j -> i = j.
  Hypothesis HomB0 : zq_of omB <> qzero.
  Hypothesis HomS0 : zq_of omS <> qzero.
  Hypothesis HdJB : exists c nm c', get_I c (sb nm) nqB (Z.of_nat nB) = Some (tJB T, c').
  Hypothesis HdJS : exists c nm c', get_I c (sb nm) nqS (Z.of_nat nS) = Some (tJS T, c').

  Lemma JBlen : List.length JBn = nqB.
  Proof.
    destruct HdJB as (c & nm & c' & h). rewrite length_map.
    exact (drawn_count _ _ _ nm _ (proj1 (proj2 (proj2 Hp))) (ex_intro _ c (ex_intro _ c' h))).
  Qed.
  Lemma JSlen : List.length JSn = nqS.
  Proof.
    destruct HdJS as (c & nm & c' & h). rewrite length_map.
    exact (drawn_count _ _ _ nm _ (proj1 (proj2 (proj2 (proj2 (proj2 Hp))))) (ex_intro _ c (ex_intro _ c' h))).
  Qed.

  Ltac pairs := repeat match goal with |- (_, _) = (_, _) => apply (f_equal2 pair) end.

  (* one run: the view of the proof is the model's honest transcript *)
  Theorem run_view : forall x y, In x RL1 -> In y coinsK ->
    exists P, proveT (kcOf x y) = Some P /\ viewP P = (EL (honLJ x), EO (hon2J x y)).
  Proof.
    intros x y hx hy.
    pose proof (proj1 (ZkTranscript.RL_In lf2 lf2_all specsJ dsA (map dgB (seq 0 n1)) dsC x) hx) as hsh.
    destruct x as [avs [[aA csA] [[aB csB] [aC csC]]]]. destruct hsh as (h0 & hA & hB & hC). cbn [fst snd] in h0, hA, hB, hC.
    assert (h7 : List.length avs = 7%nat) by (rewrite h0; reflexivity).
    unfold coinsMix in hy. apply (proj1 (O3L_In lq lq_all lf2 lf2_all _ _ _ _ _ _ _ _ _ _ y)) in hy.
    destruct y as [[pB pS] [[mB qB] [mS qS]]].
    destruct hy as ((lpB & hpB) & (lpS & hpS) & (lmB & hmB) & lqB & (lmS & hmS) & lqS).
    assert (hZ : shapedZ n1 ell lo1 lo2 kB nqB kS nqS pB pS mB qB mS qS).
    { unfold ZkOpen.lens in hpB, hpS. rewrite JBlen in hpB. rewrite JSlen in hpS.
      unfold datasB in lpB. unfold datasS in lpS. rewrite length_map, length_seq in lpB, lpS.
      unfold shapedZ. repeat split; assumption. }
    unfold kcOf, kOf. cbn [fst snd].
    set (kc := kz ell lo1 lo2 (kOf' k0 avs aA csA aB csB aC csC) pB pS mB qB mS qS).
    destruct (prove_some n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 tF tI kc Hgt) as [P eP].
    exists P. split; [exact eP |].
    destruct (prove_transcript n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 kc
                (gFt tF) (gIt tI) P eP) as [T' hT].
    pose proof (run_chal n1 ell lo1 lo2 nB nqB nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 tF tI kc P T' hT) as hc.
    destruct (xmix_prove_refines n1 ell lo1 lo2 kB nB nqB kS nS nqS omB omS tag pplain a b cin cout sig wr we1 we2 sigma k0
                (gFt tF) (gIt tI) (gFt_shape tF) (gIt_range tI) avs aA aB aC csA csB csC pB pS mB mS qB qS
                Hval Hw Hs Hp Hk0 h7 hA hB hC hZ P T' hT) as [hL hO].
    rewrite (honMix_chal n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 _ T' T _ hc) in hO.
    cbv beta in hO. rewrite (fT_chal n1 ell lo1 lo2 P T' T hc) in hO.
    destruct hc as (e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17 & e18 & e19).
    rewrite e18, e19 in hO.
    assert (eal : ExecProve.alT T' = ExecProve.alT T) by (unfold ExecProve.alT; rewrite e3; reflexivity).
    assert (ebe : ExecProve.beT T' = ExecProve.beT T) by (unfold ExecProve.beT; rewrite e3; reflexivity).
    cbv beta in hL. rewrite e1, e2, eal, ebe, e4, e5, e6, e8, e12, e7, e9, e10, e11, e13 in hL.
    destruct hL as (l1 & l2 & l3 & l4 & l5).
    unfold viewP, EL, hon2, kOf. cbn [fst snd].
    revert hO. generalize (honMix n1 ell lo1 lo2 omB omS pplain a b cin cout sig wr we1 we2 (kOf' k0 avs aA csA aB csB aC csC) T
                             (pB, pS, (mB, qB, (mS, qS)))).
    intros [[[mu [[vB pvB0] [vS pvS0]]] [ysB ysS]] [[eB eqB] [eS eqS]]] hO.
    destruct hO as (o1 & o2 & o3 & o4 & o5 & o6 & o7 & o8 & o9).
    unfold EO. pairs.
    - exact l1.
    - exact l2.
    - exact l3.
    - exact l4.
    - exact l5.
    - exact o1.
    - exact o2.
    - exact o3.
    - exact o4.
    - exact o5.
    - apply map_ext_in. intros i hi. apply in_seq in hi. unfold SOE in hi.
      destruct (Nat.ltb i (3 * rw)) eqn:ei.
      + apply Nat.ltb_lt in ei. exact (o6 i ei).
      + apply Nat.ltb_ge in ei.
        replace (XeP P i) with (XeP P (3 * rw + (i - 3 * rw))) by (f_equal; lia).
        exact (o7 (i - 3 * rw)%nat ltac:(lia)).
    - apply map_ext_in. intros i hi. apply in_seq in hi.
      destruct (Nat.ltb i rs) eqn:ei; [| destruct (Nat.ltb i (rs + 6)) eqn:ei'].
      + apply Nat.ltb_lt in ei.
        replace (XeP P (SO + i)) with (XeP P (sx n1 ell lo1 lo2 i))
          by (unfold sx; rewrite (proj2 (Nat.ltb_lt _ _) ei); reflexivity).
        exact (o8 i ltac:(lia)).
      + apply Nat.ltb_ge in ei. apply Nat.ltb_lt in ei'.
        replace (XeP P (SO + i)) with (XeP P (SO + rs + (i - rs))) by (f_equal; lia).
        exact (o9 (i - rs)%nat ltac:(lia)).
      + apply Nat.ltb_ge in ei. apply Nat.ltb_ge in ei'.
        replace (XeP P (SO + i)) with (XeP P (sx n1 ell lo1 lo2 (i - 6)))
          by (assert (hge : (rs <= i - 6)%nat) by lia; unfold sx; rewrite (proj2 (Nat.ltb_ge _ _) hge); f_equal; lia).
        exact (o8 (i - 6)%nat ltac:(lia)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* over all model coins *)

  Local Abbreviation Kx := (list_prod RL1 coinsK).

  Lemma T_lengths :
    List.length (tru T) = N /\ List.length (trv T) = N /\ List.length (trA T) = ell /\ List.length (try T) = n1
    /\ List.length (trz T) = m /\ List.length (ttc T) = ell /\ List.length (tkA T) = 3%nat /\ List.length (tkp T) = 9%nat.
  Proof.
    cbn [Tc tru trv trA try trz ttc tkA tkp]. rewrite !length_map, !length_seq, !(fun n v => proj1 (fitF_shape n v)).
    repeat split.
  Qed.

  (* the runs, coin by coin, are the model's honest transcripts *)
  Lemma runs_hon :
    map (fun p => option_map viewP (proveT (kcOf (fst p) (snd p)))) Kx
    = map (fun p => Some (EL (honLJ (fst p)), EO (hon2J (fst p) (snd p)))) Kx.
  Proof.
    apply map_ext_in. intros [x y] hin. apply in_prod_iff in hin. destruct hin as [hx hy].
    destruct (run_view x y hx hy) as (P & eP & eV). cbn [fst snd]. rewrite eP. cbn [option_map]. rewrite eV. reflexivity.
  Qed.

  (* mix_zk at the table's challenges, through the encoding *)
  Lemma hon_sim : Permutation (map (fun p => Some (EL (honLJ (fst p)), EO (hon2J (fst p) (snd p)))) Kx)
                              (map (fun v => Some (EL (simLJ (fst v)), EO (sim2J (fst v) (snd v)))) Kx).
  Proof.
    destruct T_lengths as (Hu & Hv & HrA & Hry & Hrz & Htc & HkA & Hkp).
    destruct Hgt as (Hnz & HrA0 & HrC0).
    pose proof (mix_zk n1 ell lo1 lo2 kB nB nqB kS nS nqS omB omS pplain a b cin cout sig wr we1 we2 sigma k0 T
                  Hw Hs Hu Hv HrA Hry Hrz Hval Htc HkA Hnz (xnz_sound _ HrA0) (xnz_sound _ HrC0) Hp Hk0 Hkp
                  HnB HnS HomB0 HomS0 HdJB HdJS Hgood HrhoB) as hz.
    cbv beta in hz.
    apply (Permutation_map (fun lo => Some (EL (fst lo), EO (snd lo)))) in hz. rewrite !map_map in hz.
    cbv beta in hz. cbn [fst snd] in hz. exact hz.
  Qed.

  Theorem xmix_zk_runs :
    Permutation (map (fun p => option_map viewP (proveT (kcOf (fst p) (snd p)))) Kx)
                (map (fun v => Some (EL (simLJ (fst v)), EO (sim2J (fst v) (snd v)))) Kx).
  Proof. rewrite runs_hon. exact hon_sim. Qed.

  (* ---------------------------------------------------------------- *)
  (* the prover's coins: the records of the prover's shapes, entries in [0, q), salts of k0 *)

  Definition PCok (k : coins) : Prop :=
    coins_ok n1 ell lo1 lo2 nB nqB nS nqS k /\ coins_red k
    /\ ksB k = ksB k0 /\ ksS1 k = ksS1 k0 /\ ksS2 k = ksS2 k0.

  Lemma shapedZ_o3 : forall pB pS mB qB mS qS, shapedZ n1 ell lo1 lo2 kB nqB kS nqS pB pS mB qB mS qS ->
    In (pB, pS, (mB, qB, (mS, qS))) coinsK.
  Proof.
    intros pB pS mB qB mS qS (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10).
    unfold coinsMix. apply (proj2 (O3L_In lq lq_all lf2 lf2_all _ _ _ _ _ _ _ _ _ _ _)).
    unfold shaped_o3, shapedP, shapedM, ZkOpen.lens. rewrite JBlen, JSlen.
    unfold datasB, datasS. rewrite !length_map, !length_seq. repeat split; assumption.
  Qed.

  Lemma o3_shapedZ : forall pB pS mB qB mS qS, In (pB, pS, (mB, qB, (mS, qS))) coinsK ->
    shapedZ n1 ell lo1 lo2 kB nqB kS nqS pB pS mB qB mS qS.
  Proof.
    intros pB pS mB qB mS qS hy. unfold coinsMix in hy. apply (proj1 (O3L_In lq lq_all lf2 lf2_all _ _ _ _ _ _ _ _ _ _ _)) in hy.
    destruct hy as ((lpB & hpB) & (lpS & hpS) & (lmB & hmB) & lqB & (lmS & hmS) & lqS).
    unfold ZkOpen.lens in hpB, hpS. rewrite JBlen in hpB. rewrite JSlen in hpS.
    unfold datasB in lpB. unfold datasS in lpS. rewrite length_map, length_seq in lpB, lpS.
    unfold shapedZ. repeat split; assumption.
  Qed.

  Lemma kcOf_ok : forall x y, In x RL1 -> In y coinsK -> PCok (kcOf x y).
  Proof.
    intros x y hx hy.
    pose proof (proj1 (ZkTranscript.RL_In lf2 lf2_all specsJ dsA (map dgB (seq 0 n1)) dsC x) hx) as hsh.
    destruct x as [avs [[aA csA] [[aB csB] [aC csC]]]]. destruct hsh as (h0 & hA & hB & hC). cbn [fst snd] in h0, hA, hB, hC.
    assert (h7 : List.length avs = 7%nat) by (rewrite h0; reflexivity).
    destruct y as [[pB pS] [[mB qB] [mS qS]]]. pose proof (o3_shapedZ _ _ _ _ _ _ hy) as hZ.
    unfold kcOf, kOf. cbn [fst snd].
    split; [| split; [| split; [| split]]]; try reflexivity.
    - exact (kz_ok n1 ell lo1 lo2 kB nB nqB kS nS nqS _ Hp
               (kOf_ok n1 ell lo1 lo2 nB nqB nS nqS k0 Hk0 avs aA csA aB csB aC csC h7 hA hB hC) pB pS mB qB mS qS hZ).
    - unfold coins_red, rowsRed, kz. cbn [kfB kpB kfS kpS1 kpS2 kmask kOf'].
      repeat split.
      + apply Forall_map. repeat constructor; apply Forall_firstn'; first [apply red_reZ | apply red_imZ].
      + apply Forall_app. split.
        * apply Forall_map, Forall_forall. intros r _. apply red_mapZof.
        * apply Forall_map. repeat constructor; apply Forall_skipn'; first [apply red_reZ | apply red_imZ].
      + apply Forall_map. repeat constructor; apply Forall_firstn'; first [apply red_reZ | apply red_imZ].
      + apply Forall_app. split.
        * apply Forall_map, Forall_forall. intros r _. apply red_mapZof.
        * apply Forall_map. repeat constructor; apply Forall_skipn'; first [apply red_reZ | apply red_imZ].
      + apply Forall_map, Forall_forall. intros r _. apply red_mapZof.
      + unfold kmaskOf'. apply red_of_F.
  Qed.

  Lemma kcOf_onto : forall k, PCok k -> exists x y, In x RL1 /\ In y coinsK /\ k = kcOf x y.
  Proof.
    intros k (hk & hr & s1 & s2 & s3).
    destruct (decode_shaped n1 ell lo1 lo2 kB nB nqB kS nS nqS k Hp hk hr) as (h7 & hA & hB & hC & hZ).
    exists (avsD k, ((aAD ell k, csAD ell k), ((aBD n1 ell k, csBD n1 ell k), (aCD n1 ell k, csCD n1 ell k)))).
    exists (pBD n1 ell lo1 k, pSD ell lo2 k, ((mBD n1 ell lo1 k, qBD n1 ell lo1 k), (mSD ell lo2 k, qSD ell lo2 k))).
    split; [| split].
    - apply (proj2 (ZkTranscript.RL_In lf2 lf2_all specsJ dsA (map dgB (seq 0 n1)) dsC _)).
      unfold ZkMix.shaped_rand. cbn [fst snd]. rewrite h7. repeat split; assumption.
    - apply shapedZ_o3. exact hZ.
    - rewrite (coins_onto n1 ell lo1 lo2 nB nqB nS nqS k hk hr) at 1.
      unfold kcOf, kOf. cbn [fst snd]. unfold kz. cbn [kOf' ksB ksS1 ksS2 kmask]. rewrite s1, s2, s3. reflexivity.
  Qed.

  Lemma kcOf_inj : forall p p', In p Kx -> In p' Kx -> kcOf (fst p) (snd p) = kcOf (fst p') (snd p') -> p = p'.
  Proof.
    intros [x y] [x' y'] hp hp' e. apply in_prod_iff in hp, hp'. destruct hp as [hx hy]. destruct hp' as [hx' hy'].
    pose proof (proj1 (ZkTranscript.RL_In lf2 lf2_all specsJ dsA (map dgB (seq 0 n1)) dsC x) hx) as hsh.
    pose proof (proj1 (ZkTranscript.RL_In lf2 lf2_all specsJ dsA (map dgB (seq 0 n1)) dsC x') hx') as hsh'.
    destruct x as [avs [[aA csA] [[aB csB] [aC csC]]]]. destruct hsh as (h0 & hA & hB & hC). cbn [fst snd] in h0, hA, hB, hC.
    destruct x' as [avs' [[aA' csA'] [[aB' csB'] [aC' csC']]]]. destruct hsh' as (h0' & hA' & hB' & hC').
    cbn [fst snd] in h0', hA', hB', hC'.
    assert (h7 : List.length avs = 7%nat) by (rewrite h0; reflexivity).
    assert (h7' : List.length avs' = 7%nat) by (rewrite h0'; reflexivity).
    destruct y as [[pB pS] [[mB qB] [mS qS]]]. destruct y' as [[pB' pS'] [[mB' qB'] [mS' qS']]].
    pose proof (o3_shapedZ _ _ _ _ _ _ hy) as hZ. pose proof (o3_shapedZ _ _ _ _ _ _ hy') as hZ'.
    unfold kcOf, kOf in e. cbn [fst snd] in e.
    pose proof (coins_back n1 ell lo1 lo2 kB nB nqB kS nS nqS k0 avs aA aB aC csA csB csC pB pS mB mS qB qS Hp h7 hA hB hC hZ)
      as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10).
    pose proof (coins_back n1 ell lo1 lo2 kB nB nqB kS nS nqS k0 avs' aA' aB' aC' csA' csB' csC' pB' pS' mB' mS' qB' qS'
                  Hp h7' hA' hB' hC' hZ') as (b1' & b2' & b3' & b4' & b5' & b6' & b7' & b8' & b9' & b10').
    rewrite e in b1, b2, b3, b4, b5, b6, b7, b8, b9, b10.
    congruence.
  Qed.

  (* Theorem 5.3 for the extracted prover: fix the challenges (a table, by name). Over every list PC
     that enumerates the prover's coin records once each (shapes of coins_ok, entries in [0, q), the
     salts of k0), the field elements of the proofs the extracted prover returns are a permutation of
     the simulated ones over the simulator's coins. The simulator does not use the witness
     (sim2_indep; simLx takes the statement and the challenges). *)
  Theorem xmix_zk_extracted : forall PC, NoDup PC -> (forall k, In k PC <-> PCok k) ->
    Permutation (map (fun k => option_map viewP (proveT k)) PC)
                (map (fun v => Some (EL (simLJ (fst v)), EO (sim2J (fst v) (snd v)))) Kx).
  Proof.
    intros PC hnd hin.
    assert (ndK : NoDup Kx).
    { apply NoDup_list_prod.
      - apply ZkTranscript.RL_NoDup. exact lf2_NoDup.
      - exact (O3L_NoDup lq lq_NoDup lf2 lf2_NoDup JBn JSn (datasB n1 ell lo1 wr we1 we2)
                 (datasS ell lo2 pplain a b cin cout sig wr we1 we2 k0 T) kB 2 kB kS 2 kS). }
    assert (hperm : Permutation PC (map (fun p => kcOf (fst p) (snd p)) Kx)).
    { apply NoDup_Permutation; [exact hnd | |].
      - apply NoDup_map_NoDup_ForallPairs; [| exact ndK]. intros p p' hp hp' e. exact (kcOf_inj p p' hp hp' e).
      - intro k. rewrite hin. split.
        + intro hk. destruct (kcOf_onto k hk) as (x & y & hx & hy & ->).
          apply in_map_iff. exists (x, y). split; [reflexivity | apply in_prod; assumption].
        + intro h. apply in_map_iff in h. destruct h as ([x y] & <- & h). apply in_prod_iff in h.
          exact (kcOf_ok x y (proj1 h) (proj2 h)). }
    apply Permutation_trans with (map (fun k => option_map viewP (proveT k)) (map (fun p => kcOf (fst p) (snd p)) Kx)).
    - apply Permutation_map. exact hperm.
    - rewrite map_map. exact xmix_zk_runs.
  Qed.

End Zk.
