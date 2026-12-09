(* ExecBind.v

   Binding of the Merkle commitment, for the verifier's path check
   (ExecVerify.merkle_ok), with the hash left as the concrete SHA-256.

   SHA-256 has collisions (it maps every byte string to 32 bytes), so binding
   cannot be an implication. It is stated as in the usual reduction: from an
   opened column whose path leads to the root of a committed tree, the
   function [tpairs] computes a list of pairs of SHA-256 inputs, two per level
   of the tree. If none of these pairs is a collision (nocoll), the opened
   column is the committed one.

   - root_from_bind: two paths of the same shape (sibling lengths equal
     level by level) that lead to the same root start at the same node,
     unless one of their pairs of hash inputs (hpairs) is a collision.
   - leaf_bind: two leaves with the same leaf hash have the same salt and
     entries, unless (salt ++ entries, salt' ++ entries') is a collision;
     salts of equal length, entries of equal number in [0, 256^10).
   - open_bind: an opened column (entries, salt, path) whose path leads
     root_from to the root of a committed tree (troot) is the committed
     column of that index, unless tpairs contains a collision.
   - merkle_ok_bind: the same for every opened column that merkle_ok
     accepts, for a list of committed trees (one per batch).

   For the composition (ExecCompose.v, ExecDecCompose.v):
   - pbatches_pinv and friends: the parser returns only byte strings with
     entries in [0, 256^10), 16-byte salts and paths of 32-byte nodes.
   - xmix_parse_shape, xmix_trG_some: shapes of a parsed shuffle proof, and
     what a successful transcript replay (any challenger gF, gI) implies:
     both merkle_ok checks pass and fXe is read off the opened columns.
   - xdec_parse_shape, xdec_front_some: the same for the decryption proof. *)

From Stdlib Require Import Utf8 ZArith List Lia Bool PeanoNat Arith String.
From Crypto Require Import Counting Card.
From Examples Require Import ConcreteField ExecField ExecHash ExecVerify ExecMerkle ExecProveBase ExecSerial ExecDec.
Import ListNotations.
Local Open Scope list_scope.

(* ---------------------------------------------------------------------- *)
(* collisions *)

(* none of the pairs is a collision of SHA-256 *)
Definition nocoll (ps : list (bytes * bytes)) : Prop :=
  forall u v, In (u, v) ps -> sha256 u = sha256 v -> u = v.

Lemma nocoll_app : forall ps qs, nocoll (ps ++ qs) <-> nocoll ps /\ nocoll qs.
Proof.
  intros ps qs. unfold nocoll. split.
  + intro h. split; intros u v hin; apply h; apply in_or_app; [left | right]; exact hin.
  + intros [h1 h2] u v hin. apply in_app_or in hin. destruct hin as [hin | hin]; [apply h1 | apply h2]; exact hin.
Qed.

Lemma nocoll_cons : forall p ps, nocoll (p :: ps) <-> (sha256 (fst p) = sha256 (snd p) -> fst p = snd p) /\ nocoll ps.
Proof.
  intros [u v] ps. unfold nocoll. cbn [fst snd]. split.
  + intro h. split; [apply h; left; reflexivity | intros u' v' hin; apply h; right; exact hin].
  + intros [h1 h2] u' v' [e | hin]; [injection e as <- <-; exact h1 | apply h2; exact hin].
Qed.

Lemma nocoll_flat_map : forall {A : Type} (f : A -> list (bytes * bytes)) l,
  nocoll (flat_map f l) -> forall x, In x l -> nocoll (f x).
Proof.
  intros A f l h x hx u v hin. apply h. apply in_flat_map. exists x. split; assumption.
Qed.

Lemma app_inj_len : forall {A : Type} (l1 r1 l2 r2 : list A),
  l1 ++ r1 = l2 ++ r2 -> List.length l1 = List.length l2 -> l1 = l2 /\ r1 = r2.
Proof.
  intros A l1; induction l1 as [| x l1 ih]; intros r1 [| y l2] r2 e hl; cbn in hl; try lia.
  + split; [reflexivity | exact e].
  + injection e as -> e. destruct (ih _ _ _ e ltac:(lia)) as [-> ->]. split; reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* paths *)

(* the input of SHA-256 at one level: the node, then the sibling, in the order of the index bit *)
Definition hinput (h s : bytes) (j : Z) : bytes := if Z.even j then h ++ s else s ++ h.

(* the pairs of inputs, level by level, of two paths from the same index *)
Fixpoint hpairs (h h' : bytes) (j : Z) (p p' : list bytes) : list (bytes * bytes) :=
  match p, p' with
  | s :: r, s' :: r' =>
      (hinput h s j, hinput h' s' j) :: hpairs (sha256 (hinput h s j)) (sha256 (hinput h' s' j)) (Z.shiftr j 1) r r'
  | _, _ => []
  end.

Lemma root_from_cons : forall h j s r,
  root_from h j (s :: r) = root_from (sha256 (hinput h s j)) (Z.shiftr j 1) r.
Proof. intros h j s r. cbn [root_from]. unfold hinput. destruct (Z.even j); reflexivity. Qed.

Theorem root_from_bind : forall p p' h h' j,
  Forall2 (fun s s' => List.length s = List.length s') p p' ->
  List.length h = List.length h' ->
  nocoll (hpairs h h' j p p') ->
  root_from h j p = root_from h' j p' -> h = h'.
Proof.
  induction p as [| s r ih]; intros p' h h' j hf hh hn he; inversion hf as [| s0 s' r0 r' hs hr]; subst.
  + exact he.
  + rewrite !root_from_cons in he. cbn [hpairs] in hn. apply nocoll_cons in hn. cbn [fst snd] in hn.
    destruct hn as [h1 h2].
    assert (hu : sha256 (hinput h s j) = sha256 (hinput h' s' j))
      by (apply (ih r' _ _ (Z.shiftr j 1)); [exact hr | rewrite !sha256_length; reflexivity | exact h2 | exact he]).
    specialize (h1 hu). unfold hinput in h1. destruct (Z.even j).
    - exact (proj1 (app_inj_len _ _ _ _ h1 hh)).
    - exact (proj2 (app_inj_len _ _ _ _ h1 hs)).
Qed.

(* the siblings of a path of the tree are hashes or leaves *)
Lemma up_all : forall (P : bytes -> Prop) l, (forall x, P (sha256 x)) -> Forall P (up l).
Proof.
  intros P l hP. remember (List.length l) as k eqn:ek. revert l ek.
  induction k as [k ih] using lt_wf_ind. intros [| a [| b r]] ek; cbn [up]; try constructor.
  + apply hP.
  + apply (ih (List.length r)); [cbn in ek; lia | reflexivity].
Qed.

Lemma mpath_shape : forall d l j, List.length l = (2 ^ d)%nat -> (j < 2 ^ d)%nat ->
  Forall (fun x => List.length x = 32%nat) l ->
  List.length (mpath d l j) = d /\ Forall (fun x => List.length x = 32%nat) (mpath d l j).
Proof.
  induction d as [| d ih]; intros l j hl hj hf; [split; [reflexivity | constructor] |].
  assert (hk : List.length l = (2 * 2 ^ d)%nat) by (rewrite hl; cbn [Nat.pow]; lia).
  assert (hu : List.length (up l) = (2 ^ d)%nat) by (apply up_length; exact hk).
  assert (hj2 : (Nat.div2 j < 2 ^ d)%nat)
    by (rewrite Nat.div2_div; apply Nat.Div0.div_lt_upper_bound; cbn [Nat.pow] in hj; lia).
  destruct (ih (up l) (Nat.div2 j) hu hj2 (up_all _ l (fun x => sha256_length x))) as [h1 h2].
  cbn [mpath]. split; [cbn [List.length]; rewrite h1; reflexivity |]. constructor; [| exact h2].
  rewrite Forall_nth in hf. apply hf. rewrite hk. unfold sib.
  destruct (Nat.even j) eqn:ev; [| lia].
  apply Nat.even_spec in ev. destruct ev as [k ->]. cbn [Nat.pow] in hj. lia.
Qed.

(* ---------------------------------------------------------------------- *)
(* leaves *)

Definition bytesB : Z := (256 ^ Z.of_nat EB)%Z.
Definition inB (x : Z) : Prop := (0 <= x < bytesB)%Z.

Lemma ser_base_inj : forall x y, inB x -> inB y -> ser_base x = ser_base y -> x = y.
Proof.
  intros x y hx hy e. unfold ser_base in e.
  rewrite <-(from_be_be_bytes EB x hx), <-(from_be_be_bytes EB y hy), e. reflexivity.
Qed.

Lemma ser_entries_inj : forall e e', List.length e = List.length e' -> Forall inB e -> Forall inB e' ->
  flat_map ser_base e = flat_map ser_base e' -> e = e'.
Proof.
  induction e as [| x e ih]; intros [| y e'] hl he he' h; cbn in hl; try lia; [reflexivity |].
  inversion he; inversion he'; subst. cbn [flat_map] in h.
  destruct (app_inj_len _ _ _ _ h ltac:(unfold ser_base; rewrite !be_bytes_length; reflexivity)) as [h1 h2].
  f_equal; [apply ser_base_inj; assumption | apply ih; [lia | assumption | assumption | exact h2]].
Qed.

Definition linput (salt : bytes) (e : list Z) : bytes := salt ++ flat_map ser_base e.

Theorem leaf_bind : forall salt salt' e e',
  List.length salt = List.length salt' -> List.length e = List.length e' -> Forall inB e -> Forall inB e' ->
  (sha256 (linput salt e) = sha256 (linput salt' e') -> linput salt e = linput salt' e') ->
  leaf_hash salt e = leaf_hash salt' e' -> salt = salt' /\ e = e'.
Proof.
  intros salt salt' e e' hs hl he he' hn h. unfold leaf_hash, sha256_ser in h. fold (linput salt e) (linput salt' e') in h.
  specialize (hn h). unfold linput in hn. destruct (app_inj_len _ _ _ _ hn hs) as [h1 h2].
  split; [exact h1 | apply ser_entries_inj; assumption].
Qed.

(* ---------------------------------------------------------------------- *)
(* a committed tree: 2^d leaves, leaf k = leaf_hash (ts k) (tc k) *)

Definition tleaves (d : nat) (ts : nat -> bytes) (tc : nat -> list Z) : list bytes :=
  map (fun k => leaf_hash (ts k) (tc k)) (seq 0 (2 ^ d)).

Definition troot (d : nat) (ts : nat -> bytes) (tc : nat -> list Z) : bytes := mroot d (tleaves d ts tc).

(* the pairs of hash inputs that the check of one opened item compares with the committed tree *)
Definition tpairs (d : nat) (ts : nat -> bytes) (tc : nat -> list Z) (j : nat) (it : list Z * bytes * list bytes)
  : list (bytes * bytes) :=
  let '(e, salt, path) := it in
  (linput salt e, linput (ts j) (tc j))
    :: hpairs (leaf_hash salt e) (leaf_hash (ts j) (tc j)) (Z.of_nat j) path (mpath d (tleaves d ts tc) j).

Lemma tleaves_nth : forall d ts tc j, (j < 2 ^ d)%nat -> nth j (tleaves d ts tc) [] = leaf_hash (ts j) (tc j).
Proof.
  intros d ts tc j hj. unfold tleaves.
  rewrite (nth_indep _ [] (leaf_hash (ts 0%nat) (tc 0%nat))) by (rewrite length_map, length_seq; exact hj).
  rewrite (map_nth (fun k => leaf_hash (ts k) (tc k))), seq_nth by exact hj. reflexivity.
Qed.

Lemma forall2_len32 : forall p q : list bytes, List.length p = List.length q ->
  Forall (fun x => List.length x = 32%nat) p -> Forall (fun x => List.length x = 32%nat) q ->
  Forall2 (fun s s' => List.length s = List.length s') p q.
Proof.
  induction p as [| x r ih]; intros [| y q] hl hp hq; cbn in hl; try lia; constructor.
  + inversion hp; inversion hq; subst. congruence.
  + inversion hp; inversion hq; subst. apply ih; [lia | assumption | assumption].
Qed.

Theorem open_bind : forall d ts tc j e salt path,
  (j < 2 ^ d)%nat ->
  List.length path = d -> Forall (fun x => List.length x = 32%nat) path ->
  List.length salt = List.length (ts j) -> List.length e = List.length (tc j) ->
  Forall inB e -> Forall inB (tc j) ->
  nocoll (tpairs d ts tc j (e, salt, path)) ->
  root_from (leaf_hash salt e) (Z.of_nat j) path = troot d ts tc ->
  salt = ts j /\ e = tc j.
Proof.
  intros d ts tc j e salt path hj hp hp32 hs hl he htc hn hr.
  unfold tpairs in hn. apply nocoll_cons in hn. cbn [fst snd] in hn. destruct hn as [h1 h2].
  assert (hL : List.length (tleaves d ts tc) = (2 ^ d)%nat) by (unfold tleaves; rewrite length_map, length_seq; reflexivity).
  assert (hL32 : Forall (fun x => List.length x = 32%nat) (tleaves d ts tc))
    by (unfold tleaves; apply Forall_map, Forall_forall; intros; apply sha256_length).
  destruct (mpath_shape d _ j hL hj hL32) as [hm1 hm2].
  unfold troot in hr. rewrite <-(root_from_path d _ j hL hj), tleaves_nth in hr by exact hj.
  apply leaf_bind; try assumption.
  apply (root_from_bind path (mpath d (tleaves d ts tc) j) _ _ (Z.of_nat j)); [| unfold leaf_hash, sha256_ser; rewrite !sha256_length; reflexivity | exact h2 | exact hr].
  refine (forall2_len32 path (mpath d (tleaves d ts tc) j) _ hp32 hm2). transitivity d; [exact hp | symmetry; exact hm1].
Qed.

(* ---------------------------------------------------------------------- *)
(* every column that merkle_ok accepts, for a list of committed trees *)

Definition dsalt0 : nat -> bytes := fun _ => [].
Definition dcol0 : nat -> list Z := fun _ => [].
Definition ditem : list Z * bytes * list bytes := ([], [], []).

(* the pairs of one opened column (one item per batch), and of all opened columns *)
Definition colpairs (d : nat) (ts : list (nat -> bytes)) (tcs : list (nat -> list Z)) (j : nat)
  (bs : list (list Z * bytes * list bytes)) : list (bytes * bytes) :=
  flat_map (fun q => tpairs d (nth (fst q) ts dsalt0) (nth (fst q) tcs dcol0) j (snd q))
           (combine (seq 0 (List.length bs)) bs).

Definition runpairs (d : nat) (ts : list (nat -> bytes)) (tcs : list (nat -> list Z)) (js : list nat)
  (cols : list (list (list Z * bytes * list bytes))) : list (bytes * bytes) :=
  flat_map (fun p => colpairs d ts tcs (fst p) (snd p)) (combine js cols).

(* the shape the parser gives an item, and the shape of a committed tree *)
Definition item_ok (d cnt : nat) (it : list Z * bytes * list bytes) : Prop :=
  let '(e, salt, path) := it in
  List.length e = cnt /\ Forall inB e /\ List.length salt = 16%nat /\
  List.length path = d /\ Forall (fun x => List.length x = 32%nat) path.

Definition tree_ok (n cnt : nat) (ts : nat -> bytes) (tc : nat -> list Z) : Prop :=
  forall j, (j < n)%nat -> List.length (ts j) = 16%nat /\ List.length (tc j) = cnt /\ Forall inB (tc j).

Lemma in_combine_nth : forall {A B : Type} (l1 : list A) (l2 : list B) i d1 d2,
  (i < List.length l1)%nat -> (i < List.length l2)%nat -> In (nth i l1 d1, nth i l2 d2) (combine l1 l2).
Proof.
  intros A B l1; induction l1 as [| x l1 ih]; intros l2 i d1 d2 h1 h2; [cbn in h1; lia |].
  destruct l2 as [| y l2]; [cbn in h2; lia |]. cbn [List.length] in h1, h2.
  destruct i as [| i]; [left; reflexivity |]. cbn [nth combine]. right. apply ih; lia.
Qed.

Lemma nth_map_lt : forall {A B : Type} (f : A -> B) (l : list A) (d' : B) (d : A) i,
  (i < List.length l)%nat -> nth i (map f l) d' = f (nth i l d).
Proof.
  intros A B f l d' d i h. rewrite (nth_indep (map f l) d' (f d)) by (rewrite length_map; exact h).
  apply map_nth.
Qed.

Lemma forall2_nth : forall {A B : Type} (R : A -> B -> Prop) l1 l2 i d1 d2,
  Forall2 R l1 l2 -> (i < List.length l1)%nat -> R (nth i l1 d1) (nth i l2 d2).
Proof.
  intros A B R l1 l2 i d1 d2 h. revert i. induction h as [| x y l1 l2 hxy h ih]; intros i hi; cbn in hi; [lia |].
  destruct i as [| i]; [exact hxy | apply ih; lia].
Qed.

Theorem merkle_ok_bind : forall d ts tcs cnts roots js cols k,
  List.length ts = List.length cnts -> List.length tcs = List.length cnts ->
  (forall b, (b < List.length cnts)%nat ->
     tree_ok (2 ^ d) (nth b cnts 0%nat) (nth b ts dsalt0) (nth b tcs dcol0)) ->
  roots = map (fun b => troot d (nth b ts dsalt0) (nth b tcs dcol0)) (seq 0 (List.length cnts)) ->
  merkle_ok roots js cols = true ->
  nocoll (runpairs d ts tcs js cols) ->
  (k < List.length js)%nat -> (k < List.length cols)%nat -> (nth k js 0 < 2 ^ d)%nat ->
  Forall2 (item_ok d) cnts (nth k cols []) ->
  map (fun it => fst (fst it)) (nth k cols []) = map (fun b => nth b tcs dcol0 (nth k js 0%nat)) (seq 0 (List.length cnts)).
Proof.
  intros d ts tcs cnts roots js cols k hts htcs htree hroots hm hn hk1 hk2 hj hf.
  set (j := nth k js 0%nat) in *. set (bs := nth k cols []) in *.
  assert (hin : In (j, bs) (combine js cols)) by (apply in_combine_nth; assumption).
  unfold merkle_ok in hm. rewrite forallb_forall in hm. specialize (hm _ hin). cbv beta iota in hm.
  rewrite forallb_forall in hm.
  assert (hnc : nocoll (colpairs d ts tcs j bs)) by exact (nocoll_flat_map _ _ hn (j, bs) hin).
  assert (hlb : List.length bs = List.length cnts) by (symmetry; exact (Forall2_length hf)).
  apply nth_ext with (d := []) (d' := []); [rewrite !length_map, length_seq; exact hlb |].
  intros b hb. rewrite length_map in hb.
  rewrite (nth_map_lt _ _ _ ditem) by exact hb.
  rewrite (nth_map_lt _ _ _ 0%nat) by (rewrite length_seq; lia).
  rewrite seq_nth by lia. cbn [Nat.add].
  assert (hbin : In (b, nth b bs ditem) (combine (seq 0 (List.length bs)) bs)).
  { replace b with (nth b (seq 0 (List.length bs)) 0%nat) at 1 by (rewrite seq_nth by exact hb; reflexivity).
    apply in_combine_nth; [rewrite length_seq |]; exact hb. }
  assert (hit := forall2_nth _ _ _ b 0%nat ditem hf ltac:(lia)).
  assert (hnb := nocoll_flat_map _ _ hnc _ hbin). cbn [fst snd] in hnb.
  specialize (hm _ hbin). cbn [fst snd] in hm.
  destruct (htree b ltac:(lia) j hj) as (hs1 & hs2 & hs3).
  assert (hr : nth_error roots b = Some (troot d (nth b ts dsalt0) (nth b tcs dcol0))).
  { rewrite hroots, nth_error_map.
    rewrite (nth_error_nth' (seq 0 (List.length cnts)) 0%nat) by (rewrite length_seq; lia).
    rewrite seq_nth by lia. reflexivity. }
  destruct (nth b bs ditem) as [[e salt] path] eqn:eit. cbn [fst].
  cbv beta iota in hm. rewrite hr in hm.
  destruct (list_eq_dec Z.eq_dec _ _) as [hroot | _]; [| discriminate hm].
  destruct hit as (he1 & he2 & hsl & hpl & hp32).
  exact (proj2 (open_bind d _ _ j e salt path hj hpl hp32 ltac:(rewrite hsl, hs1; reflexivity)
                  ltac:(rewrite he1, hs2; reflexivity) he2 hs3 hnb hroot)).
Qed.

(* ---------------------------------------------------------------------- *)
(* what the parser gives: shapes of the opened items *)

(* the proof is a byte string: no negative entries *)
Definition bytes_ok (s : bytes) : Prop := Forall (fun x => (0 <= x)%Z) s.

(* a parser step g keeps the rest a byte string and gives a value with property P *)
Definition pinv {A : Type} (P : A -> Prop) (g : bytes -> option (A * bytes)) : Prop :=
  forall s x r, g s = Some (x, r) -> bytes_ok s -> P x /\ bytes_ok r.

Lemma take_some : forall k s t r, ExecVerify.take k s = Some (t, r) -> s = t ++ r /\ List.length t = k.
Proof.
  induction k as [| k ih]; intros s t r h; cbn in h.
  + injection h as <- <-. split; reflexivity.
  + destruct s as [| x s]; [discriminate h |].
    destruct (ExecVerify.take k s) as [[t' r'] |] eqn:e; [| discriminate h].
    injection h as <- <-. destruct (ih _ _ _ e) as [-> <-]. split; reflexivity.
Qed.

Lemma take_pinv : forall k, pinv (fun t => bytes_ok t /\ List.length t = k) (ExecVerify.take k).
Proof.
  intros k s t r h hb. destruct (take_some k s t r h) as [-> hl]. unfold bytes_ok in hb.
  apply Forall_app in hb. tauto.
Qed.

Lemma fold_from_be_nonneg : forall l acc, (0 <= acc)%Z -> bytes_ok l ->
  (0 <= fold_left (fun acc b => acc * 256 + b) l acc)%Z.
Proof.
  induction l as [| x l ih]; intros acc ha hb; [exact ha |].
  inversion hb; subst. cbn [fold_left]. apply ih; [lia | assumption].
Qed.

Lemma pbase_pinv : pinv (fun v => (0 <= v < Q)%Z) pbase.
Proof.
  intros s v r h hb. unfold pbase, bindo in h.
  destruct (ExecVerify.take EB s) as [[t r'] |] eqn:e; [| discriminate h]. cbn [fst snd] in h.
  destruct (Z.ltb (from_be t) Q) eqn:hq; [| discriminate h]. injection h as <- <-.
  destruct (take_pinv EB s t r' e hb) as [[ht _] hr]. split; [| exact hr].
  apply Z.ltb_lt in hq. split; [apply fold_from_be_nonneg; [lia | exact ht] | exact hq].
Qed.

Lemma pf_pinv : pinv (fun _ => True) pf.
Proof.
  intros s x r h hb. unfold pf, bindo in h.
  destruct (pbase s) as [[v1 r1] |] eqn:e1; [| discriminate h]. cbn [fst snd] in h.
  destruct (pbase r1) as [[v2 r2] |] eqn:e2; [| discriminate h]. injection h as <- <-.
  destruct (pbase_pinv _ _ _ e1 hb) as [_ h1]. destruct (pbase_pinv _ _ _ e2 h1) as [_ h2]. tauto.
Qed.

Lemma prep_pinv : forall {A : Type} (P : A -> Prop) f, pinv P f ->
  forall n, pinv (fun l => List.length l = n /\ Forall P l) (prep n f).
Proof.
  intros A P f hf n. induction n as [| n ih]; intros s l r h hb; cbn [prep] in h.
  + injection h as <- <-. split; [split; [reflexivity | constructor] | exact hb].
  + unfold bindo in h. destruct (f s) as [[x r1] |] eqn:e1; [| discriminate h]. cbn [fst snd] in h.
    destruct (prep n f r1) as [[l' r2] |] eqn:e2; [| discriminate h]. injection h as <- <-.
    destruct (hf _ _ _ e1 hb) as [hx h1]. destruct (ih _ _ _ e2 h1) as [[hl hP] h2].
    split; [split; [cbn; rewrite hl; reflexivity | constructor; assumption] | exact h2].
Qed.

Lemma pmsgs_pinv : forall degs, pinv (fun _ => True) (pmsgs degs).
Proof.
  induction degs as [| d ds ih]; intros s x r h hb; cbn [pmsgs] in h.
  + injection h as <- <-. tauto.
  + unfold bindo in h. destruct (prep d pf s) as [[x1 r1] |] eqn:e1; [| discriminate h]. cbn [fst snd] in h.
    destruct (pmsgs ds r1) as [[x2 r2] |] eqn:e2; [| discriminate h]. injection h as <- <-.
    destruct (prep_pinv _ _ pf_pinv d _ _ _ e1 hb) as [_ h1]. destruct (ih _ _ _ e2 h1) as [_ h2]. tauto.
Qed.

Lemma Q_inB : forall v, (0 <= v < Q)%Z -> inB v.
Proof. intros v hv. unfold inB, bytesB. pose proof Q_bytes. lia. Qed.

Lemma pitem_pinv : forall cnt logn, pinv (item_ok logn cnt) (pitem cnt logn).
Proof.
  intros cnt logn s it r h hb. unfold pitem, bindo in h.
  destruct (prep cnt pbase s) as [[e r1] |] eqn:e1; [| discriminate h]. cbn [fst snd] in h.
  destruct (ExecVerify.take 16 r1) as [[salt r2] |] eqn:e2; [| discriminate h]. cbn [fst snd] in h.
  destruct (prep logn (ExecVerify.take 32) r2) as [[path r3] |] eqn:e3; [| discriminate h]. cbn [fst snd] in h.
  injection h as <- <-.
  destruct (prep_pinv _ _ pbase_pinv cnt _ _ _ e1 hb) as [[hl he] h1].
  destruct (take_pinv 16 _ _ _ e2 h1) as [[_ hs] h2].
  destruct (prep_pinv _ _ (take_pinv 32) logn _ _ _ e3 h2) as [[hp hp32] h3].
  split; [| exact h3]. unfold item_ok. split; [exact hl |]. split.
  + eapply Forall_impl; [| exact he]. intros v hv. exact (Q_inB v hv).
  + split; [exact hs |]. split; [exact hp |]. eapply Forall_impl; [| exact hp32]. intros x [_ hx]. exact hx.
Qed.

Lemma pbatches_pinv : forall cnts logn, pinv (Forall2 (item_ok logn) cnts) (pbatches cnts logn).
Proof.
  induction cnts as [| c cs ih]; intros logn s x r h hb; cbn [pbatches] in h.
  + injection h as <- <-. split; [constructor | exact hb].
  + unfold bindo in h. destruct (pitem c logn s) as [[x1 r1] |] eqn:e1; [| discriminate h]. cbn [fst snd] in h.
    destruct (pbatches cs logn r1) as [[x2 r2] |] eqn:e2; [| discriminate h]. injection h as <- <-.
    destruct (pitem_pinv c logn _ _ _ e1 hb) as [h1 hb1]. destruct (ih logn _ _ _ e2 hb1) as [h2 hb2].
    split; [constructor; assumption | exact hb2].
Qed.

(* ---------------------------------------------------------------------- *)
(* helpers for the compositions (ExecCompose.v, ExecDecCompose.v) *)

Lemma log2n_pow : forall d fuel, (d <= fuel)%nat -> log2n fuel (2 ^ d) = d.
Proof.
  induction d as [| d ih]; intros fuel h; destruct fuel as [| fuel]; try lia; try reflexivity.
  cbn [log2n]. assert (h2 : (1 <= 2 ^ d)%nat) by (apply Nat.le_succ_l, Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  replace (Nat.leb (2 ^ S d) 1) with false by (symmetry; apply Nat.leb_gt; cbn [Nat.pow]; lia).
  rewrite Nat.pow_succ_r', Nat.mul_comm, Nat.div_mul by lia. f_equal. apply ih. lia.
Qed.

(* a query set of the opening: nq distinct columns below n *)
Lemma qspace_mem : forall n t J, In J (qspace n t) -> List.length J = t /\ forall j, In j J -> (j < n)%nat.
Proof.
  intros n t J h. unfold qspace in h. apply filter_In in h. destruct h as [h _].
  apply all_lists_In in h. destruct h as [hl hf]. split; [exact hl |].
  intros j hj. rewrite Forall_forall in hf. apply hf, in_seq in hj. lia.
Qed.

(* the entries of one opened column, batch after batch *)
Definition entries (bs : list (list Z * bytes * list bytes)) : list Z := flat_map (fun it => fst (fst it)) bs.

Lemma entries_eq : forall (bs : list (list Z * bytes * list bytes)) cs,
  map (fun it => fst (fst it)) bs = cs -> entries bs = List.concat cs.
Proof. intros bs cs h. unfold entries. rewrite flat_map_concat_map. f_equal. exact h. Qed.

Section Front.

  Variables n1 ell lo1 lo2 : nat.
  Variables (kB nB nqB kS nS nqS : nat).
  Variable tag : bytes.
  Variables (a b : list Z) (cin cout : list (list Z * list Z)).

  Local Abbreviation SO := (SOE n1 ell lo1).
  Local Abbreviation rs := (rsE ell lo2).

  Theorem xmix_parse_shape : forall prf P, bytes_ok prf ->
    xmix_parse n1 ell lo1 lo2 kB nB nqB kS nS nqS prf = Some P ->
    List.length (qcB P) = nqB /\ Forall (Forall2 (item_ok (log2n 64 nB)) [SO]) (qcB P) /\
    List.length (qcS P) = nqS /\ Forall (Forall2 (item_ok (log2n 64 nS)) [(rs + 6)%nat; (4 * rs + 1)%nat]) (qcS P).
  Proof.
    intros prf P hb h. unfold xmix_parse in h. cbv zeta in h.
    repeat match type of h with
    | bindo ?o _ = Some _ =>
        let x := fresh "x" in let r := fresh "r" in let e := fresh "e" in
        destruct o as [[x r] |] eqn:e; cbn [bindo fst snd] in h; [| discriminate h]
    end.
    repeat match goal with
    | e : ?g ?s = Some (?x, ?r), hb : bytes_ok ?s |- _ =>
        lazymatch goal with _ : bytes_ok r |- _ => fail | _ => idtac end;
        let hp := fresh "hp" in let hb' := fresh "hb" in
        first [ destruct (take_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (prep_pinv _ _ pf_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (pmsgs_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (pf_pinv _ _ _ e hb) as [hp hb']
              | destruct (prep_pinv _ _ (pbatches_pinv _ _) _ _ _ _ e hb) as [hp hb'] ]
    end.
    match type of h with (if ?c then _ else _) = _ => destruct c; [discriminate h |] end.
    injection h as <-. cbn [qcB qcS].
    repeat match goal with hp : List.length ?l = ?n /\ Forall (Forall2 _ _) ?l |- _ => destruct hp end.
    repeat split; assumption.
  Qed.

  Variables (gF : chal -> bytes -> nat -> option (list xf * chal))
            (gI : chal -> bytes -> nat -> Z -> option (list Z * chal)).


  (* what a successful run of the transcript gives: both path checks passed, and the opened
     entries of the record are read from the parsed columns *)
  Theorem xmix_trG_some : forall P f,
    xmix_trG n1 ell lo1 lo2 nB nqB nS nqS tag a b cin cout gF gI P = Some f ->
    merkle_ok [qrB P] (fJB f) (qcB P) = true /\ merkle_ok [qr1 P; qr2 P] (fJS f) (qcS P) = true /\
    forall i j, fXe f i j =
      if Nat.ltb i SO then bx (nth i (nth (idx_of (fJB f) j 0) (map entries (qcB P)) []) 0%Z)
      else bx (nth (i - SO) (nth (idx_of (fJS f) j 0) (map entries (qcS P)) []) 0%Z).
  Proof.
    intros P f h. unfold xmix_trG in h. cbv zeta in h.
    repeat match type of h with
    | bindo ?o _ = Some _ =>
        let x := fresh "x" in let e := fresh "e" in
        destruct o as [x |] eqn:e; cbn [bindo] in h; [| discriminate h]
    end.
    match type of h with (if negb (?c1 && ?c2) then _ else _) = _ =>
      destruct c1 eqn:m1; destruct c2 eqn:m2; cbn [andb negb] in h; try discriminate h end.
    injection h as <-. split; [exact m1 |]. split; [exact m2 |]. intros i j. reflexivity.
  Qed.

  Lemma idx_of_spec : forall js j k, In j js ->
    exists p, idx_of js j k = (k + p)%nat /\ (p < List.length js)%nat /\ nth p js 0%nat = j.
  Proof.
    induction js as [| x js ih]; intros j k h; [destruct h |]. cbn [idx_of].
    destruct (Nat.eqb x j) eqn:e.
    + apply Nat.eqb_eq in e. exists 0%nat. cbn. split; [lia | split; [lia | exact e]].
    + destruct h as [-> | h]; [rewrite Nat.eqb_refl in e; discriminate e |].
      destruct (ih j (S k) h) as (p & h1 & h2 & h3). exists (S p). cbn. split; [lia | split; [lia | exact h3]].
  Qed.

End Front.

Section DecFront.

  Variables n1 ell lo1 kd base : nat.
  Variables (kB nB nqB kS nS nqS : nat).
  Variable tag : bytes.
  Variables (a b : list Z) (us ts : list (list Z)).

  Local Abbreviation SO := (SOX n1 ell lo1 kd).

  Theorem xdec_parse_shape : forall prf P, bytes_ok prf ->
    xdec_parse n1 ell lo1 kd base kB nB nqB kS nS nqS prf = Some P ->
    List.length (pcolsB P) = nqB /\ Forall (Forall2 (item_ok (log2n 64 nB)) [SO]) (pcolsB P) /\
    List.length (pcolsS P) = nqS /\ Forall (Forall2 (item_ok (log2n 64 nS)) [11%nat]) (pcolsS P).
  Proof.
    intros prf P hb h. unfold xdec_parse in h. cbv zeta in h.
    repeat match type of h with
    | bindo ?o _ = Some _ =>
        let x := fresh "x" in let r := fresh "r" in let e := fresh "e" in
        destruct o as [[x r] |] eqn:e; cbn [bindo fst snd] in h; [| discriminate h]
    end.
    repeat match goal with
    | e : ?g ?s = Some (?x, ?r), hb : bytes_ok ?s |- _ =>
        lazymatch goal with _ : bytes_ok r |- _ => fail | _ => idtac end;
        let hp := fresh "hp" in let hb' := fresh "hb" in
        first [ destruct (take_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (prep_pinv _ _ pf_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (pmsgs_pinv _ _ _ _ e hb) as [hp hb']
              | destruct (pf_pinv _ _ _ e hb) as [hp hb']
              | destruct (prep_pinv _ _ (pbatches_pinv _ _) _ _ _ _ e hb) as [hp hb'] ]
    end.
    match type of h with (if ?c then _ else _) = _ => destruct c; [discriminate h |] end.
    injection h as <-. cbn [pcolsB pcolsS].
    repeat match goal with hp : List.length ?l = ?n /\ Forall (Forall2 _ _) ?l |- _ => destruct hp end.
    repeat split; assumption.
  Qed.

  Theorem xdec_front_some : forall rb rs G mG zG mT zT mu vS1 vS2 vSs vSe vSm pvB pvS colsB colsS f,
    xdec_front n1 ell lo1 kd base nB nqB nS nqS tag a b us ts rb rs G mG zG mT zT mu vS1 vS2 vSs vSe vSm pvB pvS
               colsB colsS = Some f ->
    merkle_ok [rb] (dJB f) colsB = true /\ merkle_ok [rs] (dJS f) colsS = true /\
    forall i j, dXe f i j =
      if Nat.ltb i SO then bx (nth i (nth (idx_of (dJB f) j 0) (map entries colsB) []) 0%Z)
      else bx (nth (i - SO) (nth (idx_of (dJS f) j 0) (map entries colsS) []) 0%Z).
  Proof.
    intros rb rs G mG zG mT zT mu vS1 vS2 vSs vSe vSm pvB pvS colsB colsS f h. unfold xdec_front in h. cbv zeta in h.
    match type of h with (if negb ?c then _ else _) = _ =>
      destruct c eqn:hc; cbn [negb] in h; cbv beta iota in h; [| discriminate h] end.
    repeat match type of h with
    | bindo ?o _ = Some _ =>
        let x := fresh "x" in let e := fresh "e" in
        destruct o as [x |] eqn:e; [rewrite bindo_some in h; cbv beta in h | rewrite bindo_none in h; discriminate h]
    end.
    match type of h with (if negb (?c1 && ?c2) then _ else _) = _ =>
      destruct c1 eqn:m1; destruct c2 eqn:m2; cbn [andb negb] in h; cbv beta iota in h; try discriminate h end.
    injection h as <-. split; [exact m1 |]. split; [exact m2 |]. intros i j. reflexivity.
  Qed.

End DecFront.
