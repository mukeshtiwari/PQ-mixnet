(* DecAgree.v

   The counterpart of MixAgree.v for the decryption proof: at one
   challenge tuple, PreAccD and valsD (DecSound.v) read the prover's
   functions only at that tuple, and the sumcheck replays read the
   strategies only on the prefixes of the challenge vectors. Two provers
   that send the same messages at a tuple are accepted or rejected
   together at that tuple (PreAccD_agree, valsD_agree). The opening is
   covered by AccO_agree of MixAgree.v. *)

From Stdlib Require Import Utf8 List Lia Bool setoid_ring.Field Permutation PeanoNat Arith.
From Algebra Require Import Hierarchy Group Monoid Field Integral_domain Ring.
From Crypto Require Import PolyRoots.
From Crypto Require Import Counting Card LogDer Mle Sumcheck SumcheckSound ZeroTest DecSound MixAgree.
Import ListNotations.

Section DecAgree.

  Context
    {F : Type} {zero one : F} {add mul sub : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  Variable dts : list (list F -> F).
  Variables stab etab : list F -> F.
  Variable phiR : list F.
  Variables VD VK : @ThT F -> F.
  Variables GGG GGG' : @ThT F -> F.
  Variables stratG zsG stratG' zsG' : @ThT F -> list F * list F -> list F -> list F.
  Variables GGT GGT' : @P2 F -> F.
  Variables stratT zsT stratT' zsT' : @P2 F -> list F * list F -> list F -> list F.

  Variable w : @WD F.
  Local Abbreviation wTh := (@wTh F w).
  Local Abbreviation wcG := (@wcG F w).
  Local Abbreviation wrG := (@wrG F w).
  Local Abbreviation wcT := (@wcT F w).
  Local Abbreviation wrT := (@wrT F w).

  Hypothesis HGG : GGG wTh = GGG' wTh.
  Hypothesis HGT : GGT (fst w) = GGT' (fst w).
  Hypothesis HsG : forall k, (k < length wrG)%nat -> stratG wTh wcG (firstn k wrG) = stratG' wTh wcG (firstn k wrG).
  Hypothesis HsT : forall k, (k < length wrT)%nat -> stratT (fst w) wcT (firstn k wrT) = stratT' (fst w) wcT (firstn k wrT).
  Hypothesis HzG : zsG wTh wcG wrG = zsG' wTh wcG wrG.
  Hypothesis HzT : zsT (fst w) wcT wrT = zsT' (fst w) wcT wrT.

  Lemma runG_agree :
    @runG F zero one add mul Fdec dts GGG stratG w = @runG F zero one add mul Fdec dts GGG' stratG' w.
  Proof.
    unfold DecSound.runG, ZeroTest.claimZ. rewrite HGG.
    apply (sc_run_ext (Fdec := Fdec)). intros k hk. cbn [app]. exact (HsG k hk).
  Qed.

  Lemma runT_agree :
    @runT F zero one add mul Fdec stab etab GGT stratT w = @runT F zero one add mul Fdec stab etab GGT' stratT' w.
  Proof.
    unfold DecSound.runT, ZeroTest.claimZ. rewrite HGT.
    apply (sc_run_ext (Fdec := Fdec)). intros k hk. cbn [app]. exact (HsT k hk).
  Qed.

  Theorem PreAccD_agree :
    @PreAccD F zero one add mul Fdec dts stab etab GGG stratG zsG GGT stratT zsT w
    <-> @PreAccD F zero one add mul Fdec dts stab etab GGG' stratG' zsG' GGT' stratT' zsT' w.
  Proof.
    unfold DecSound.PreAccD, DecSound.LenD, DecSound.zG, DecSound.zT.
    rewrite runG_agree, runT_agree, HzG, HzT. tauto.
  Qed.

  Theorem valsD_agree :
    @valsD F zero one add mul sub opp inv Fdec dts stab etab phiR GGG stratG zsG GGT stratT zsT VD VK w
    = @valsD F zero one add mul sub opp inv Fdec dts stab etab phiR GGG' stratG' zsG' GGT' stratT' zsT' VD VK w.
  Proof.
    unfold DecSound.valsD, DecSound.fGv, DecSound.fTv, DecSound.zG, DecSound.zT.
    rewrite runG_agree, runT_agree, HzG, HzT. reflexivity.
  Qed.

End DecAgree.
