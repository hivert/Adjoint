(* Copyright (C) 2024-2026 Florent Hivert, license: LGPL-3-or-later *)
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import choice fintype finfun bigop monoid.
From mathcomp Require Import ssralg ssrint.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.


HB.mixin Record Monoid_hasCommutativeMul M of Monoid M := {
  mulmC : commutative (@mul M)
}.
#[short(type="comMonoidType")]
HB.structure Definition ComMonoid :=
  {M of Monoid M & Monoid_hasCommutativeMul M}.

HB.factory Record isComMonoid V & Choice V := {
  one : V;
  mul : V -> V -> V;
  mulmA : associative mul;
  mulmC : commutative mul;
  mul1m : left_id one mul;
}.
HB.builders Context V of isComMonoid V.
Let mulm1_fromC : right_id one mul.
Proof. by move=> x; rewrite mulmC mul1m. Qed.
HB.instance Definition _ := isMonoid.Build V mulmA mul1m mulm1_fromC.
HB.instance Definition _ := Monoid_hasCommutativeMul.Build V mulmC.
HB.end.


Record multMon (R : pzSemiRingType) := MkMultMon { multmonval : R }.
Coercion to_multMon (R : pzSemiRingType) (x : R) := MkMultMon x.
Lemma to_multMonK R : cancel (@MkMultMon R) (@multmonval R).
Proof. by []. Qed.
HB.instance Definition _ R := [isNew of multMon R for @multmonval R].
HB.instance Definition _ R := [Choice of multMon R by <:].


Module Monoid_of_SemiRing.

Section CanonicalSR.

Variable R : pzSemiRingType.
Implicit Type (x y : multMon R).

Let one : multMon R := (1%R : R).
Let mul x y : multMon R := (\val x * \val y : R)%R.
Fact mulmA : associative mul.
Proof. move=> x y z; apply val_inj; exact: GRing.mulrA. Qed.
Fact mul1m : left_id one mul.
Proof. move=> x; apply val_inj; exact: GRing.mul1r. Qed.
Fact mulm1 : right_id one mul.
Proof. move=> x; apply val_inj; exact: GRing.mulr1. Qed.
#[export]
HB.instance Definition _ := isMonoid.Build (multMon R) mulmA mul1m mulm1.

End CanonicalSR.

Section CanonicalCSR.

Variable R : comPzSemiRingType.
Implicit Type (x y : multMon R).

Fact mulmC : commutative (@mul (multMon R)).
Proof. move=> x y; apply val_inj; exact: GRing.mulrC. Qed.
#[export]
HB.instance Definition _ :=
  Monoid_hasCommutativeMul.Build (multMon R) mulmC.

End CanonicalCSR.

Module Exports.
HB.reexport Monoid_of_SemiRing.
Abbreviation multMon R := (multMon R).

Section Theory.

Variable R : pzSemiRingType.
Implicit Type (x y : multMon R).

Lemma monE : (1%R : multMon R) = (1%R : R). Proof. by []. Qed.
Lemma monME x y : (x * y)%g = (\val x * \val y)%R. Proof. by []. Qed.
Lemma tomonE (x : R) : (to_multMon x) = x. Proof. by []. Qed.

End Theory.
End Exports.
End Monoid_of_SemiRing.
HB.export Monoid_of_SemiRing.Exports.


Section Functoriality.

Variable (R S : pzSemiRingType) (f : {rmorphism R -> S}).

Definition multMon_mor (r : multMon R) : multMon S := to_multMon (f (val r)).
Fact multMon_mor_monoid_morphism : monoid_morphism multMon_mor.
Proof.
rewrite /multMon_mor; split; first by rewrite GRing.rmorph1.
by move=> x y; rewrite !monME GRing.rmorphM.
Qed.
HB.instance Definition _ :=
  isUMagmaMorphism.Build (multMon R) (multMon S)
    multMon_mor multMon_mor_monoid_morphism.

End Functoriality.
