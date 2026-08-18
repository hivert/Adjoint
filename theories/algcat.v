(** * Cat.algcat : Algebraic Categories *)
(******************************************************************************)
(*    Copyright (C) 2019-2026 Florent Hivert <florent.hivert@lisn.fr>         *)
(*                                                                            *)
(*    This program is free software; you can redistribute it and/or           *)
(*    modify it under the terms of the GNU Lesser General Public              *)
(*    License as published by the Free Software Foundation; either            *)
(*    version 3 of the License, or (at your option) any later version.        *)
(*                                                                            *)
(*    This code is distributed in the hope that it will be useful,            *)
(*    but WITHOUT ANY WARRANTY; without even the implied warranty of          *)
(*    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU       *)
(*    General Public License for more details.                                *)
(*                                                                            *)
(*    The full text of the LGPL is available at:                              *)
(*                                                                            *)
(*                  http://www.gnu.org/licenses/                              *)
(******************************************************************************)
(** #
<script src="https://polyfill.io/v3/polyfill.min.js?features=es6"></script>
<script id="MathJax-script" async src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"></script>
 # *)
(** * Algebraic categories

We define the following categories:

- Sets         == the category of Sets (modeled by choiceType in MC)
                  There is a coercion {hom[Sets] a -> b} >-> (a -> b)
- NModules     == the category of N-modules. There is a coercion
                  {hom[NModules] a -> b} >-> {additive a -> b}
- ZModules     == the category of Z-modules. There is a coercion
                  {hom[ZModules] a -> b} >-> {additive a -> b}
- Monoids      == the category of multiplicative monoids.
                  There is a coercion
                  {hom[Monoids] a -> b} >-> {mmorphism a -> b}
- ComMonoids   == the category of commutative multiplicative monoids.
                  There is a coercion
                  {hom[ComMonoids] a -> b} >-> {mmorphism a -> b}
- SemiRings    == the category of non-zero semi-rings. There is a coercion
                  {hom[SemiRings] a -> b} >-> {rmorphism a -> b}
- Rings        == the category of non-zero rings. There is a coercion
                  {hom[Rings] a -> b} >-> {rmorphism a -> b}
- ComSemiRings == the category of non-zero commutative semi-rings.
                  There is a coercion
                  {hom[ComSemiRings] a -> b} >-> {rmorphism a -> b}
- ComRings     == the category of non-zero commutative rings.
                  There is a coercion
                  {hom[ComRings] a -> b} >-> {rmorphism a -> b}
- LModules R   == the category of left R-module where R : nzRingType
                  There is a coercion
                  {hom[LModules R] a -> b} >-> {linear a -> b}
- LAlgebras R  == the category of left R-algebra where R : nzRingType
                  There is a coercion
                  {hom[LAlgebras R] a -> b} >-> {lrmorphism a -> b}
- Algebras R   == the category of R-algebra where R : nzRingType
                  There is a coercion
                  {hom[Algebras R] a -> b} >-> {lrmorphism a -> b}
- ComAlgebras R == the category of commutative R-algebra where R : nzRingType
                  There is a coercion
                  {hom[ComAlgebras R] a -> b} >-> {lrmorphism a -> b}

We define the following forgetful functors, we use following the consistent
naming scheme: forget_CatSource_to_CatTarget for example
forget_NModules_to_Sets. Moreover in the following R is a nzRingType.

- NModules -> Sets
- ZModules -> Sets
- ZModules -> NModules
- Monoids -> Sets
- ComMonoids -> Sets
- ComMonoids -> Monoids
- SemiRings -> Sets
- SemiRings -> NModules
- Rings -> Sets
- Rings -> ZModules
- Rings -> SemiRings
- ComSemiRings -> Sets
- ComSemiRings -> SemiRings
- ComRings -> Sets
- ComRings -> ComSemiRings
- ComRings -> Rings
- LModules R -> Sets
- LModules R -> ZModules
- LAlgebras R -> Sets
- LAlgebras R -> Rings
- LAlgebras R -> LModules R
- Algebras R -> Sets
- Algebras R -> Monoids
- Algebras R -> LAlgebras R
- ComAlgebras R -> Sets
- ComAlgebras R -> ComRings
- ComAlgebras R -> ComMonoids
- ComAlgebras R -> Algebras R

Adjunction of functors:

- FreeNModule  == the left adjoint functor of forget_NModules_to_Sets
                  as witnessed by adjoint_FreeNModule_forget_to_Sets.
  {freenmod A} == the image of A by FreeNModule
  univmap_FreeNModule f == for any function f in {hom[Sets] A -> M}
                  the universal morphism in {hom[NModules] {freenmod A} -> M}

- FreeMonoid   == the left adjoint functor of forget_Monoids_to_Sets as
                  witnessed by adjoint_FreeMonoid_forget_to_Sets.
  {freemon A}  == the image of A by FreeMonoid.
  univmap_FreeMonoid f == for any function f in {hom[Sets] A -> M}
                  the universal morphism in {hom[Monoids] {freemon A} -> M}

- FreeComMonoid == the left adjoint functor of forget_ComMonoids_to_Sets
                  as witnessed by adjoint_FreeComMonoid_forget_to_Sets.
  {freecmon A} == the image of A by FreeComMonoid
  univmap_FreeComMonoid f == for any function f in {hom[Sets] A -> M}
                  the universal morphism in
                  {hom[ComMonoids] {freecmon A} -> M}

- FreeLModule R == (R in Rings), the left adjoint functor of
                  forget_LModules_to_Sets as witnessed by
                  adjoint_FreeLModule_forget_to_Sets R
  {freelmod R[A]} == the image of A by FreeLmodule R
  univmap_FreeLModule R f == for any function f in {hom[Sets] A -> M}
                  where M : LModules R the universal morphism in
                  {hom[LModules R] {freelmod R[A]} -> M}
  homRing_FreeLModule A f == the functorial map from {freemod R[A]} to
                  {freemod S[A]} where A : Sets and f : {rmorphism R -> S}

- MonoidAlgebra R == (R in ComRings), the left adjoint functor of
                  forget_Algebras_to_Monoids as witnessed by
                  adjoint_MonoidAlgebra_forget_to_Monoids R
  {monalg R[A]} == the image of A by MonoidAlgebra R
  univmap_MonoidAlgebra A f == for any morphism in {hom[Monoids] M -> A}
                  where A : Algebras R the universal morphism in
                  {hom[Algebra R] {monalg R[A]} -> M}
  homRing_MonoidAlgebra A f == where A : Monoids and f : {rmorphism R -> S}
                  the functorial map from {monalg R[A]} to {monalg S[A]}

- FreeAlgebra R == (R in ComRings), the left adjoint functor of
                  forget_Algebras_to_Sets as witnessed by
                  adjoint_FreeAlgebra_forget_to_Sets R
  {freealg R[A]} == the image of A by FreeAlgebra R
  univmap_FreeAlgebra R f == for any function f in {hom[Sets] E -> A}
                  the universal morphism in
                  {hom[Algebra R] {freealg R[E]} -> A}
  homRing_FreeAlgebra E f == where E : Sets and f : {rmorphism R -> S}
                  the functorial map from {freealg R[E]} to {freealg S[E]}

- ComMonoidAlgebra R == (R in ComRings), the left adjoint functor of
                  forget_ComAlgebras_to_ComMonoids as witnessed by
                  adjoint_ComMonoidAlgebra_forget_to_ComMonoids R
  {monalg R[M]} == the image of M by ComMonoidAlgebra R -- when M is a
                  commutative monoid, automatically a commutative algebra
  univmap_ComMonoidAlgebra R f == for any morphism f in
                  {hom[ComMonoids] M -> forget_ComAlgebras_to_ComMonoids A}
                  the universal morphism in
                  {hom[ComAlgebra R] {monalg R[M]} -> A}
  homRing_ComMonoidAlgebra M f == where M : ComMonoids and f : {rmorphism R -> S}
                  the functorial map from {monalg R[M]} to {monalg S[M]}

- FreeComAlgebra R == (R in ComRings), the left adjoint functor of
                  forget_Algebras_to_Sets as witnessed by
                  adjoint_FreeComAlgebra_forget_to_Sets R
  {freecalg R[A]} == the image of A by FreeComAlgebra R
  univmap_FreeComAlgebra R f == for any function f in {hom[Sets] E -> A}
                  where A : ComAlgebras R the universal morphism in
                  {hom[Algebra R] {freecalg R[E]} -> A}
  homRing_FreeComAlgebra A f == where E : Sets and f : {rmorphism R -> S}
                  the functorial map from {freecalg R[E]} to {freecalg S[E]}


Equivalence of categories:

The categories ComMonoids and NModules are adjoint equivalent through
the functors NModule_of_ComMonoid and ComMonoid_of_NModule as witnessed by
equivalence_ComMonoids_NModules with the adjunctions
adjoint_ComMonoid_NModule and adjoint_NModule_ComMonoid.

- cmon_of_nmod x == the image in ComMonoid_of_NModule M of an element x
                   of a N-module M
- cmon_of_nmod_inv y == the preimage in M of an element y of
                   ComMonoid_of_NModule M
- nmod_of_cmon x == the image in NModule_of_ComMonoid M of an element x
                   of a commmutative monoid M
- nmod_of_cmon_inv x == the preimage in M of an element y of
                   NModule_of_ComMonoid M

Finaly the following useful notion are defined:

- setHom f      == the Sets morphism associated to the function f.
- [fmon x]      == the image of x : T in the free monoid {freemon T}
- [ma / x |-> v] == the element of {monalg R[M]} whose support is x with
                  coefficient c
*)
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice.
From mathcomp Require Import ssrnat seq bigop.
From mathcomp Require Import monoid ssralg ssrint finmap multiset.

Require Import category msetcompl algcompl.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set SsrOldRewriteGoalsOrder.  (* change to Unset and remove the line when requiring MathComp >= 2.6 *)

Import GRing.Theory.


(* Help to rewrite with compositions *)
#[local] Lemma compapp A B C (f : A -> B) (g : B -> C) (a : A) :
  (g \o f) a = g (f a). Proof. by []. Qed.

Local Open Scope category_scope.

(* Sets *****************************************************************)

HB.instance Definition _ :=
  isCategory.Build choiceType (fun T : choiceType => T)
    (fun _ _ _ => True) (fun => I) (fun _ _ _ _ _ _ _ => I).
Definition Sets : category := choiceType.
HB.instance Definition _ (a b : Sets) (f : a -> b)
  := isHom.Build Sets a b (f : el a -> el b) I.

Definition setHom (a b : Sets) (f : a -> b) : {hom[Sets] a -> b} := f.

(* N-Modules ************************************************************)

Definition idfun_is_nmod_morphism := GRing.idfun_is_nmod_morphism.
Fact comp_is_nmod_morphism (a b c : nmodType) (f : a -> b) (g : b -> c) :
  nmod_morphism f -> nmod_morphism g -> nmod_morphism (g \o f).
Proof. by move=> fM gM; split => [|x y]; rewrite /= fM gM. Qed.
HB.instance Definition _ :=
  isCategory.Build nmodType (fun T : nmodType => T)
    nmod_morphism idfun_is_nmod_morphism comp_is_nmod_morphism.
Definition NModules : category := nmodType.
#[warning="-uniform-inheritance"]
Coercion additive_of_Nmod a b (f : {hom[NModules] a -> b}) :
  {additive a -> b} :=
  HB.pack (Hom.sort f) (GRing.isNmodMorphism.Build _ _ _ (isHom_inhom f)).
Lemma additive_of_NmodE a b (f : {hom[NModules] a -> b}) :
  @additive_of_Nmod a b f = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetNModules_to_Sets.

Section Morphism.
Variable (a b : NModules) (f : {hom[NModules] a -> b}).
Definition forget (T : NModules) : Sets := T.
Definition forget_mor : {hom[Sets] a -> b} := setHom f.
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build NModules Sets forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor NModules -> Sets} := forget.

End ForgetNModules_to_Sets.

Abbreviation forget_NModules_to_Sets := ForgetNModules_to_Sets.functor.
Lemma forget_NModules_to_SetsE a b (f : {hom[NModules] a -> b}) :
  forget_NModules_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.


(* Z-Modules ************************************************************)

(* Full subcategory of N-module *)
HB.instance Definition _ :=
  isCategory.Build zmodType (fun T : zmodType => T)
    (@inhom NModules) (@idfun_inhom NModules) (@funcomp_inhom NModules).
Definition ZModules : category := zmodType.

#[warning="-uniform-inheritance"]
Coercion additive_of_Zmod a b (f : {hom[ZModules] a -> b}) : {additive a -> b} :=
  HB.pack (Hom.sort f) (GRing.isNmodMorphism.Build _ _ f (isHom_inhom f)).
Lemma additive_of_ZmodE a b (f : {hom[ZModules] a -> b}) :
  [the {additive _ -> _} of @additive_of_Zmod a b f] = f :> (_ -> _).
Proof. by []. Qed.


Module ForgetZModules_to_NModules.

Section Morphism.
Variable (a b : ZModules) (f : {hom[ZModules] a -> b}).
Definition forget (T : ZModules) : NModules := T.
Definition forget_mor : (a : NModules) -> (b : NModules) := f.
HB.instance Definition _ := @isHom.Build NModules a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build ZModules NModules forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor ZModules -> NModules} := forget.

End ForgetZModules_to_NModules.

Abbreviation forget_ZModules_to_NModules := ForgetZModules_to_NModules.functor.
Lemma forget_ZModules_to_NModulesE a b (f : {hom[ZModules] a -> b}) :
  forget_ZModules_to_NModules # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_ZModules_to_Sets :=
  forget_NModules_to_Sets \O forget_ZModules_to_NModules.
Lemma forget_ZModules_to_SetsE a b (f : {hom[ZModules] a -> b}) :
  forget_ZModules_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.


(* SemiRings ************************************************************)

Definition semiring_morph (a b : nzSemiRingType) (f : a -> b) : Prop :=
  nmod_morphism f * monoid_morphism f.
Fact idfun_is_semiring_morph (a : nzSemiRingType) :
  semiring_morph (idfun : a -> a).
Proof. by []. Qed.
Fact comp_is_semiring_morph (a b c : nzSemiRingType) (f : a -> b) (g : b -> c) :
  semiring_morph f -> semiring_morph g -> semiring_morph (g \o f).
Proof.
move=> [fA fM] [gA gM]; split; first exact: comp_is_nmod_morphism.
by split => [|x y] /=; rewrite fM gM.
Qed.
HB.instance Definition _ :=
  isCategory.Build nzSemiRingType (fun T : nzSemiRingType => T)
    semiring_morph idfun_is_semiring_morph comp_is_semiring_morph.
Definition SemiRings : category := nzSemiRingType.

#[warning="-uniform-inheritance"]
Coercion rmorph_of_SRing a b (f : {hom[SemiRings] a -> b}) : {rmorphism a -> b} :=
  HB.pack (Hom.sort f)
    (GRing.isNmodMorphism.Build _ _ _ (fst (isHom_inhom f)))
    (GRing.isMonoidMorphism.Build _ _ _ (snd (isHom_inhom f))).
Lemma rmorph_of_SRingE a b (f : {hom[SemiRings] a -> b}) :
  [the {rmorphism a -> b} of @rmorph_of_SRing a b f] = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetSemiRings_to_NModules.

Section Morphism.
Variable (a b : SemiRings) (f : {hom[SemiRings] a -> b}).
Definition forget (T : SemiRings) : NModules := T.
Definition forget_mor : (a : NModules) -> (b : NModules) := f.
HB.instance Definition _ :=
  @isHom.Build NModules a b forget_mor (fst (isHom_inhom f)).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build SemiRings NModules forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor SemiRings -> NModules} := forget.

End ForgetSemiRings_to_NModules.

Abbreviation forget_SemiRings_to_NModules :=
  ForgetSemiRings_to_NModules.functor.
Lemma forget_SemiRings_to_NModulesE a b (f : {hom[SemiRings] a -> b}) :
  forget_SemiRings_to_NModules # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_SemiRings_to_Sets :=
  forget_NModules_to_Sets \O forget_SemiRings_to_NModules.
Lemma forget_SemiRings_to_SetsE a b (f : {hom[SemiRings] a -> b}) :
  forget_SemiRings_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.


(* Rings **********************************************************)

(** Full subcategory of SemiRing *)
HB.instance Definition _ :=
  isCategory.Build nzRingType (fun T : nzRingType => T)
    (@inhom SemiRings) (@idfun_inhom SemiRings) (@funcomp_inhom SemiRings).
Definition Rings : category := nzRingType.
#[warning="-uniform-inheritance"]
Coercion rmorph_of_Ring a b (f : {hom[Rings] a -> b}) : {rmorphism a -> b} :=
  HB.pack (Hom.sort f)
    (GRing.isNmodMorphism.Build _ _ _ (fst (isHom_inhom f)))
    (GRing.isMonoidMorphism.Build _ _ _ (snd (isHom_inhom f))).
Lemma rmorph_of_RingE a b (f : {hom[Rings] a -> b}) :
  [the {rmorphism a -> b} of @rmorph_of_Ring a b f] = f :> (_ -> _).
Proof. by []. Qed.


Module ForgetRings_to_SemiRings.

Section Morphism.
Variable (a b : Rings) (f : {hom[Rings] a -> b}).
Definition forget (T : Rings) : SemiRings := T.
Definition forget_mor : (a : SemiRings) -> (b : SemiRings) := f.
HB.instance Definition _ :=
  @isHom.Build SemiRings a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build Rings SemiRings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor Rings -> SemiRings} := forget.

End ForgetRings_to_SemiRings.

Abbreviation forget_Rings_to_SemiRings := ForgetRings_to_SemiRings.functor.
Lemma forget_Rings_to_SemiRingsE a b (f : {hom[Rings] a -> b}) :
  forget_Rings_to_SemiRings # f = f :> (_ -> _).
Proof. by []. Qed.


Module ForgetRings_to_ZModules.

Section Morphism.
Variable (a b : Rings) (f : {hom[Rings] a -> b}).
Definition forget (T : Rings) : ZModules := T.
Definition forget_mor : (a : ZModules) -> (b : ZModules) := f.
HB.instance Definition _ :=
  @isHom.Build ZModules a b forget_mor (fst (isHom_inhom f)).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build Rings ZModules forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor Rings -> ZModules} := forget.

End ForgetRings_to_ZModules.

Abbreviation forget_Rings_to_ZModules := ForgetRings_to_ZModules.functor.
Lemma forget_Rings_to_ZModulesE a b (f : {hom[Rings] a -> b}) :
  forget_Rings_to_ZModules # f = f :> (_ -> _).
Proof. by []. Qed.

Definition forget_Rings_to_Sets :=
  forget_ZModules_to_Sets \O forget_Rings_to_ZModules.
Lemma forget_Rings_to_SetsE a b (f : {hom[Rings] a -> b}) :
  forget_Rings_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.
Lemma unicity_forget_Rings_to_Sets :
  forget_SemiRings_to_Sets \O forget_Rings_to_SemiRings =#=
    forget_Rings_to_Sets.
Proof. exact: (functor_ext (eq := fun=> _)). Qed.


(* ComSemiRings **********************************************************)

(** Full subcategory of SemiRings *)
HB.instance Definition _ :=
  isCategory.Build comNzSemiRingType (fun T : comNzSemiRingType => T)
    (@inhom SemiRings) (@idfun_inhom SemiRings) (@funcomp_inhom SemiRings).
Definition ComSemiRings : category := comNzSemiRingType.

Module ForgetComSemiRings_to_SemiRings.

Section Morphism.
Variable (a b : ComSemiRings) (f : {hom[ComSemiRings] a -> b}).
Definition forget (T : ComSemiRings) : SemiRings := T.
Definition forget_mor : (a : SemiRings) -> (b : SemiRings) := f.
HB.instance Definition _ :=
  @isHom.Build SemiRings a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build ComSemiRings SemiRings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor ComSemiRings -> SemiRings} := forget.

End ForgetComSemiRings_to_SemiRings.

Abbreviation forget_ComSemiRings_to_SemiRings :=
  ForgetComSemiRings_to_SemiRings.functor.
Lemma forget_ComSemiRings_to_SemiRingsE a b (f : {hom[ComSemiRings] a -> b}) :
  forget_ComSemiRings_to_SemiRings # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_ComSemiRings_to_Sets :=
  forget_SemiRings_to_Sets \O forget_ComSemiRings_to_SemiRings.
Lemma forget_ComSemiRings_to_SetsE a b (f : {hom[ComSemiRings] a -> b}) :
  forget_ComSemiRings_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.

#[warning="-uniform-inheritance"]
Coercion rmorph_of_ComSemiRing a b (f : {hom[ComSemiRings] a -> b}) :
  {rmorphism a -> b} := forget_ComSemiRings_to_SemiRings # f.
Lemma rmorph_of_ComSemiRingE a b (f : {hom[ComSemiRings] a -> b}) :
  [the {rmorphism a -> b} of rmorph_of_ComSemiRing f] = f :> (_ -> _).
Proof. by []. Qed.

(* Q : Should there be a coercion
   {hom[ComSemiRings] a -> b} -> {hom[SemiRings] a -> b} *)


(* ComRings **********************************************************)

(** Full subcategory of Rings *)
HB.instance Definition _ :=
  isCategory.Build comNzRingType (fun T : comNzRingType => T)
    (@inhom Rings) (@idfun_inhom Rings) (@funcomp_inhom Rings).
Definition ComRings : category := comNzRingType.

Module ForgetComRings_to_Rings.

Section Morphism.
Variable (a b : ComRings) (f : {hom[ComRings] a -> b}).
Definition forget (T : ComRings) : Rings := T.
Definition forget_mor : (a : Rings) -> (b : Rings) := f.
HB.instance Definition _ := @isHom.Build Rings a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build ComRings Rings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor ComRings -> Rings} := forget.

End ForgetComRings_to_Rings.

Abbreviation forget_ComRings_to_Rings := ForgetComRings_to_Rings.functor.
Lemma forget_ComRings_to_RingsE a b (f : {hom[ComRings] a -> b}) :
  forget_ComRings_to_Rings # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_ComRings_to_Sets :=
  forget_Rings_to_Sets \O forget_ComRings_to_Rings.
Lemma forget_ComRings_to_SetsE a b (f : {hom[ComRings] a -> b}) :
  forget_ComRings_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.

#[warning="-uniform-inheritance"]
Coercion rmorph_of_ComRing a b (f : {hom[ComRings] a -> b}) :
  {rmorphism a -> b} := rmorph_of_Ring (forget_ComRings_to_Rings # f).
Lemma rmorph_of_ComRingE a b (f : {hom[ComRings] a -> b}) :
  [the {rmorphism a -> b} of @rmorph_of_ComRing a b f] = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetComRings_to_ComSemiRings.

Section Morphism.
Variable (a b : ComRings) (f : {hom[ComRings] a -> b}).
Definition forget (T : ComRings) : ComSemiRings := T.
Definition forget_mor : (a : ComSemiRings) -> (b : ComSemiRings) := f.
HB.instance Definition _ :=
  @isHom.Build ComSemiRings a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build ComRings ComSemiRings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor ComRings -> ComSemiRings} := forget.

End ForgetComRings_to_ComSemiRings.

Abbreviation forget_ComRings_to_ComSemiRings :=
  ForgetComRings_to_ComSemiRings.functor.
Lemma forget_ComRings_to_ComSemiRingsE a b (f : {hom[ComRings] a -> b}) :
  forget_ComRings_to_ComSemiRings # f = f :> (_ -> _).
Proof. by []. Qed.

Lemma unicity_ForgetComRings_to_Sets :
  forget_ComSemiRings_to_Sets \O forget_ComRings_to_ComSemiRings
    =#= forget_ComRings_to_Sets.
Proof. exact: (functor_ext (eq := fun=> _)). Qed.


(* L-Modules **********************************************************)

Section LModules.
Variable (R : nzRingType).
Fact idfun_is_linear (a : lmodType R) :
  linear (idfun : a -> a).
Proof. by []. Qed.
Fact comp_is_linear (a b c : lmodType R) (f : a -> b) (g : b -> c) :
  linear f -> linear g -> linear (g \o f).
Proof. by move=> fM gM n x y /=; rewrite fM gM. Qed.
HB.instance Definition _ :=
  isCategory.Build (lmodType R) (fun T : lmodType R => T)
    (fun a b (f : a -> b) => linear f) idfun_is_linear comp_is_linear.
End LModules.
Definition LModules (R : nzRingType) : category := lmodType R.
#[warning="-uniform-inheritance"]
Coercion linear_of_Lmod R a b (f : {hom[LModules R] a -> b}) : {linear a -> b} :=
  HB.pack (Hom.sort f) (GRing.isLinear.Build _ _ _ _ _ (isHom_inhom f)).
Lemma linear_of_LmodE R a b (f : {hom[LModules R] a -> b}) :
  [the {linear a -> b} of @linear_of_Lmod R a b f] = f :> (_ -> _).
Proof. by []. Qed.

Fact LModules_mor_is_nmod_morphism R a b (f : {hom[LModules R] a -> b}) :
  nmod_morphism f.
Proof.
rewrite -linear_of_LmodE; split => [| x y]; first by rewrite raddf0.
by rewrite raddfD.
Qed.

Module ForgetLModules_to_ZModules.

Section BaseRing.
Variable R : nzRingType.

Section Morphism.
Variables (a b : LModules R) (f : {hom[LModules R] a -> b}).
Definition forget (T : LModules R) : ZModules := T.
Definition forget_mor : (a : ZModules) -> (b : ZModules) := f.
HB.instance Definition _ :=
  @isHom.Build ZModules a b forget_mor (LModules_mor_is_nmod_morphism f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (LModules R) ZModules forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor LModules R -> ZModules} := @forget R.

End ForgetLModules_to_ZModules.

Abbreviation forget_LModules_to_ZModules := ForgetLModules_to_ZModules.functor.
Lemma forget_LModules_to_ZModulesE R a b (f : {hom[LModules R] a -> b}) :
  forget_LModules_to_ZModules R # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_LModules_to_Sets R :=
  forget_ZModules_to_Sets \O forget_LModules_to_ZModules R.
Lemma forget_LModules_to_SetsE R a b (f : {hom[LModules R] a -> b}) :
  forget_LModules_to_Sets R # f = f :> (_ -> _).
Proof. by []. Qed.


(* L-algebras ************************************************************)
Section LAlgebras.

Variable (R : nzRingType).
Definition lalg_morphism (a b : nzLalgType R) (f : a -> b) : Prop:=
  linear f * monoid_morphism f.
Fact idfun_is_lalg_morphism (a : nzLalgType R) :
  lalg_morphism (idfun : a -> a).
Proof. by []. Qed.
Fact comp_is_lalg_morphism (a b c : nzLalgType R) (f : a -> b) (g : b -> c) :
  lalg_morphism f -> lalg_morphism g -> lalg_morphism (g \o f).
Proof.
move=> [fA fM] [gA gM]; split; first exact: comp_is_linear.
by split => [|x y] /=; rewrite fM gM.
Qed.
HB.instance Definition _ :=
  isCategory.Build (nzLalgType R) (fun T : nzLalgType R => T)
    (fun a b (f : a -> b) => lalg_morphism f)
    idfun_is_lalg_morphism comp_is_lalg_morphism.
End LAlgebras.
Definition LAlgebras (R : nzRingType) : category := nzLalgType R.
#[warning="-uniform-inheritance"]
Coercion lrmorphism_of_LAlgebras R a b (f : {hom[LAlgebras R] a -> b}) :
  {lrmorphism a -> b} := HB.pack (Hom.sort f)
     (GRing.isLinear.Build _ _ _ _ _ (fst (isHom_inhom f)))
     (GRing.isMonoidMorphism.Build _ _ _ (snd (isHom_inhom f))).
Lemma lrmorphism_of_LAlgebrasE R a b (f : {hom[LAlgebras R] a -> b}) :
  [the {lrmorphism a -> b} of @lrmorphism_of_LAlgebras R a b f] = f :> (_ -> _).
Proof. by []. Qed.
Fact LAlgebras_mor_rmorphism R a b (f : {hom[LAlgebras R] a -> b}) :
  semiring_morph f.
Proof.
split; last by case: f => [/= f [[[fL FM]]]].
rewrite -lrmorphism_of_LAlgebrasE; split => [| x y]; first by rewrite raddf0.
by rewrite raddfD.
Qed.

Module ForgetLAlgebras_to_LModules.

Section BaseRing.
Variable R : nzRingType.

Section Morphism.
Variables (a b : LAlgebras R) (f : {hom[LAlgebras R] a -> b}).
Definition forget (T : LAlgebras R) : LModules R := T.
Definition forget_mor : (a : LModules R) -> (b : LModules R) := f.
HB.instance Definition _ :=
  @isHom.Build (LModules R) a b forget_mor (fst (isHom_inhom f)).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (LAlgebras R) (LModules R) forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor LAlgebras R -> LModules R} := @forget R.

End ForgetLAlgebras_to_LModules.

Abbreviation forget_LAlgebras_to_LModules :=
  ForgetLAlgebras_to_LModules.functor.
Lemma forget_LAlgebras_to_LModulesE R a b (f : {hom[LAlgebras R] a -> b}) :
  forget_LAlgebras_to_LModules R # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_LAlgebras_to_Sets R :=
  forget_LModules_to_Sets R \O forget_LAlgebras_to_LModules R.
Lemma forget_LAlgebras_to_SetsE R a b (f : {hom[LAlgebras R] a -> b}) :
  forget_LAlgebras_to_Sets R # f = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetLAlgebras_to_Rings.

Section BaseRing.
Variable R : nzRingType.

Section Morphism.
Variables (a b : LAlgebras R) (f : {hom[LAlgebras R] a -> b}).
Definition forget (T : LAlgebras R) : Rings := T.
Definition forget_mor : (a : Rings) -> (b : Rings) := f.
HB.instance Definition _ :=
  @isHom.Build Rings a b forget_mor (LAlgebras_mor_rmorphism f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (LAlgebras R) Rings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor LAlgebras R -> Rings} := @forget R.

End ForgetLAlgebras_to_Rings.

Abbreviation forget_LAlgebras_to_Rings := ForgetLAlgebras_to_Rings.functor.
Lemma forget_LAlgebras_to_RingsE R a b (f : {hom[LAlgebras R] a -> b}) :
  forget_LAlgebras_to_Rings R # f = f :> (_ -> _).
Proof. by []. Qed.

Lemma unicity_forget_LAlgebras_to_ZModules (R : Rings) :
  forget_Rings_to_ZModules \O forget_LAlgebras_to_Rings R
    =#= forget_LModules_to_ZModules R \O forget_LAlgebras_to_LModules R.
Proof. exact: (functor_ext (eq := fun=> _)). Qed.

Lemma unicity_forget_LAlgebras_to_Sets (R : Rings) :
  forget_Rings_to_Sets \O (forget_LAlgebras_to_Rings R) =#=
    (forget_LAlgebras_to_Sets R).
Proof. exact: (functor_ext (eq := fun=> _)). Qed.


(* Algebras ************************************************************)

(** Full subcategory of LAlgebras *)
HB.instance Definition _ (R : nzRingType) :=
  isCategory.Build (nzAlgType R) (fun T : nzAlgType R => T)
    (@inhom (LAlgebras R)) (@idfun_inhom (LAlgebras R))
    (@funcomp_inhom (LAlgebras R)).
Definition Algebras (R : nzRingType) : category := nzAlgType R.

Module ForgetAlgebras_to_LAlgebras.

Section BaseRing.
Variable R : nzRingType.

Section Morphism.
Variables (a b : Algebras R) (f : {hom[Algebras R] a -> b}).
Definition forget (T : Algebras R) : LAlgebras R := T.
Definition forget_mor : (a : LAlgebras R) -> (b : LAlgebras R) := f.
HB.instance Definition _ :=
  @isHom.Build (LAlgebras R) a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (Algebras R) (LAlgebras R) forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor Algebras R -> LAlgebras R} := @forget R.

End ForgetAlgebras_to_LAlgebras.

Abbreviation forget_Algebras_to_LAlgebras :=
  ForgetAlgebras_to_LAlgebras.functor.
Lemma forget_Algebras_to_LAlgebrasE R a b (f : {hom[Algebras R] a -> b}) :
  forget_Algebras_to_LAlgebras R # f = f :> (_ -> _).
Proof. by []. Qed.
#[warning="-uniform-inheritance"]
Coercion lrmorphism_of_Algebras R a b (f : {hom[Algebras R] a -> b}) :
  {lrmorphism a -> b} := forget_Algebras_to_LAlgebras R # f.
Lemma lrmorphism_of_AlgebrasE R a b (f : {hom[Algebras R] a -> b}) :
  [the {lrmorphism a -> b} of lrmorphism_of_Algebras f] = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_Algebras_to_Sets R :=
  forget_LAlgebras_to_Sets R \O forget_Algebras_to_LAlgebras R.
Lemma forget_Algebras_to_SetsE R a b (f : {hom[Algebras R] a -> b}) :
  forget_Algebras_to_Sets R # f = f :> (_ -> _).
Proof. by []. Qed.


(* ComAlgebras *****************************************************)

HB.instance Definition _ (R : nzRingType) :=
  isCategory.Build (comNzAlgType R) (fun T : comNzAlgType R => T)
    (@inhom (Algebras R)) (@idfun_inhom (Algebras R))
    (@funcomp_inhom (Algebras R)).
Definition ComAlgebras (R : nzRingType) : category := comNzAlgType R.

Module ForgetComAlgebras_to_Algebras.

Section BaseRing.
Variable R : nzRingType.

Section Morphism.
Variables (a b : ComAlgebras R) (f : {hom[ComAlgebras R] a -> b}).
Definition forget (T : ComAlgebras R) : Algebras R := T.
Definition forget_mor : (a : Algebras R) -> (b : Algebras R) := f.
HB.instance Definition _ :=
  @isHom.Build (Algebras R) a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (ComAlgebras R) (Algebras R) forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor ComAlgebras R -> Algebras R} := @forget R.

End ForgetComAlgebras_to_Algebras.

Abbreviation forget_ComAlgebras_to_Algebras :=
  ForgetComAlgebras_to_Algebras.functor.
Lemma forget_ComAlgebras_to_AlgebrasE R a b (f : {hom[ComAlgebras R] a -> b}) :
  forget_ComAlgebras_to_Algebras R # f = f :> (_ -> _).
Proof. by []. Qed.
#[warning="-uniform-inheritance"]
Coercion lrmorphism_of_ComAlgebras R a b (f : {hom[ComAlgebras R] a -> b}) :
  {lrmorphism a -> b} :=
  lrmorphism_of_Algebras (forget_ComAlgebras_to_Algebras R # f).
Lemma lrmorphism_of_ComAlgebrasE R a b (f : {hom[ComAlgebras R] a -> b}) :
  [the {lrmorphism a -> b} of lrmorphism_of_ComAlgebras f] = f :> (_ -> _).
Proof. by []. Qed.

Definition forget_ComAlgebras_to_Sets R :=
  forget_Algebras_to_Sets R \O forget_ComAlgebras_to_Algebras R.
Lemma forget_ComAlgebras_to_SetsE R a b (f : {hom[ComAlgebras R] a -> b}) :
  forget_ComAlgebras_to_Sets R # f = f :> (_ -> _).
Proof. by []. Qed.


Module ForgetComAlgebras_to_ComRings.

Section BaseRing.
Variable R : nzRingType.

Fact ComAlgebras_mor_rmorphism a b (f : {hom[ComAlgebras R] a -> b}) :
  semiring_morph f.
Proof.
rewrite -lrmorphism_of_ComAlgebrasE.
repeat split; [exact: raddf0 | exact: raddfD | exact: rmorph1 | exact: rmorphM].
Qed.

Section Morphism.
Variables (a b : ComAlgebras R) (f : {hom[ComAlgebras R] a -> b}).
Definition forget (T : ComAlgebras R) : ComRings := T.
Definition forget_mor : (a : ComRings) -> (b : ComRings) := f.
HB.instance Definition _ :=
  @isHom.Build ComRings a b forget_mor (ComAlgebras_mor_rmorphism f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build (ComAlgebras R) ComRings forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
End BaseRing.
Definition functor R : {functor ComAlgebras R -> ComRings} := @forget R.

End ForgetComAlgebras_to_ComRings.

Abbreviation forget_ComAlgebras_to_ComRings :=
  ForgetComAlgebras_to_ComRings.functor.
Lemma forget_ComAlgebras_to_ComRingsE R a b (f : {hom[ComAlgebras R] a -> b}) :
  forget_ComAlgebras_to_ComRings R # f = f :> (_ -> _).
Proof. by []. Qed.

Lemma unicity_forget_ComAlgebras_to_Rings (R : Rings) :
  forget_ComRings_to_Rings \O forget_ComAlgebras_to_ComRings R
    =#= forget_LAlgebras_to_Rings R
    \O forget_Algebras_to_LAlgebras R \O forget_ComAlgebras_to_Algebras R.
Proof. exact: (functor_ext (eq := fun=> _)). Qed.


(* Monoid ************************************************************)

Local Abbreviation monmorphism := monoid.monoid_morphism.

Fact idfun_is_monmorphism (a : monoidType) : monmorphism (@idfun a).
Proof. by []. Qed.
Fact comp_is_monmorphism_fun (a b c : monoidType) (f : a -> b) (g : b -> c) :
  monmorphism f -> monmorphism g -> monmorphism (g \o f).
Proof. by move=> fM gM; split => [|x y]; rewrite /= fM gM. Qed.
HB.instance Definition _ :=
  isCategory.Build monoidType (fun T : monoidType => T)
    monmorphism idfun_is_monmorphism comp_is_monmorphism_fun.
Definition Monoids : category := monoidType.
#[warning="-uniform-inheritance"]
Coercion mmorphism_of_Monoids a b (f : {hom[Monoids] a -> b}) :
  UMagmaMorphism.type a b :=
  HB.pack (Hom.sort f) (isUMagmaMorphism.Build _ _ _ (isHom_inhom f)).
Lemma mmorphism_of_MonoidsE a b (f : {hom[Monoids] a -> b}) :
  [the UMagmaMorphism.type a b of @mmorphism_of_Monoids a b f] = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetMonoids_to_Sets.

Section Morphism.
Variable (a b : Monoids) (f : {hom[Monoids] a -> b}).
Definition forget (T : Monoids) : Sets := T.
Definition forget_mor : {hom[Sets] a -> b} := setHom f.
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build Monoids Sets forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor Monoids -> Sets} := forget.

End ForgetMonoids_to_Sets.

Abbreviation forget_Monoids_to_Sets := ForgetMonoids_to_Sets.functor.
Lemma forget_Monoids_to_SetsE a b (f : {hom[Monoids] a -> b}) :
  forget_Monoids_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.


Definition FreeMonoid_obj (a : Sets) := seq a.
HB.instance Definition _ (a : Sets) := Choice.on (FreeMonoid_obj a).
HB.instance Definition _ (a : Sets) :=
  isMonoid.Build (FreeMonoid_obj a) (@catA a) (@cat0s a) (@cats0 a).

Notation "{ 'freemon' T }" := (FreeMonoid_obj T)
                                (at level 0, format "{ 'freemon'  T }").
Notation "[fmon x ]" := ([:: x] : {freemon _})
                        (at level 0, format "[fmon  x ]").

Lemma freemon1 (a : Sets) : (1%g : {freemon a}) = [::] :> seq a.
Proof. by []. Qed.
Lemma freemonE (a : Sets) (x : {freemon a}) : (\prod_(i <- x) [fmon i] = x)%g.
Proof. by elim: x => [|s s0 {2}<-]; rewrite ?big_nil // big_cons [LHS]cat1s. Qed.

Section FreeMonoid.

Variables (a b c : Sets) (f : {hom[Sets] a -> b}).

Definition FreeMonoid_mor (m : {freemon a}) : {freemon b} :=
  [seq f i | i <- m].

Lemma FreeMonoid_mor1 x : FreeMonoid_mor [fmon x] = [fmon f x].
Proof. by []. Qed.
Lemma FreeMonoid_morE (s : {freemon a}) :
  FreeMonoid_mor s = (\prod_(i <- s) [fmon f i])%g.
Proof. by rewrite /FreeMonoid_mor -[LHS]freemonE big_map. Qed.
Lemma FreeMonoid_mor_monmorphism : monmorphism FreeMonoid_mor.
Proof. by rewrite /FreeMonoid_mor; split => [// | /= x y]; rewrite map_cat. Qed.

End FreeMonoid.

HB.instance Definition _ (a b : Sets) (f : {hom[Sets] a -> b}) :=
  @isHom.Build Monoids {freemon a} {freemon b}
    (FreeMonoid_mor f : [the Monoids of {freemon a}] -> {freemon b})
    (FreeMonoid_mor_monmorphism f).

Fact FreeMonoid_ext : FunctorLaws.ext FreeMonoid_mor.
Proof. by move=> /= a b f g eq y; rewrite /FreeMonoid_mor; exact: eq_map. Qed.
Fact FreeMonoid_id : FunctorLaws.id FreeMonoid_mor.
Proof. by move=> /= a x /=; rewrite /FreeMonoid_mor /= map_id. Qed.
Fact FreeMonoid_comp  : FunctorLaws.comp FreeMonoid_mor.
Proof. by move=> /= a b c f g x; rewrite /= /FreeMonoid_mor -map_comp. Qed.
Definition FreeMonoid_functor T : Monoids := {freemon T}.
HB.instance Definition _ :=
  @isFunctor.Build Sets Monoids FreeMonoid_functor
    FreeMonoid_mor FreeMonoid_ext FreeMonoid_id FreeMonoid_comp.
Definition FreeMonoid : {functor Sets -> Monoids} :=  FreeMonoid_functor.


Module FreeMonoidAdjoint.
Section Adjoint.

Definition eta : FId ~~> forget_Monoids_to_Sets \O FreeMonoid :=
  fun a => [hom fun x : a => [fmon x]].
Fact eta_natural : naturality FId (forget_Monoids_to_Sets \O FreeMonoid) eta.
Proof. by move=> /= a b h x /=; rewrite FIdf. Qed.
HB.instance Definition _ :=
  @isNatural.Build Sets Sets FId
    (forget_Monoids_to_Sets \O FreeMonoid) eta eta_natural.

Definition eps_fun T (m : (FreeMonoid \O forget_Monoids_to_Sets) T) : T :=
      \prod_(i <- (m : {freemon _})) i.
Fact eps_fun_monmorphism T : monmorphism (@eps_fun T).
Proof. by rewrite /eps_fun; split => [|s t]; rewrite ?big_nil ?big_cat. Qed.
HB.instance Definition _ T :=
  isHom.Build Monoids ((FreeMonoid \O forget_Monoids_to_Sets) T) (FId T)
    (@eps_fun T) (@eps_fun_monmorphism T).
Definition eps : FreeMonoid \O forget_Monoids_to_Sets ~~> FId := eps_fun.
Fact eps_natural : naturality (FreeMonoid \O forget_Monoids_to_Sets) FId eps.
Proof.
move=> /= a b h x /=.
rewrite -!mmorphism_of_MonoidsE [LHS]gmulf_prod /=.
by rewrite FIdf /eps_fun /= /FreeMonoid_mor big_map.
Qed.
HB.instance Definition _ :=
  @isNatural.Build Monoids Monoids
    (FreeMonoid \O forget_Monoids_to_Sets) FId eps eps_natural.

Fact triL : TriangularLaws.left eta eps.
Proof.
move=> /= a x.
rewrite -!mmorphism_of_MonoidsE /= /eps_fun /FreeMonoid_mor.
by rewrite big_map -[RHS]freemonE.
Qed.
Fact triR : TriangularLaws.right eta eps.
Proof. by move=> /= M m; rewrite /= /eps_fun big_cons big_nil mulg1. Qed.

Definition adjoint : FreeMonoid -| forget_Monoids_to_Sets
  := AdjointFunctors.mk triL triR.

End Adjoint.
End FreeMonoidAdjoint.
Abbreviation adjoint_FreeMonoid_forget_to_Sets := FreeMonoidAdjoint.adjoint.

Section UniversalProperty.

Variables (A : Sets) (M : Monoids) (f : {hom[Sets] A -> M}).

Let Adj := adjoint_FreeMonoid_forget_to_Sets.

Definition univmap_FreeMonoid := AdjointFunctors.hom_inv Adj f.

Lemma univmap_FreeMonoidP a : univmap_FreeMonoid [fmon a] = f a.
Proof. exact: (AdjointFunctors.hom_invK Adj). Qed.

Lemma univmap_FreeMonoid_uniq (g : {hom[Monoids] {freemon A} -> M}) :
  (forall a : A, g [fmon a] = f a) -> g =m= univmap_FreeMonoid.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
by move=> a; rewrite AdjointFunctors.hom_invK -{}eq.
Qed.

End UniversalProperty.


(** Commutative Monoids *********************************************)
(* Full subcategory of Monoids *)
HB.instance Definition _ :=
  isCategory.Build comMonoidType (fun T : comMonoidType => T)
    (@inhom Monoids) (@idfun_inhom Monoids) (@funcomp_inhom Monoids).
Definition ComMonoids : category := comMonoidType.
#[warning="-uniform-inheritance"]
Coercion mmorphism_of_ComMonoids a b (f : {hom[ComMonoids] a -> b}) :
  UMagmaMorphism.type a b :=
  HB.pack (Hom.sort f) (isUMagmaMorphism.Build _ _ _ (isHom_inhom f)).
Lemma mmorphism_of_ComMonoidsE a b (f : {hom[ComMonoids] a -> b}) :
  [the UMagmaMorphism.type a b of @mmorphism_of_ComMonoids a b f] = f :> (_ -> _).
Proof. by []. Qed.

Module ForgetComMonoids_to_Monoids.

Section Morphism.
Variable (a b : ComMonoids) (f : {hom[ComMonoids] a -> b}).
Definition forget (T : ComMonoids) : Monoids := T.
Definition forget_mor : (a : Monoids) -> (b : Monoids) := f.
HB.instance Definition _ :=  @isHom.Build Monoids a b forget_mor (isHom_inhom f).
End Morphism.
HB.instance Definition _ :=
  @isFunctor.Build ComMonoids Monoids forget forget_mor
    (fun _ _ _ _ => id) (fun _ => frefl _) (fun _ _ _ _ _ => frefl _).
Definition functor : {functor ComMonoids -> Monoids} := forget.

End ForgetComMonoids_to_Monoids.

Abbreviation forget_ComMonoids_to_Monoids :=
  ForgetComMonoids_to_Monoids.functor.
Lemma forget_ComMonoids_to_MonoidsE a b (f : {hom[ComMonoids] a -> b}) :
  forget_ComMonoids_to_Monoids # f = f :> (_ -> _).
Proof. by []. Qed.
Definition forget_ComMonoids_to_Sets :=
  forget_Monoids_to_Sets \O forget_ComMonoids_to_Monoids.
Lemma forget_ComMonoids_to_SetsE a b (f : {hom[ComMonoids] a -> b}) :
  forget_ComMonoids_to_Sets # f = f :> (_ -> _).
Proof. by []. Qed.


(** Equivalence ComMonoid NModule ***********************************)
Record NModule_of_ComMonoidT (M : ComMonoids) :=
  NModOfCMon { nmod_of_cmon_val : M }.
Definition nmod_of_cmon M x := @NModOfCMon M x.
Definition nmod_of_cmon_inv M x := @nmod_of_cmon_val M x.
Lemma nmod_of_cmonK M :
  cancel (@nmod_of_cmon M) (@nmod_of_cmon_inv M).
Proof. by []. Qed.
Lemma nmod_of_cmon_invK M :
  cancel (@nmod_of_cmon_inv M) (@nmod_of_cmon M).
Proof. by case. Qed.

Section Defs.

Variable M : ComMonoids.
Local Abbreviation nmodM := (NModule_of_ComMonoidT M).
HB.instance Definition _ :=
  Choice.copy nmodM (can_type (@nmod_of_cmon_invK M)).

Let zeronm := @nmod_of_cmon M 1%g.
Let addnm (x y : nmodM) :=
  nmod_of_cmon (nmod_of_cmon_inv x * nmod_of_cmon_inv y)%g.
Fact addnmA : associative addnm.
Proof. by move=> x y z; rewrite /addnm !nmod_of_cmonK mulgA. Qed.
Fact addnmC : commutative addnm.
Proof. by move=> x y; rewrite /addnm mulmC. Qed.
Fact add0nm : left_id zeronm addnm.
Proof.
move=> x.
by rewrite /addnm /zeronm nmod_of_cmonK mul1g nmod_of_cmon_invK.
Qed.
HB.instance Definition _ := GRing.isNmodule.Build nmodM addnmA addnmC add0nm.
Definition NMod_of_CMon_obj : NModules := nmodM.

Lemma nmod_of_cmon1 : nmod_of_cmon 1%g = 0%R:> nmodM.
Proof. by []. Qed.
Lemma nmod_of_cmonM :
  {morph @nmod_of_cmon M : x y / (x * y)%g >-> (x + y)%R}.
Proof. by move=> x y; rewrite /GRing.add /= /addnm !nmod_of_cmonK. Qed.
Definition nmod_of_cmon_prod :=
  big_morph _ nmod_of_cmonM nmod_of_cmon1.

End Defs.

Section Functor_on_Hom.

Variables (M N : ComMonoids) (f : {hom[ComMonoids] M -> N}).
Let nmod_of_cmon_mor : (NMod_of_CMon_obj M) -> (NMod_of_CMon_obj N) :=
  (@nmod_of_cmon N) \o f \o (@nmod_of_cmon_inv M).

Fact nmod_of_cmon_mor_nmod_morphism : nmod_morphism nmod_of_cmon_mor.
Proof.
rewrite /nmod_of_cmon_mor; split => /= [|x y /=].
  by rewrite -nmod_of_cmon1 -(mmorphism_of_ComMonoidsE f) gmulf1.
by rewrite -nmod_of_cmonM -(mmorphism_of_ComMonoidsE f) -gmulfM.
Qed.
HB.instance Definition _ :=
  isHom.Build NModules (NMod_of_CMon_obj M) (NMod_of_CMon_obj N)
    nmod_of_cmon_mor nmod_of_cmon_mor_nmod_morphism.
Definition NMod_of_CMon_mor
  : {hom[NModules] NMod_of_CMon_obj M -> NMod_of_CMon_obj N}
  := nmod_of_cmon_mor.

End Functor_on_Hom.

Fact NMod_of_CMon_ext : FunctorLaws.ext NMod_of_CMon_mor.
Proof. by move=> /= a b f g eq y; rewrite /= eq. Qed.
Fact NMod_of_CMon_id : FunctorLaws.id NMod_of_CMon_mor.
Proof. by move=> /= a x /=; rewrite /= nmod_of_cmon_invK. Qed.
Fact NMod_of_CMon_comp  : FunctorLaws.comp NMod_of_CMon_mor.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isFunctor.Build ComMonoids NModules NMod_of_CMon_obj NMod_of_CMon_mor
    NMod_of_CMon_ext NMod_of_CMon_id NMod_of_CMon_comp.

Definition NModule_of_ComMonoid : {functor ComMonoids -> NModules}
  := NMod_of_CMon_obj.

Record ComMonoid_of_NModuleT (M : NModules) :=
  CMonOfNMod { cmon_of_nmod_val : M }.
Definition cmon_of_nmod M x := @CMonOfNMod M x.
Definition cmon_of_nmod_inv M x := @cmon_of_nmod_val M x.
Lemma cmon_of_nmodK M :
  cancel (@cmon_of_nmod M) (@cmon_of_nmod_inv M).
Proof. by []. Qed.
Lemma cmon_of_nmod_invK M :
  cancel (@cmon_of_nmod_inv M) (@cmon_of_nmod M).
Proof. by case. Qed.


Section Defs.

Variable M : NModules.
Local Abbreviation cmonM := (ComMonoid_of_NModuleT M).
HB.instance Definition _ :=
  Choice.copy cmonM (can_type (@cmon_of_nmod_invK M)).

Let onecm := @cmon_of_nmod M 0%R.
Let mulcm (x y : cmonM) :=
  cmon_of_nmod (cmon_of_nmod_inv x + cmon_of_nmod_inv y).
Fact mulcmA : associative mulcm.
Proof. by move=> x y z; rewrite /mulcm !cmon_of_nmodK addrA. Qed.
Fact mulcmC : commutative mulcm.
Proof. by move=> x y; rewrite /mulcm addrC. Qed.
Fact mul1cm : left_id onecm mulcm.
Proof.
move=> x.
by rewrite /mulcm /onecm cmon_of_nmodK add0r cmon_of_nmod_invK.
Qed.
HB.instance Definition _ := isComMonoid.Build cmonM mulcmA mulcmC mul1cm.
Definition CMon_of_NMod_obj : ComMonoids := cmonM.

Lemma cmon_of_nmod0 : cmon_of_nmod 0%R = 1%g:> cmonM.
Proof. by []. Qed.
Lemma cmon_of_nmodD :
  {morph @cmon_of_nmod M : x y / (x + y)%R >-> (x * y)%g}.
Proof. by move=> x y; rewrite /mul /= /mulcm !cmon_of_nmodK. Qed.
Definition cmon_of_nmod_sum :=
  big_morph _ cmon_of_nmodD cmon_of_nmod0.

End Defs.

Section Functor_on_Hom.

Variables (M N : NModules) (f : {hom[NModules] M -> N}).
Let cmon_of_nmod_mor : (CMon_of_NMod_obj M) -> (CMon_of_NMod_obj N) :=
  (@cmon_of_nmod N) \o f \o (@cmon_of_nmod_inv M).

Fact cmon_of_nmod_mor_monmorphism : monmorphism cmon_of_nmod_mor.
Proof.
rewrite /cmon_of_nmod_mor; split => /= [|x y].
  by rewrite -cmon_of_nmod0 -(additive_of_NmodE f) raddf0.
by rewrite -cmon_of_nmodD -(additive_of_NmodE f) -raddfD.
Qed.
HB.instance Definition _ :=
  isHom.Build ComMonoids (CMon_of_NMod_obj M) (CMon_of_NMod_obj N)
    cmon_of_nmod_mor cmon_of_nmod_mor_monmorphism.
Definition CMon_of_NMod_mor
  : {hom[ComMonoids] CMon_of_NMod_obj M -> CMon_of_NMod_obj N}
  := cmon_of_nmod_mor.

End Functor_on_Hom.

Fact CMon_of_NMod_ext : FunctorLaws.ext CMon_of_NMod_mor.
Proof. by move=> /= a b f g eq y; rewrite /= eq. Qed.
Fact CMon_of_NMod_id : FunctorLaws.id CMon_of_NMod_mor.
Proof. by move=> /= a x /=; rewrite /= cmon_of_nmod_invK. Qed.
Fact CMon_of_NMod_comp  : FunctorLaws.comp CMon_of_NMod_mor.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isFunctor.Build NModules ComMonoids CMon_of_NMod_obj CMon_of_NMod_mor
    CMon_of_NMod_ext CMon_of_NMod_id CMon_of_NMod_comp.

Definition ComMonoid_of_NModule : {functor NModules -> ComMonoids} :=
  CMon_of_NMod_obj.

  (** Doesn't seems to be provable, equality is too strong.
Lemma CM_id : CMon_of_NMod \O NMod_of_CMon =#= FId.
 *)

Module EquivCatComMonoidNModule.

Local Abbreviation CM := (ComMonoid_of_NModule \O NModule_of_ComMonoid).
Local Abbreviation MC := (NModule_of_ComMonoid \O ComMonoid_of_NModule).

(** Build natural isom *)
Section IsoCM.

Variable M : ComMonoids.
Definition isoCM_map : CM M -> FId M :=
  (@nmod_of_cmon_inv _) \o (@cmon_of_nmod_inv (NModule_of_ComMonoid M)).
Definition isoCM_inv : FId M -> CM M :=
  (@cmon_of_nmod _) \o (@nmod_of_cmon M).

Fact isoCM_mapK : cancel isoCM_map isoCM_inv.
Proof.
rewrite /isoCM_map {}/isoCM_inv => x /=.
by rewrite !(nmod_of_cmon_invK, cmon_of_nmod_invK).
Qed.
Fact isoCM_invK : cancel isoCM_inv isoCM_map.
Proof. by []. Qed.
Fact isoCM_monmorphism : monmorphism isoCM_map.
Proof.
split => [|x y].
  by rewrite -cmon_of_nmod0 -nmod_of_cmon1.
by rewrite -{1}(isoCM_mapK x) -{1}(isoCM_mapK y).
Qed.
HB.instance Definition _ :=
  isHom.Build ComMonoids (CM M) M isoCM_map isoCM_monmorphism.

Fact isoCM_inv_monmorphism : monmorphism isoCM_inv.
Proof.
rewrite /isoCM_inv; split => [|x y ] /=.
  by rewrite -cmon_of_nmod0 nmod_of_cmon1.
by rewrite nmod_of_cmonM cmon_of_nmodD.
Qed.
HB.instance Definition _ :=
  isIsom.Build ComMonoids (CM M) M isoCM_map
    isoCM_inv_monmorphism isoCM_mapK isoCM_invK.

End IsoCM.

Section IsoCMTrans.

Let isoCM_hom : CM ~~> FId := isoCM_map.
Fact natural_isoCM : naturality CM FId isoCM_hom.
Proof.
move=> a b h x.
rewrite -(isoCM_mapK x); move: (isoCM_map x) => /= {}x.
by rewrite /isoCM_inv /isoCM_map FIdf.
Qed.
HB.instance Definition _ :=
  isNatural.Build ComMonoids ComMonoids CM FId isoCM_hom natural_isoCM.
Definition isoCM : CM ~> FId := isoCM_hom.

End IsoCMTrans.


Section IsoMC.

Variable M : NModules.
Definition isoMC_map : MC M -> FId M :=
  (@cmon_of_nmod_inv _) \@ (@nmod_of_cmon_inv (ComMonoid_of_NModule M)).
Definition isoMC_inv : FId M -> MC M :=
  (@nmod_of_cmon _) \@ (@cmon_of_nmod M).

Fact isoMC_mapK : cancel isoMC_map isoMC_inv.
Proof.
rewrite /isoMC_map {}/isoMC_inv => x /=.
by rewrite !(nmod_of_cmon_invK, cmon_of_nmod_invK).
Qed.
Fact isoMC_invK : cancel isoMC_inv isoMC_map.
Proof. by []. Qed.
Fact isoMC_nmod_morphism : nmod_morphism isoMC_map.
Proof.
split => [| x y].
  by rewrite -nmod_of_cmon1 -cmon_of_nmod0.
by rewrite -{1}(isoMC_mapK x) -{1}(isoMC_mapK y).
Qed.
HB.instance Definition _ :=
  isHom.Build NModules (MC M) M isoMC_map isoMC_nmod_morphism.

Fact isoMC_inv_nmod_morphism : nmod_morphism isoMC_inv.
Proof.
rewrite /isoMC_inv; split => [| x y] /=.
  by rewrite -nmod_of_cmon1 cmon_of_nmod0.
by rewrite cmon_of_nmodD nmod_of_cmonM.
Qed.
HB.instance Definition _ :=
  isIsom.Build NModules (MC M) M isoMC_map
    isoMC_inv_nmod_morphism isoMC_mapK isoMC_invK.

End IsoMC.

Section IsoMCTrans.

Let isoMC_hom : MC ~~> FId := isoMC_map.
Fact natural_isoMC : naturality MC FId isoMC_hom.
Proof.
move=> a b h x.
rewrite -(isoMC_mapK x); move: (isoMC_map x) => /= {}x.
by rewrite /isoMC_inv /isoMC_map FIdf.
Qed.
HB.instance Definition _ :=
  isNatural.Build NModules NModules MC FId isoMC_hom natural_isoMC.
Definition isoMC : MC ~> FId := isoMC_hom.

End IsoMCTrans.

Definition equivalence_ComMonoids_NModules :
  equivalence_category NModule_of_ComMonoid ComMonoid_of_NModule :=
  EquivalenceCategory natural_isoMC natural_isoCM.


Section Defs.

Let epsMC : NModule_of_ComMonoid \O ComMonoid_of_NModule ~> FId
    := eqFGId_trans equivalence_ComMonoids_NModules.
Let etaMC : FId ~> ComMonoid_of_NModule \O NModule_of_ComMonoid
    := eqIdGF_trans equivalence_ComMonoids_NModules.

Fact triRMC : TriangularLaws.right etaMC epsMC.
Proof.
move=> /= a x /=.
by rewrite /isoMC_map /= cmon_of_nmod_invK.
Qed.
Fact triLMC : TriangularLaws.left etaMC epsMC.
Proof. by move=> a x /=; rewrite /isoMC_map /= nmod_of_cmon_invK. Qed.

Definition compMC : NModule_of_ComMonoid -| ComMonoid_of_NModule
  := AdjointFunctors.mk triLMC triRMC.


Let epsCM : ComMonoid_of_NModule \O NModule_of_ComMonoid~> FId
    := eqGFId_trans equivalence_ComMonoids_NModules.
Let etaCM : FId ~> NModule_of_ComMonoid \O ComMonoid_of_NModule
    := eqIdFG_trans equivalence_ComMonoids_NModules.

Fact triRCM : TriangularLaws.right etaCM epsCM.
Proof.
move=> /= a x /=.
by rewrite /isoCM_map /= nmod_of_cmon_invK.
Qed.
Fact triLCM : TriangularLaws.left etaCM epsCM.
Proof.
move=> /= a x /=.
by rewrite /isoCM_map /= cmon_of_nmod_invK.
Qed.

Definition compCM : ComMonoid_of_NModule -| NModule_of_ComMonoid
  := AdjointFunctors.mk triLCM triRCM.

End Defs.

End EquivCatComMonoidNModule.

Abbreviation equivalence_ComMonoids_NModules :=
  EquivCatComMonoidNModule.equivalence_ComMonoids_NModules.
Abbreviation adjoint_ComMonoid_NModule := EquivCatComMonoidNModule.compCM.
Abbreviation adjoint_NModule_ComMonoid := EquivCatComMonoidNModule.compMC.


(* TODO: Those are full subcategories, devise some infrastructure to
   - handle trivial forgetful functors
   - morphisms coercions.
HB.instance Definition _ :=
  isCategory.Build unitRingType (fun T : unitRingType => T)
    semiring_morph idfun_is_semiring_morph comp_is_semiring_morph.
Definition UnitRings : category := unitRingType.

HB.instance Definition _ :=
  isCategory.Build comUnitRingType (fun T : comUnitRingType => T)
    semiring_morph idfun_is_semiring_morph comp_is_semiring_morph.
Definition ComUnitRings : category := comUnitRingType.

HB.instance Definition _ (R : nzRingType) :=
  isCategory.Build (unitAlgType R) (fun T : unitAlgType R => T)
    (fun a b (f : a -> b) => lalg_morphism f)
    (@idfun_is_lalg_morphism R) (@comp_is_lalg_morphism R).
Definition UnitAlgebras (R : nzRingType) : category := unitAlgType R.

HB.instance Definition _ (R : nzRingType) :=
  isCategory.Build (comUnitAlgType R) (fun T : comUnitAlgType R => T)
    (fun a b (f : a -> b) => lalg_morphism f)
    (@idfun_is_lalg_morphism R) (@comp_is_lalg_morphism R).
Definition ComUnitAlgebras (R : nzRingType) : category := comUnitAlgType R.
 *)

Local Open Scope ring_scope.
Local Open Scope mset_scope.

(** Adjunction between forget : NModules -> Sets and free N-Modules *)
Definition FreeNModule_obj (E : Sets) : NModules := {mset E}.
Notation "{ 'freenmod' E }" := (FreeNModule_obj E)
                                (at level 0, format "{ 'freenmod'  E }").

Section Morphisms.

Variable (A B : Sets) (f : {hom[Sets] A -> B}).

Definition FreeNModule_mor (m : {freenmod A}) : {freenmod B} :=
  \sum_(i <- (m : {mset A})) [mset f i].

Lemma FreeNModule_mor1 x : FreeNModule_mor [mset x] = [mset f x].
Proof. by rewrite /FreeNModule_mor big_msetn /=. Qed.

Lemma FreeNModule_mor_is_nmod_morphism : nmod_morphism FreeNModule_mor.
Proof.
rewrite /FreeNModule_mor; split => [| /= x y]; first by rewrite big_mset0.
apply msetP => u /=; rewrite msetDE !mset_sum !sum_mset.
under eq_bigr => i _ do rewrite msetDE natrDE mulnDl.
rewrite natrDE big_split /=; congr (_ + _)%N.
  apply: finsupp_widenD => i.
  by rewrite msuppE -mset_eq0 => /eqP -> /[!mul0n].
rewrite addrC; apply: finsupp_widenD => i.
by rewrite msuppE -mset_eq0 => /eqP -> /[!mul0n].
Qed.

End Morphisms.

(* TODO Ask experts : The following declaration was

Definition FreeNModule (T : choiceType) : nmodType := {mset T}.
  HB.instance Definition _ (a b : Sets) (f : a -> b) :=
   @isHom.Build NModules {mset a} {mset b}
   (FreeNModule_mor f : [the nmodType of {mset a}] -> [the nmodType of {mset b}])
   (FreeNModule_mor_additive f).

the [the nmodType of ... ] was needed... Why ???
*)
HB.instance Definition _ (a b : Sets) (f : {hom[Sets] a -> b}) :=
  @isHom.Build NModules (FreeNModule_obj a) (FreeNModule_obj b)
    (FreeNModule_mor f : FreeNModule_obj a -> FreeNModule_obj b)
    (FreeNModule_mor_is_nmod_morphism f).

Fact FreeNModule_ext : FunctorLaws.ext FreeNModule_mor.
Proof.
move=> /= a b f g eq y; rewrite /FreeNModule_mor.
by apply eq_bigr => x _; rewrite eq.
Qed.
Fact FreeNModule_id : FunctorLaws.id FreeNModule_mor.
Proof. by move=> /= a x /=; rewrite /FreeNModule_mor /= msetE. Qed.
Fact FreeNModule_comp  : FunctorLaws.comp FreeNModule_mor.
Proof.
move=> /= a b c f g.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!additive_of_NmodE; apply: additive_msetE => /= x.
by rewrite /FreeNModule_mor /= !big_msetn.
Qed.
HB.instance Definition _ :=
  @isFunctor.Build Sets NModules FreeNModule_obj FreeNModule_mor
    FreeNModule_ext FreeNModule_id FreeNModule_comp.
Definition FreeNModule : {functor Sets -> NModules} := FreeNModule_obj.

Module FreeNModuleAdjoint.
Section Adjoint.

Implicit Types (a : Sets) (T : NModules).

Definition eta_fun a (x : a) := [mset x].
Definition eta : FId ~~> forget_NModules_to_Sets \O FreeNModule := eta_fun.
Fact eta_natural :
  naturality FId (forget_NModules_to_Sets \O FreeNModule) eta.
Proof. by move=> /= a b h x /=; rewrite /eta_fun FIdf FreeNModule_mor1. Qed.
HB.instance Definition _ :=
  @isNatural.Build Sets Sets FId
    (forget_NModules_to_Sets \O FreeNModule) eta eta_natural.

Let eps_fun T (m : (FreeNModule \O forget_NModules_to_Sets) T) : T :=
      \sum_(i <- (m : {mset _})) i.
Fact eps_fun_nmod_morphism T : nmod_morphism (@eps_fun T).
Proof.
rewrite /eps_fun; split => [|/= s t]; first by rewrite big_mset0.
by rewrite big_msetD.
Qed.
HB.instance Definition _ T :=
  isHom.Build NModules ((FreeNModule \O forget_NModules_to_Sets) T) (FId T)
    (@eps_fun T) (@eps_fun_nmod_morphism T).
Definition eps : FreeNModule \O forget_NModules_to_Sets ~~> FId := eps_fun.
Fact eps_natural :
  naturality (FreeNModule \O forget_NModules_to_Sets) FId eps.
Proof.
move=> /= a b h.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!additive_of_NmodE; apply: additive_msetE => /= x.
by rewrite FIdf /eps_fun /FreeNModule_mor /= !big_msetn.
Qed.
HB.instance Definition _ :=
  @isNatural.Build NModules NModules
    (FreeNModule \O forget_NModules_to_Sets) FId eps eps_natural.

Fact triL : TriangularLaws.left eta eps.
Proof.
move=> /= a.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!additive_of_NmodE; apply: additive_msetE => /= x.
by rewrite /eta_fun /= /eps_fun /FreeNModule_mor /= !big_msetn.
Qed.
Fact triR : TriangularLaws.right eta eps.
Proof. by move=> /= M m; rewrite /eta_fun /= /eps_fun !big_msetn /=. Qed.

Definition adjoint : FreeNModule -| forget_NModules_to_Sets :=
  AdjointFunctors.mk triL triR.

End Adjoint.
End FreeNModuleAdjoint.
Abbreviation adjoint_FreeNModule_forget_to_Sets := FreeNModuleAdjoint.adjoint.


Section UniversalProperty.

Variables (A : Sets) (M : NModules) (f : {hom[Sets] A -> M}).

Let Adj := adjoint_FreeNModule_forget_to_Sets.

Definition univmap_FreeNModule : {hom[NModules] {freenmod A} -> M}
  := AdjointFunctors.hom_inv Adj f.

Lemma univmap_FreeNModuleP a : univmap_FreeNModule [mset a] = f a.
Proof. exact: (AdjointFunctors.hom_invK Adj). Qed.

Lemma univmap_FreeNModule_uniq (g : {hom[NModules] {freenmod A} -> M}) :
  (forall a : A, g [mset a] = f a) -> g =m= univmap_FreeNModule.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
by move=> a; rewrite AdjointFunctors.hom_invK -{}eq.
Qed.

End UniversalProperty.



Definition FreeComMonoid := ComMonoid_of_NModule \O FreeNModule.
Notation "{ 'freecmon' T }" := (FreeComMonoid T)
  (at level 0, format "{ 'freecmon'  T }").

Definition cmon_gen A a : {freecmon A} := cmon_of_nmod [mset a].
#[warning="-uniform-inheritance"]
Coercion enum_freecmon A (m : {freecmon A}) : seq A :=
                            (cmon_of_nmod_inv m : {mset A}).

Section FreeComMonoidTheory.
Variable (A : Sets).
Implicit Types (m n : {freecmon A}).

Lemma freecmon1E m : (1%g : {freecmon A}) = [::] :> seq A.
Proof.
by rewrite /enum_freecmon -cmon_of_nmod0 cmon_of_nmodK enum_mset0.
Qed.
Lemma freecmonE m : (\prod_(i <- m) cmon_gen i)%g = m.
Proof.
have:= congr1 (@cmon_of_nmod _) (msetE (cmon_of_nmod_inv m)).
by rewrite cmon_of_nmod_invK cmon_of_nmod_sum => {2}<-.
Qed.

End FreeComMonoidTheory.

#[local] Abbreviation nmodSet :=
  (forget_NModules_to_Sets \O NModule_of_ComMonoid).

Module FreeComMonoidAdjoint.
Section FixForgetNmodSet.
Variable (M : ComMonoids).

Definition transf_to_nmodset_fun :
  forget_ComMonoids_to_Sets M -> nmodSet M := fun (r : M) => nmod_of_cmon r.
Definition transf_from_nmodset_fun :
  nmodSet M -> forget_ComMonoids_to_Sets M :=
  fun (r : nmodSet M) => nmod_of_cmon_inv r.

Lemma transf_to_nmodset_funK :
  cancel transf_to_nmodset_fun transf_from_nmodset_fun.
Proof. exact: nmod_of_cmonK. Qed.
Lemma transf_from_nmodset_funK :
  cancel transf_from_nmodset_fun transf_to_nmodset_fun.
Proof. exact: nmod_of_cmon_invK. Qed.

HB.instance Definition _ :=
  isHom.Build Sets (forget_ComMonoids_to_Sets M) (nmodSet M)
    transf_to_nmodset_fun I.
HB.instance Definition _ :=
  isIsom.Build Sets (forget_ComMonoids_to_Sets M) (nmodSet M)
    transf_to_nmodset_fun I transf_to_nmodset_funK transf_from_nmodset_funK.

Lemma transf_to_nmodset_invE :
  inv_hom transf_to_nmodset_fun = transf_from_nmodset_fun.
Proof. by []. Qed.

End FixForgetNmodSet.

Definition transf_to_nmodset :
  forget_ComMonoids_to_Sets ~~> nmodSet := transf_to_nmodset_fun.
Definition transf_from_nmodset :
  nmodSet ~~> forget_ComMonoids_to_Sets := transf_from_nmodset_fun.
Fact transf_to_nmodset_natural :
  naturality forget_ComMonoids_to_Sets nmodSet transf_to_nmodset.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build ComMonoids Sets forget_ComMonoids_to_Sets nmodSet
    transf_to_nmodset transf_to_nmodset_natural.
Fact transf_from_nmodset_natural :
  naturality nmodSet forget_ComMonoids_to_Sets transf_from_nmodset.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build ComMonoids Sets nmodSet forget_ComMonoids_to_Sets
    transf_from_nmodset transf_from_nmodset_natural.

Lemma transf_to_nmodsetK M :
  cancel (transf_to_nmodset M) (transf_from_nmodset M).
Proof. exact: nmod_of_cmonK. Qed.
Lemma transf_from_nmodsetK M :
  cancel (transf_from_nmodset M) (transf_to_nmodset M).
Proof. exact: nmod_of_cmon_invK. Qed.

Definition adjoint :
  FreeComMonoid -| forget_ComMonoids_to_Sets
  := adj_natisomR transf_from_nmodsetK transf_to_nmodsetK
       (adj_comp adjoint_FreeNModule_forget_to_Sets adjoint_ComMonoid_NModule).

End FreeComMonoidAdjoint.
Abbreviation adjoint_FreeComMonoid_forget_to_Sets :=
  FreeComMonoidAdjoint.adjoint.


Section UniversalProperty.

Variables (A : Sets) (M : ComMonoids) (f : {hom[Sets] A -> M}).

Let Adj := adjoint_FreeComMonoid_forget_to_Sets.

Definition univmap_FreeComMonoid := AdjointFunctors.hom_inv Adj f.

Lemma univmap_FreeComMonoidP a :
  univmap_FreeComMonoid (cmon_gen a) = f a.
Proof.
rewrite -[RHS](AdjointFunctors.hom_invK Adj _ _ f a) /=; repeat congr (_ _).
(* TODO: I'm reproving some cancellation here *)
by rewrite !HCompId /= !HIdComp.
Qed.

Lemma univmap_FreeComMonoid_uniq (g : {hom[ComMonoids] {freecmon A} -> M}) :
  (forall a : A, g (cmon_gen a) = f a) -> g =m= univmap_FreeComMonoid.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
move=> a; rewrite AdjointFunctors.hom_invK -{}eq.
(* TODO: I'm reproving some cancellation here *)
by rewrite /AdjointFunctors.hom_iso /= !HCompId /= !HIdComp /=.
Qed.

End UniversalProperty.


Local Open Scope ring_scope.

(** Adjunction free L-Modules -| forget L-Modules to Sets and *)
Definition FreeLModule_obj (R : Rings) (a : Sets) := {freemod R[a]}.
HB.instance Definition _ (R : Rings) (a : Sets) :=
  GRing.Lmodule.copy (FreeLModule_obj R a) {freemod R[a]}.
Notation "{ 'freelmod' R [ T ] }" := (FreeLModule_obj R T)
  (at level 0, format "{ 'freelmod'  R [ T ] }").

Section Set_to_FreeLmodule.

Variable R : nzRingType.

Lemma FreeLModuleE (a : Sets) (T : LModules R)
  (f g : {hom[LModules R] {freelmod R[a]} -> T}) :
  (forall x : a, f [fm / x |-> 1] = g [fm / x |-> 1]) -> f =m= g.
Proof.
move=> eq x; rewrite -(linear_of_LmodE f) -(linear_of_LmodE g).
exact: linear_fmE.
Qed.

Variable (a b : Sets) (f : {hom[Sets] a -> b}).
Definition freelmod_mor (m : {freelmod R[a]}) : {freelmod R[b]} :=
  \sum_(i <- finsupp m) [fm / f i |-> m i].

Lemma freelmod_mor1 (x : a) : freelmod_mor [fm / x |-> 1] = [fm / f x |-> 1].
Proof. by rewrite /freelmod_mor finsupp_fm1 /= big_seq_fset1 fm1E eqxx. Qed.
Fact freelmod_mor_linear : linear freelmod_mor.
Proof.
rewrite /freelmod_mor => c /= m n; rewrite scaler_sumr /=.
rewrite -!(finsupp_widen _ (S := (finsupp m `|` finsupp n)%fset)) /=.
- rewrite -big_split /=; apply: eq_bigr => x _.
  apply/fsfunP => y; rewrite !fmD !scalefmE !fm1E.
  by case: eqP => // _; rewrite addr0 mulr0.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite fm0eq0.
- by move=> i; rewrite !inE orbC => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite fm0eq0 scaler0.
- by move=> i; rewrite !inE => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite fm0eq0.
- move=> i; rewrite inE; apply contraLR.
  rewrite negb_or !memNfinsupp fmD scalefmE => /andP [/eqP -> /eqP ->].
  by rewrite mulr0 addr0.
Qed.
HB.instance Definition _ :=
  GRing.isLinear.Build
    R {freelmod R[a]} {freelmod R[b]} _ freelmod_mor freelmod_mor_linear.

Lemma freelmod_morc (x : a) (c : R) :
  freelmod_mor [fm / x |-> c] = [fm / f x |-> c].
Proof. by rewrite -fm1ZE linearZ /= freelmod_mor1 fm1ZE. Qed.

End Set_to_FreeLmodule.


Section Functor.
Variable (R : nzRingType).

HB.instance Definition _ (a b : Sets) (f : {hom[Sets] a -> b}) :=
  @isHom.Build (LModules R) {freelmod R[a]} {freelmod R[b]}
    (freelmod_mor f : (_ : LModules R) -> _) (freelmod_mor_linear f).
Definition FreeLModule_mor (a b : Sets) (f : {hom[Sets] a -> b})
  : {hom[LModules R] {freelmod R[a]} -> {freelmod R[b]}} := freelmod_mor f.

Fact FreeLModule_ext : FunctorLaws.ext FreeLModule_mor.
Proof.
move=> /= a b f g eq y; rewrite /FreeNModule_mor /freelmod_mor.
by apply eq_bigr => x _; rewrite eq.
Qed.
Fact FreeLModule_id : FunctorLaws.id FreeLModule_mor.
Proof.
move=> /= a x /=; rewrite /FreeNModule_mor /= -[RHS]fmE.
by rewrite /freelmod_mor; apply: eq_bigr => i _.
Qed.
Fact FreeLModule_comp  : FunctorLaws.comp FreeLModule_mor.
Proof.
move=> /= a b c f g.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!linear_of_LmodE; apply: linear_fmE => /= x.
by rewrite /freelmod_mor /= !(finsupp_fm1, big_seq_fset1, fm1E, eqxx).
Qed.

Definition FreeLModule_functor a : LModules R := {freelmod R[a]}.
HB.instance Definition _ :=
  @isFunctor.Build Sets (LModules R) FreeLModule_functor
     FreeLModule_mor FreeLModule_ext FreeLModule_id FreeLModule_comp.

End Functor.
Definition FreeLModule (R : Rings) : {functor Sets -> LModules R}
  := FreeLModule_functor R.


Module FreeLModuleAdjoint.
Section Adjoint.

Variable R : nzRingType.
Implicit Types (a : Sets) (T : LModules R).
Local Abbreviation fm := (@FreeLModule R).
Local Abbreviation forgetf := (forget_LModules_to_Sets R).
Definition eta_fun a (x : a) : {freelmod R[a]} := [fm / x |-> 1].
Definition eta : FId ~~> forgetf \o fm := eta_fun.
Fact eta_natural : naturality FId (forgetf \o fm) eta.
Proof. by move=> /= a b h x /=; rewrite /eta_fun FIdf freelmod_mor1. Qed.
HB.instance Definition _ :=
  @isNatural.Build Sets Sets FId (forgetf \o fm) eta eta_natural.

Definition eps_fun T (m : (fm \o forgetf) T) : T :=
      \sum_(i <- finsupp (m : {freelmod R[_]})) (m i) *: i.
Fact eps_fun_linear T : linear (@eps_fun T).
Proof.
rewrite /eps_fun => c s t; rewrite scaler_sumr.
rewrite -!(finsupp_widen _ (S := (finsupp s `|` finsupp t)%fset)) /=.
- rewrite -big_split /=; apply: eq_bigr => x _.
  by rewrite fmD scalefmE scalerDl scalerA.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- by move=> x; rewrite inE orbC => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r scaler0.
- by move=> x; rewrite inE => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- move=> x; rewrite inE; apply contraLR.
  rewrite negb_or !memNfinsupp fmD scalefmE => /andP [/eqP -> /eqP ->].
  by rewrite mulr0 addr0.
Qed.
HB.instance Definition _ T :=
  isHom.Build (LModules R) ((fm \o forgetf) T) (FId T)
    (@eps_fun T) (@eps_fun_linear T).
Definition eps : fm \o forgetf ~~> FId := eps_fun.
Fact eps_natural : naturality (fm \o forgetf) FId eps.
Proof.
move=> /= a b h.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!linear_of_LmodE; apply: linear_fmE => /= x.
rewrite FIdf /eps_fun /= freelmod_mor1.
by rewrite !finsupp_fm1 !big_seq_fset1 !fm1E !eqxx !scale1r.
Qed.
HB.instance Definition _ :=
  @isNatural.Build (LModules R) (LModules R)
    (fm \o forgetf) FId eps eps_natural.

Fact triL : TriangularLaws.left eta eps.
Proof.
move=> /= a.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -!linear_of_LmodE; apply: linear_fmE => /= x.
rewrite /eta_fun /= /eps_fun /= freelmod_mor1.
by rewrite !finsupp_fm1 !big_seq_fset1 !fm1E !eqxx !scale1r.
Qed.
Fact triR : TriangularLaws.right eta eps.
Proof.
move=> /= M m; rewrite /eta_fun /= /eps_fun.
by rewrite finsupp_fm1 big_seq_fset1 fm1E eqxx scale1r.
Qed.

Definition adjoint : FreeLModule R -| forget_LModules_to_Sets R :=
  AdjointFunctors.mk triL triR.

End Adjoint.
End FreeLModuleAdjoint.
Abbreviation adjoint_FreeLModule_forget_to_Sets := FreeLModuleAdjoint.adjoint.

Section UniversalProperty.

Variable (R : Rings).

Variables (A : Sets) (M : LModules R) (f : {hom[Sets] A -> M}).

Let Adj := (adjoint_FreeLModule_forget_to_Sets R).

Definition univmap_FreeLModule : {hom[LModules R] {freelmod R[A]} -> M} :=
  AdjointFunctors.hom_inv Adj f.

Lemma univmap_FreeLModuleP a : univmap_FreeLModule [fm / a |-> 1] = f a.
Proof. by rewrite -[RHS](AdjointFunctors.hom_invK Adj _ _ f a). Qed.

Lemma univmap_FreeLModule_uniq (g : {hom[LModules R] {freelmod R[A]} -> M}) :
  (forall a : A, g [fm / a |-> 1] = f a) -> g =m= univmap_FreeLModule.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
by move=> a; rewrite AdjointFunctors.hom_invK -{}eq.
Qed.

End UniversalProperty.


Section FunctorialityInRing.
(* shouldn't f be a {hom[Rings] R -> S} ??? *)
Variable (E : Sets) (R S : Rings) (f : {rmorphism R -> S}).

Definition homRing_FreeLModule (m : {freelmod R[E]}) : {freelmod S[E]} :=
  \sum_(i <- finsupp m) [fm / i |-> f (m i)].
Lemma homRing_FreeLModuleP (e : E) :
  homRing_FreeLModule [fm / e |-> 1] = [fm / e |-> 1].
Proof.
by rewrite /homRing_FreeLModule finsupp_fm1 /= big_seq_fset1 fm1E eqxx rmorph1.
Qed.
Fact homRing_FreeLModule_is_zmod_morphism : zmod_morphism homRing_FreeLModule.
Proof.
rewrite /homRing_FreeLModule => /= x y.
rewrite -!(finsupp_widen _ (S := (finsupp x `|` finsupp y)%fset)) /=.
- rewrite -sumrB; apply: eq_bigr => {}a _.
  apply/fsfunP => b; rewrite fmD !fmB !fm1E.
  by case: eqP => // _; rewrite ?subr0 // fmN rmorphB.
- by move=> a /[!memNfinsupp] /eqP ->; rewrite rmorph0 fm0eq0.
- by move=> a; rewrite inE orbC => ->.
- by move=> a /[!memNfinsupp] /eqP ->; rewrite rmorph0 fm0eq0.
- by move=> a; rewrite inE => ->.
- by move=> a /[!memNfinsupp] /eqP ->; rewrite rmorph0 fm0eq0.
- move=> a; rewrite inE; apply contraLR.
  rewrite negb_or !memNfinsupp fmB => /andP [/eqP -> /eqP ->].
  by rewrite subr0.
Qed.
HB.instance Definition _ :=
  GRing.isZmodMorphism.Build {freelmod R[E]} {freelmod S[E]}
    homRing_FreeLModule homRing_FreeLModule_is_zmod_morphism.

Fact homRing_FreeLModule_is_scalable :
  scalable_for (f \; *:%R) homRing_FreeLModule.
Proof.
rewrite /homRing_FreeLModule => r /= x; rewrite scaler_sumr.
rewrite -[LHS](finsupp_widen _ (S := finsupp x)) /=; first last.
- move=> a; apply: contraLR; rewrite !memNfinsupp scalefmE => /eqP ->.
  by rewrite mulr0.
- by move=> a /[!memNfinsupp] /eqP ->; rewrite rmorph0 fm0eq0.
apply: eq_bigr => {}a _.
apply/fsfunP => b; rewrite !scalefmE !fm1E.
by case: eqP => _; rewrite ?mulr0 // rmorphM.
Qed.
HB.instance Definition _ :=
  GRing.isScalable.Build R {freelmod R[E]} {freelmod S[E]}
    (f \; *:%R) homRing_FreeLModule homRing_FreeLModule_is_scalable.

Lemma homRing_FreeLModule_uniq
  (g : {linear {freelmod R[E]} -> {freelmod S[E]} | f \; *:%R}) :
  (forall e, g [fm / e |-> 1] = [fm / e |-> 1]) -> g =m= homRing_FreeLModule.
Proof.
move=> eq; apply: linear_fm_scaleE => //= x.
by rewrite eq homRing_FreeLModuleP.
Qed.

End FunctorialityInRing.

Section HomRingFreeLModuleFunctor.
Variables (E : Sets) (R S T : Rings).

Fact homRing_FreeLModule_ext (f g : {rmorphism R -> S}) :
  f =m= g -> homRing_FreeLModule f (E := E) =m= homRing_FreeLModule g (E := E).
Proof.
move=> eq; apply: linear_fm_scaleE => /= [r x /= |x].
  by rewrite [f r](eq r).
by rewrite !homRing_FreeLModuleP.
Qed.
Fact homRing_FreeLModule_id :
  homRing_FreeLModule (E := E) (R := R) idfun =m= idfun.
Proof.
move=> eq; apply: linear_fm_scaleE => //= x.
by rewrite !homRing_FreeLModuleP.
Qed.

Variables (f : {rmorphism R -> S}) (g : {rmorphism S -> T}).

#[local] Abbreviation comp :=
  (homRing_FreeLModule g (E := E) \@ homRing_FreeLModule f (E := E)).

Let comp := homRing_FreeLModule g (E := E) \@ homRing_FreeLModule f (E := E).
Let comp_is_scalable : scalable_for (g \o f \; *:%R) comp.
Proof. by rewrite /comp => r x /=; rewrite !linearZ_LR /=. Qed.

(** Avoid declaring as a a canonical instance => non forgetful inheritance *)
(** See: https://rocq-prover.zulipchat.com/#narrow/channel/237664-math-comp-users/topic/Linearity.20w.2Er.2Et.20change.20of.20scalar.20and.20compose.20map/near/610998680 *)
Let fmadd := GRing.Additive.on comp.
Let fmscal := GRing.isScalable.Build R {freemod R[E]} {freemod T[E]}
                 (g \o f \; *:%R) (Hom.sort comp) comp_is_scalable.
Definition comp_homRing_FreeLModule :
  {linear {freelmod R[E]} -> {freelmod T[E]} | g \o f \; *:%R} :=
      HB.pack (Hom.sort comp) fmadd fmscal.

Fact homRing_FreeLModule_comp : comp =m= homRing_FreeLModule (g \o f) (E := E).
Proof.
apply: (linear_fm_scaleE (f := comp_homRing_FreeLModule)) => //= x.
by rewrite !homRing_FreeLModuleP.
Qed.

End HomRingFreeLModuleFunctor.


(** HB incompatible Forgetful functor SemiRings -> Monoids *)
Module ForgetSemiRings_to_Monoids.

HB.instance Definition _ (R S : pzSemiRingType) (f : {rmorphism R -> S}) :=
  @isHom.Build Monoids (multMon R : Monoids) (multMon S : Monoids)
    (multMon_mor f : (_ : Monoids) -> _) (multMon_mor_monoid_morphism f).
Definition multMon_obj (R : SemiRings) : Monoids := multMon R.
Fact multMon_ext : FunctorLaws.ext (C := SemiRings) multMon_mor.
Proof. by move=> /= a b f g eq y; rewrite /= /multMon_mor /= eq. Qed.
Fact multMon_id : FunctorLaws.id (C := SemiRings) multMon_mor.
Proof. by move=> /= a x /=; rewrite /multMon_mor /=; exact: val_inj. Qed.
Fact multMon_comp  : FunctorLaws.comp (C := SemiRings) multMon_mor.
Proof. by move=> /= a b c f g x; rewrite /multMon_mor /=. Qed.
HB.instance Definition _ :=
  @isFunctor.Build SemiRings Monoids
    multMon_obj multMon_mor multMon_ext multMon_id multMon_comp.
Definition functor : {functor SemiRings -> Monoids} := multMon_obj.

Definition multComMon_obj (R : ComSemiRings) : ComMonoids := multMon R.
Definition multComMon_mor (R S : ComSemiRings) (f : {hom[ComSemiRings] R -> S})
  : (multMon R : ComMonoids) -> (multMon S : ComMonoids)
  := multMon_mor (rmorph_of_ComSemiRing f).  (* Why the coercion does't work *)
HB.instance Definition _ (R S : ComSemiRings) (f : {hom[ComSemiRings] R -> S}) :=
  @isHom.Build ComMonoids (multMon R : ComMonoids) (multMon S : ComMonoids)
    (multComMon_mor f)
    (multMon_mor_monoid_morphism (rmorph_of_ComSemiRing f)).
Fact multComMon_ext : FunctorLaws.ext multComMon_mor.
Proof. by move=> /= a b f g eq; exact: multMon_ext. Qed.
Fact multComMon_id : FunctorLaws.id multComMon_mor.
Proof. by move=> /= a; exact: multMon_id. Qed.
Fact multComMon_comp  : FunctorLaws.comp multComMon_mor.
Proof. by move=> /= a b c f g x; rewrite /multComMon_mor /multMon_mor. Qed.
HB.instance Definition _ :=
  @isFunctor.Build ComSemiRings ComMonoids
    multComMon_obj multComMon_mor
    multComMon_ext multComMon_id multComMon_comp.
Definition functorCom : {functor ComSemiRings -> ComMonoids} :=
  multComMon_obj.

End ForgetSemiRings_to_Monoids.

Abbreviation forget_SemiRings_to_Monoids :=
  ForgetSemiRings_to_Monoids.functor.
Lemma forget_SemiRings_to_MonoidsE a b (f : {hom[SemiRings] a -> b}) :
  forget_SemiRings_to_Monoids # f = multMon_mor f :> (_ -> _).
Proof. by []. Qed.
Abbreviation forget_ComSemiRings_to_ComMonoids :=
  ForgetSemiRings_to_Monoids.functorCom.
Lemma forget_ComSemiRings_to_ComMonoidsE a b (f : {hom[ComSemiRings] a -> b}) :
  forget_ComSemiRings_to_ComMonoids # f =
    multMon_mor (rmorph_of_ComSemiRing f) :> (_ -> _).
Proof. by []. Qed.


(** Fix the non HB forgetful inheritance SemiRings -> Monoids *)
(* Multiplicative forgetful Sets of a SemiRings *)
Local Abbreviation multSet :=
  (forget_Monoids_to_Sets \O forget_SemiRings_to_Monoids).

Section FixForgetMultMon.
Variable (R : SemiRings).

Definition transf_to_multmon_fun :
  forget_SemiRings_to_Sets R -> multSet R := fun (r : R) => to_multMon r.
Definition transf_from_multmon_fun :
  multSet R -> forget_SemiRings_to_Sets R := fun (r : multSet R) => \val r.
Lemma transf_to_multmonK : cancel transf_to_multmon_fun transf_from_multmon_fun.
Proof. by []. Qed.
Lemma transf_from_multmonK : cancel transf_from_multmon_fun transf_to_multmon_fun.
Proof. by move=> x; apply val_inj. Qed.

HB.instance Definition _ :=
  isHom.Build Sets (forget_SemiRings_to_Sets R) (multSet R)
    transf_to_multmon_fun I.
HB.instance Definition _ :=
  isIsom.Build Sets (forget_SemiRings_to_Sets R) (multSet R)
    transf_to_multmon_fun I transf_to_multmonK transf_from_multmonK.

Lemma transf_to_multmon_invE :
  inv_hom transf_to_multmon_fun = transf_from_multmon_fun.
Proof. by []. Qed.

End FixForgetMultMon.

Definition transf_to_multmon :
  forget_SemiRings_to_Sets ~~> multSet := transf_to_multmon_fun.
Definition transf_from_multmon :
  multSet ~~> forget_SemiRings_to_Sets := transf_from_multmon_fun.
Fact transf_to_multmon_natural :
  naturality forget_SemiRings_to_Sets multSet transf_to_multmon.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build SemiRings Sets forget_SemiRings_to_Sets multSet
    transf_to_multmon transf_to_multmon_natural.
Fact transf_from_multmon_natural :
  naturality multSet forget_SemiRings_to_Sets transf_from_multmon.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build SemiRings Sets multSet forget_SemiRings_to_Sets
    transf_from_multmon transf_from_multmon_natural.


(* Adjunction Free L-modules -| forget Algebras -> Monoids *)
Definition MonoidAlgebraT (R : Rings) (M : Monoids) := {freemod R[M]}.
Notation "{ 'monalg' R [ T ] }" := (MonoidAlgebraT R T)
  (at level 0, format "{ 'monalg'  R [ T ] }").

Module MonoidAlgebra.
Section MonoidAlgebra.

Variable (R : Rings) (M : Monoids).
Implicit Types (r s : R) (a b c : M) (x y z : {monalg R[M]}).

Definition one_ma : {monalg R[M]} := [fm / 1 |-> 1]%g.
Definition mul_mma a : {hom[LModules R] {monalg R[M]} -> {monalg R[M]}} :=
  (@FreeLModule R) # [the {hom[Sets] M -> M} of *%g a].
Lemma mul_mma_comp a b : mul_mma b \@ mul_mma a =m= mul_mma (b * a).
Proof.
rewrite /mul_mma -(functor_o (FreeLModule R)).
apply: (functor_ext_hom (FreeLModule R)).
by move=> {}c /=; rewrite mulgA.
Qed.
Lemma mul_mmacE a b r : mul_mma a [fm / b |-> r] = [fm / a * b |-> r]%g.
Proof. by rewrite /mul_mma /= freelmod_morc. Qed.

Let mul_mma_fun x a := mul_mma a x.
Definition mul_mar x : {hom[LModules R] {monalg R[M]} -> {monalg R[M]}} :=
  univmap_FreeLModule (mul_mma_fun x).
Lemma mul_mar1E x a : mul_mar x [fm / a |-> 1] = mul_mma a x.
Proof. by rewrite /mul_mar univmap_FreeLModuleP /mul_mma_fun. Qed.

Definition mul_ma x := mul_mar^~ x.
Lemma mul_maccE a b r s :
  mul_ma [fm / a |-> r] [fm / b |-> s] = [fm / a * b |-> r * s]%g.
Proof.
rewrite /mul_ma -(fm1ZE _ r) -!linear_of_LmodE linearZ linear_of_LmodE.
rewrite mul_mar1E mul_mmacE -(fm1ZE _ s) -(fm1ZE _ (r * s)).
by rewrite /= scalerA.
Qed.
Lemma mul_maA : associative mul_ma.
Proof.
rewrite /mul_ma=> x y z.
rewrite -[RHS]compapp; apply: (FreeLModuleE (g := mul_mar _ \o _)) => {x} a.
rewrite [RHS]compapp !mul_mar1E -[LHS]compapp -[RHS]compapp.
apply: (FreeLModuleE (g := mul_mar _ \o _)) => {y} b.
rewrite [LHS]compapp [RHS]compapp mul_mmacE !mul_mar1E -[LHS]compapp.
apply: (FreeLModuleE (f := mul_mma _ \o _)) => {z} c.
by rewrite [LHS]compapp !mul_mmacE mulgA.
Qed.
Fact mul_1ma : left_id one_ma mul_ma.
Proof.
rewrite /mul_ma /one_ma => x.
rewrite mul_mar1E; apply (FreeLModuleE (g := idfun)) => {x}a.
by rewrite mul_mmacE mul1g.
Qed.
Fact mul_ma1 : right_id one_ma mul_ma.
rewrite /mul_ma /one_ma => x; apply (FreeLModuleE (g := idfun)) => {x}a.
by rewrite mul_mar1E mul_mmacE mulg1.
Qed.
Fact mul_maDl : left_distributive mul_ma +%R.
Proof. by rewrite /mul_ma => z y x; rewrite -!linear_of_LmodE linearD. Qed.
Fact mul_maDr : right_distributive mul_ma +%R.
rewrite /mul_ma => z x y.
pose f := fun z => mul_mar x z + mul_mar y z; rewrite -[RHS]/(f z).
have lin_f : linear f.
  move => c u v.
  by rewrite /f -!linear_of_LmodE !linearP scalerDr addrACA -!addrA.
pose flM := @isHom.Build (LModules R) {monalg R[M]} {monalg R[M]} f lin_f.
pose fL : {hom[LModules R] {monalg R[M]} -> {monalg R[M]}} := HB.pack f flM.
apply: (FreeLModuleE (g := fL)) => a.
rewrite /fL /f.
rewrite [RHS]/(mul_mar x [fm / a |-> 1] + mul_mar y [fm / a |-> 1]) !mul_mar1E.
by rewrite -!linear_of_LmodE linearD.
Qed.
Fact one_ma_neq0 : one_ma != 0.
Proof.
apply/negP => /eqP/fsfunP/(_ 1)%g.
rewrite !fsfunE inE eqxx.
have /[swap] -> := oner_eq0 R.
by rewrite eqxx.
Qed.
#[export]
HB.instance Definition _ := GRing.Lmodule.on {monalg R[M]}.
#[export]
HB.instance Definition _ :=
  GRing.Zmodule_isNzRing.Build {monalg R[M]}
             mul_maA mul_1ma mul_ma1 mul_maDl mul_maDr one_ma_neq0.

Fact scaler_maAl r x y : (r *: (x * y) = (r *: x) * y)%R.
Proof.
rewrite -(fmE y) !mulr_sumr scaler_sumr; apply eq_bigr => a _.
rewrite -(fmE x) !mulr_suml !scaler_sumr mulr_suml; apply eq_bigr => b _.
by rewrite /GRing.mul /= fmcZE !mul_maccE [LHS]fmcZE mulrA.
Qed.
#[export]
HB.instance Definition _ :=
  GRing.LSemiModule_isLSemiAlgebra.Build R {monalg R[M]} scaler_maAl.

End MonoidAlgebra.

Module Exports.
HB.reexport MonoidAlgebra.

Section Theory.

Variable (R : Rings) (M : Monoids).
Implicit Types (r s : R) (a b c : M) (x y z : {monalg R[M]}).

#[local] Notation "[ 'ma' / d ]" := ([fm / d] : {monalg R[M]})
  (at level 0, format "[ 'ma'  /  d ]") : ring_scope.

Lemma onemaE : [ma / 1 |-> 1]%g = 1%R.
Proof. by []. Qed.

Lemma mulmacE a b r s :
  ([ma / a |-> r] * [ma / b |-> s])%R = [ma / a * b |-> r * s]%g.
Proof. by rewrite [LHS]/GRing.mul /= !mul_maccE. Qed.
Lemma mulmaE a b :
  ([ma / a |-> 1] * [ma / b |-> 1])%R = [ma / a * b |-> 1]%g :> {monalg R[M]}.
Proof. by rewrite mulmacE mulr1. Qed.
Lemma prodmacE (I : Type) (f : I -> M) (g : I -> R) (s : seq I) :
  [ma / \prod_(i <- s) f i |-> (\prod_(i <- s) g i)%R]%g =
    (\prod_(i <- s) [ma / f i |-> g i])%R :> {monalg R[M]}.
Proof.
elim: s => [| s0 s IHs]; first by rewrite !big_nil -onemaE.
by rewrite !big_cons -mulmacE IHs.
Qed.
Lemma prodmaE (I : Type) (f : I -> M) (s : seq I) :
  [ma / \prod_(i <- s) f i |-> 1]%g =
    (\prod_(i <- s) [ma / f i |-> 1])%R :> {monalg R[M]}.
Proof. by have := prodmacE f (fun _=> 1%R) s; rewrite big1_eq. Qed.
Lemma mulmaccC a b :
  (a * b = b * a)%g -> @GRing.comm {monalg R[M]} [ma / a |-> 1] [ma / b |-> 1].
Proof. by rewrite /GRing.comm => comm; rewrite !mulmacE comm. Qed.

Lemma linear_maE (N : lmodType R) (f g : {linear {monalg R[M]} -> N}) :
  (forall x : M, f [ma / x |-> 1] = g [ma / x |-> 1]) -> f =1 g.
Proof. exact: linear_fm_scaleE. Qed.

End Theory.
End Exports.
End MonoidAlgebra.
HB.export MonoidAlgebra.Exports.

Notation "[ 'ma' / d ]" := ([fm / d] : {monalg _[_]})
  (at level 0, format "[ 'ma'  /  d ]") : ring_scope.


Section FunctorMonoidLAlgebra.
Variable R : Rings.

Section Morphisms.
Variables (M N : Monoids) (f : {hom[Monoids] M -> N}).

Definition hom_fun (m : M) : {monalg R[N]} := [ma / f m |-> 1].
Definition hom_MonoidLAlgebra : {monalg R[M]} -> {monalg R[N]} :=
  univmap_FreeLModule hom_fun.

Fact hom_MonoidLAlgebra_is_lalg_morphism : lalg_morphism hom_MonoidLAlgebra.
Proof.
rewrite /hom_MonoidLAlgebra; repeat split.
- exact: isHom_inhom (univmap_FreeLModule hom_fun).
- rewrite -!onemaE univmap_FreeLModuleP /hom_fun /=.
  by rewrite -(mmorphism_of_MonoidsE f) gmulf1.
move=> x y; rewrite -(fmE x) mulr_suml -!linear_of_LmodE !raddf_sum mulr_suml.
apply eq_bigr => a _.
rewrite -(fmE y) mulr_sumr !raddf_sum mulr_sumr; apply eq_bigr => b _.
rewrite mulmacE -(fm1ZE _ (x a)) -(fm1ZE _ (y b)) -(fm1ZE _ (_ * _)).
rewrite [LHS]linearZ [X in _ = (X * _)%R]linearZ [X in _ = (_ * X)%R]linearZ.
rewrite !linear_of_LmodE !univmap_FreeLModuleP /=.
rewrite /hom_fun !fm1ZE mulmacE.
by have /= -> := gmulfM (s := f) a b.
Qed.
HB.instance Definition _ :=
  @isHom.Build (LAlgebras R) {monalg R[M]} {monalg R[N]}
    (hom_MonoidLAlgebra : [the LAlgebras R of {monalg R[M]}] -> _)
    hom_MonoidLAlgebra_is_lalg_morphism.
Definition MonoidLAlgebra_mor
  : {hom[LAlgebras R] {monalg R[M]} -> {monalg R[N]}} := hom_MonoidLAlgebra.

End Morphisms.


Fact MonoidLAlgebra_ext : FunctorLaws.ext MonoidLAlgebra_mor.
Proof.
rewrite /MonoidLAlgebra_mor => M N f g eq.
apply univmap_FreeLModule_uniq => m.
by rewrite univmap_FreeLModuleP /hom_fun /= eq.
Qed.
Fact MonoidLAlgebra_id : FunctorLaws.id MonoidLAlgebra_mor.
Proof.
rewrite /MonoidLAlgebra_mor /= => M; apply fsym => x /=.
by have <- := univmap_FreeLModule_uniq (f := hom_fun idfun) (g := idfun) _ x.
Qed.
Fact MonoidLAlgebra_comp  : FunctorLaws.comp MonoidLAlgebra_mor.
Proof.
rewrite /MonoidLAlgebra_mor => M N P f g; apply fsym => x.
set gf := (X in X x = _).
have <- // := univmap_FreeLModule_uniq (f := hom_fun (f \o g)) (g := gf) _ x.
by move=> {x} a; rewrite [LHS]compapp !univmap_FreeLModuleP.
Qed.
Definition MonoidLAlgebra_functor (T : Monoids) : LAlgebras R := {monalg R[T]}.
HB.instance Definition _ :=
  @isFunctor.Build Monoids (LAlgebras R)
    MonoidLAlgebra_functor MonoidLAlgebra_mor
    MonoidLAlgebra_ext MonoidLAlgebra_id MonoidLAlgebra_comp.

End FunctorMonoidLAlgebra.
Definition MonoidLAlgebra (R : Rings) :
  {functor Monoids -> LAlgebras R} := MonoidLAlgebra_functor R.


Section FunctorialityInRing.
Variable (R S : Rings) (f : {rmorphism R -> S}) (M : Monoids).

Definition homRing_MonoidLAlgebra : {monalg R[M]} -> {monalg S[M]} :=
  @homRing_FreeLModule M R S f.
HB.instance Definition _ := GRing.Linear.on homRing_MonoidLAlgebra.
Lemma homRing_MonoidLAlgebraP (m : M) :
  homRing_MonoidLAlgebra [ma / m |-> 1] = [ma / m |-> 1].
Proof. by rewrite /homRing_MonoidLAlgebra homRing_FreeLModuleP. Qed.

Fact homRing_MonoidLAlgebra_is_monoid_morphism :
  monoid_morphism homRing_MonoidLAlgebra.
Proof.
rewrite /homRing_MonoidLAlgebra; split => /= [|x y].
  by rewrite -!onemaE homRing_FreeLModuleP.
(** Mostly copy pasted from hom_MonoidLAlgebra_lalg_morph *)
rewrite -(fmE x) mulr_suml !raddf_sum mulr_suml /=.
apply eq_bigr => a _.
rewrite -(fmE y) mulr_sumr !raddf_sum mulr_sumr; apply eq_bigr => /= b _.
rewrite mulmacE.
rewrite -!/[fm / _ |-> _] -(fm1ZE _ (x a)) -(fm1ZE _ (y b)) -(fm1ZE _ (_ * _)).
rewrite !linearZ /= !homRing_FreeLModuleP.
by rewrite !fm1ZE mulmacE rmorphM.
Qed.
HB.instance Definition _ :=
  GRing.isMonoidMorphism.Build {monalg R[M]} {monalg S[M]}
    homRing_MonoidLAlgebra homRing_MonoidLAlgebra_is_monoid_morphism.

Lemma homRing_MonoidLAlgebra_uniq
  (g : {lrmorphism {monalg R[M]} -> {monalg S[M]} | f \; *:%R }) :
  (forall m, g [ma / m |-> 1] = [ma / m |-> 1]) -> g =m= homRing_MonoidLAlgebra.
Proof. exact: (homRing_FreeLModule_uniq (g := g)). Qed.

End FunctorialityInRing.

Section HomRingMonoidLAlgebraFunctor.
Variables (M : Monoids) (R S T : Rings).

Fact homRing_MonoidLAlgebra_ext (f g : {rmorphism R -> S}) :
  f =m= g
  -> homRing_MonoidLAlgebra f (M := M) =m= homRing_MonoidLAlgebra g (M := M).
Proof. exact: homRing_FreeLModule_ext. Qed.
Fact homRing_MonoidLAlgebra_id :
  homRing_MonoidLAlgebra (M := M) (R := R) idfun =m= idfun.
Proof. exact: homRing_FreeLModule_id. Qed.
Fact homRing_MonoidLAlgebra_comp
  (f : {rmorphism R -> S}) (g : {rmorphism S -> T}) :
  homRing_MonoidLAlgebra g (M := M) \@ homRing_MonoidLAlgebra f (M := M)
  =m= homRing_MonoidLAlgebra (g \o f) (M := M).
Proof. exact: homRing_FreeLModule_comp. Qed.

End HomRingMonoidLAlgebraFunctor.


Section FunctorMonoidAlgebra.

Variable (R : ComRings).

Fact scaler_maAr (M : Monoids) r (x y : {monalg R[M]}) :
  (r *: (x * y) = x * (r *: y))%R.
Proof.
rewrite -(fmE y) [in RHS]scaler_sumr !mulr_sumr scaler_sumr; apply eq_bigr => a _.
rewrite -(fmE x) !mulr_suml !scaler_sumr; apply eq_bigr => b _.
by rewrite !(mulmacE, fmcZE) mulrCA.
Qed.
HB.instance Definition _ (M : Monoids) :=
  GRing.LSemiAlgebra_isSemiAlgebra.Build R {monalg R[M]} (@scaler_maAr M).

Lemma monalgE (M : Monoids) (A : Algebras R)
  (f g : {hom[Algebras R] {monalg R[M]} -> A}) :
  (forall m : M, f [ma / m |-> 1] = g [ma / m |-> 1]) -> f =m= g.
Proof.
move=> eq x; rewrite -(lrmorphism_of_AlgebrasE f) -(lrmorphism_of_AlgebrasE g).
exact: linear_maE.
Qed.


Section MonoidAlgebraHoms.
Variables (M N : Monoids) (f : {hom[Monoids] M -> N}).

Definition hom_MonoidAlgebra :=
  (@hom_MonoidLAlgebra R M N f: [the Algebras R of {monalg R[M]}] -> _).

HB.instance Definition _  :=
  @isHom.Build (Algebras R) {monalg R[M]} {monalg R[N]}
    hom_MonoidAlgebra (@hom_MonoidLAlgebra_is_lalg_morphism R M N f).
Definition MonoidAlgebra_mor
  : {hom[Algebras R] {monalg R[M]} -> {monalg R[N]}} := hom_MonoidAlgebra.

End MonoidAlgebraHoms.

Fact MonoidAlgebra_ext : FunctorLaws.ext MonoidAlgebra_mor.
Proof. exact: MonoidLAlgebra_ext. Qed.
Fact MonoidAlgebra_id : FunctorLaws.id MonoidAlgebra_mor.
Proof. exact: MonoidLAlgebra_id. Qed.
Fact MonoidAlgebra_comp  : FunctorLaws.comp MonoidAlgebra_mor.
Proof. exact: MonoidLAlgebra_comp. Qed.
Definition MonoidAlgebra_functor (M : Monoids) : Algebras R := {monalg R[M]}.
HB.instance Definition _ :=
  @isFunctor.Build Monoids (Algebras R)
    MonoidAlgebra_functor MonoidAlgebra_mor
    MonoidAlgebra_ext MonoidAlgebra_id MonoidAlgebra_comp.

End FunctorMonoidAlgebra.
Definition MonoidAlgebra (R : ComRings) : {functor Monoids -> Algebras R}
  := MonoidAlgebra_functor R.


(** Adjunction Monoid Algebras |- forget Algebras to Monoids *)
Definition forget_Algebras_to_Monoids R :=
  forget_SemiRings_to_Monoids \O forget_Rings_to_SemiRings
    \O @forget_LAlgebras_to_Rings R \O @forget_Algebras_to_LAlgebras R.


Module MonoidAlgebraAdjoint.
Section Adjoint.
Variable R : ComRings.
Implicit Types (M : Monoids) (A : Algebras R).

Local Abbreviation forgetf := (forget_Algebras_to_Monoids R).
Local Abbreviation fMA := (MonoidAlgebra R).

Section def_ETA.
Variable M : Monoids.

Definition eta_fun (m : M) : (forgetf \O fMA) M := @to_multMon _ [ma / m |-> 1].
Fact eta_fun_monmorphism : monmorphism eta_fun.
Proof.
split => //; rewrite /eta_fun => x y.
by rewrite monME mulmacE mulr1.
Qed.
HB.instance Definition _ :=
  isHom.Build Monoids M ((forgetf \O fMA) M) eta_fun eta_fun_monmorphism.

End def_ETA.

Definition eta : FId ~~> forgetf \O fMA := eta_fun.
Fact eta_natural : naturality FId (forgetf \O fMA) eta.
Proof.
move=> /= M N h x /=; rewrite FIdf /eta_fun /=.
by rewrite /multMon_mor /= /hom_MonoidAlgebra univmap_FreeLModuleP.
Qed.
HB.instance Definition _ :=
  @isNatural.Build Monoids Monoids FId (forgetf \O fMA) eta eta_natural.

Section def_EPS.
Variable A : Algebras R.

Definition eps_fun (m : (fMA \O forgetf) A) : A :=
  (\sum_(i <- finsupp (m : {monalg R[_]})) (m i *: \val i)).

Lemma eps_fun1E t r : eps_fun [ma / t |-> r] = r *: \val t.
Proof.
rewrite /eps_fun.
case : (altP (r =P 0)) => [-> | /finsupp_fmZ ->].
  by rewrite /= fm0eq0 scale0r finsupp0 big_nil.
by rewrite big_seq_fset1 fm1E eqxx.
Qed.

Fact eps_fun_linear : linear eps_fun.
Proof.
(* TODO : copypasted from eps_fun_linear / problem with \val due to not forgetful *)
rewrite /eps_fun => r x y; rewrite scaler_sumr /=.
rewrite -!(finsupp_widen _ (S := (finsupp x `|` finsupp y)%fset)) /=.
rewrite -big_split /=; apply: eq_bigr => a _.
  by rewrite fmD scalefmE scalerDl scalerA.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- by move=> a; rewrite inE orbC => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r scaler0.
- by move=> a; rewrite inE => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- move=> a; rewrite inE; apply contraLR.
  rewrite negb_or !memNfinsupp fmD scalefmE => /andP [/eqP -> /eqP ->].
  by rewrite mulr0 addr0.
Qed.
HB.instance Definition _ :=
  GRing.isLinear.Build R ((fMA \O forgetf) A) A _ eps_fun eps_fun_linear.

Fact eps_fun_is_lalg_morphism : lalg_morphism eps_fun.
Proof.
repeat split.
- exact: eps_fun_linear.
- by rewrite /eps_fun finsupp_fm1 big_seq_fset1 fsfunE inE eqxx scale1r.
move=> x y; rewrite -(fmE y) mulr_sumr !linear_sum mulr_sumr.
apply eq_bigr => b _; rewrite /= eps_fun1E /=.
rewrite -(fmE x) mulr_suml !linear_sum /= mulr_suml; apply eq_bigr => a _.
rewrite mulmacE !eps_fun1E /=.
by rewrite -!scalerAr -!scalerAl scalerA mulrC.
Qed.
HB.instance Definition _ :=
  isHom.Build (Algebras R) ((fMA \O forgetf) A) A
    eps_fun eps_fun_is_lalg_morphism.

End def_EPS.

Definition eps : fMA \O forgetf ~~> FId := eps_fun.
Fact eps_natural : naturality (fMA \O forgetf) FId eps.
Proof.
move=> /= A B h x /=; rewrite FIdf -(fmE x); move: (finsupp x) => S.
rewrite [eps_fun _]linear_sum /= -lrmorphism_of_AlgebrasE [LHS]linear_sum.
rewrite -(lrmorphism_of_AlgebrasE (hom_MonoidAlgebra _)).
rewrite [X in _ = eps_fun X]linear_sum [eps_fun _]linear_sum.
apply eq_bigr => {S} a _ /=.
rewrite eps_fun1E -[X in eps_fun (_ _ X)](fm1ZE _ (x _)).
rewrite -!lrmorphism_of_AlgebrasE linearZ /= [eps_fun _]linearZ /=.
rewrite univmap_FreeLModuleP eps_fun1E scale1r /=.
have /= -> := forget_Algebras_to_LAlgebrasE h.
by rewrite -!lrmorphism_of_AlgebrasE linearZ.
Qed.
HB.instance Definition _ :=
  @isNatural.Build (Algebras R) (Algebras R) (fMA \O forgetf) FId eps eps_natural.

Fact triL : TriangularLaws.left eta eps.
Proof.
move=> /= a.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -linear_of_LmodE; apply: linear_fmE => x /=.
rewrite -[X in eps_fun X]/(univmap_FreeLModule _ _) univmap_FreeLModuleP /=.
by rewrite /eta_fun /= eps_fun1E scale1r /=.
Qed.
Fact triR : TriangularLaws.right eta eps.
Proof.
move=> /= M m; rewrite /eta_fun /= /multMon_mor /= eps_fun1E scale1r /=.
exact: val_inj.
Qed.

Definition adjoint : fMA -| forgetf := AdjointFunctors.mk triL triR.

End Adjoint.
End MonoidAlgebraAdjoint.
Abbreviation adjoint_MonoidAlgebra_forget_to_Monoids :=
  MonoidAlgebraAdjoint.adjoint.


Section UniversalProperty.

Variable (R : ComRings).

Variables (M : Monoids) (A : Algebras R)
  (f : {hom[Monoids] M -> forget_Algebras_to_Monoids R A}).

Let Adj := adjoint_MonoidAlgebra_forget_to_Monoids R.

Definition univmap_MonoidAlgebra : {hom[Algebras R] {monalg R[M]} -> A}
  := AdjointFunctors.hom_inv Adj f.

Lemma univmap_MonoidAlgebraP m :
  univmap_MonoidAlgebra [fm / m |-> 1] = \val (f m).
Proof. by rewrite -[in RHS](AdjointFunctors.hom_invK Adj _ _ f m). Qed.

Lemma univmap_MonoidAlgebra_uniq (g : {hom[Algebras R] {monalg R[M]} -> A}) :
  (forall m : M, g [ma / m |-> 1] = \val (f m)) -> g =m= univmap_MonoidAlgebra.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
move=> a; rewrite AdjointFunctors.hom_invK.
by apply val_inj; rewrite -eq.
Qed.

End UniversalProperty.

Definition homRing_MonoidAlgebra (R S : ComRings) (f : {rmorphism R -> S})
           (M : Monoids) := homRing_MonoidLAlgebra f (M := M).


Definition FreeAlgebra R := MonoidAlgebra R \O FreeMonoid.
Notation "{ 'freealg' R [ T ] }" := (FreeAlgebra R T)
  (at level 0, format "{ 'freealg'  R [ T ] }").

Definition falg_gen {R} S i : {freealg R[S]} := [ma / [fmon i] |-> 1].

Section FreeAlgebraTheory.
Variable (R : ComRings) (E : Sets).
Implicit Types (x y : {freealg R[E]}).

Lemma freealg1E : 1%R = [ma / 1%g |-> 1] :> {freealg R[E]}.
Proof. by []. Qed.
Lemma freealgE x :
  \sum_(m <- finsupp x) x m *: \prod_(i <- m) falg_gen i = x.
Proof.
rewrite -[RHS](fmE x); apply: eq_bigr => m _.
rewrite -fm1ZE; congr (_ *: _).
rewrite /falg_gen -prodmaE; congr [ma / _ |-> 1].
by rewrite freemonE.
Qed.

End FreeAlgebraTheory.


Module FreeAlgebraAdjoint.
Section FixAdjunctionFreeAlgebra.
Variable (R : ComRings).

Definition forgetMult := forget_Monoids_to_Sets \O forget_Algebras_to_Monoids R.

Definition forget_Algebra_to_Semirings :=
  forget_Rings_to_SemiRings \O forget_LAlgebras_to_Rings R
    \O forget_Algebras_to_LAlgebras R.

Definition transf_Algebra_to_multmon : forget_Algebras_to_Sets R ~> forgetMult
  :=
  [NEq forget_Monoids_to_Sets \O forget_SemiRings_to_Monoids \O
         forget_Algebra_to_Semirings,
       forgetMult]
    \v (transf_to_multmon \h NId forget_Algebra_to_Semirings)
    \v [NEq forget_Algebras_to_Sets R,
            forget_SemiRings_to_Sets \O forget_Algebra_to_Semirings].

Definition transf_multmon_to_Algebra : forgetMult ~> forget_Algebras_to_Sets R
  :=
  [NEq forget_SemiRings_to_Sets \O forget_Algebra_to_Semirings,
       forget_Algebras_to_Sets R]
    \v (transf_from_multmon \h NId forget_Algebra_to_Semirings)
    \v [NEq forgetMult,
            forget_Monoids_to_Sets \O forget_SemiRings_to_Monoids \O
              forget_Algebra_to_Semirings].

Lemma transf_Algebra_to_multmonE A :
  transf_Algebra_to_multmon A =m= transf_to_multmon A.
Proof. by move=> a; rewrite /= !HCompId. Qed.
Lemma transf_multmon_to_AlgebraE A :
  transf_multmon_to_Algebra A =m= transf_from_multmon A.
Proof. by move=> a; rewrite /= !HCompId. Qed.
Lemma transf_Algebra_to_multmonK A :
  cancel (transf_Algebra_to_multmon A) (transf_multmon_to_Algebra A).
Proof. by move=> a; rewrite /= !HCompId /= transf_to_multmonK. Qed.
Lemma transf_multmon_to_AlgebraK A :
  cancel (transf_multmon_to_Algebra A) (transf_Algebra_to_multmon A).
Proof. by move=> a; rewrite /= !HCompId /= transf_from_multmonK. Qed.

Definition adjoint  : FreeAlgebra R -| forget_Algebras_to_Sets R :=
  adj_natisomR transf_multmon_to_AlgebraK transf_Algebra_to_multmonK
    (adj_comp
       (adjoint_FreeMonoid_forget_to_Sets)
       (adjoint_MonoidAlgebra_forget_to_Monoids R)).

End FixAdjunctionFreeAlgebra.
End FreeAlgebraAdjoint.
Abbreviation adjoint_FreeAlgebra_forget_to_Sets := FreeAlgebraAdjoint.adjoint.


Section UniversalProperty.

Variable (R : ComRings).

Variables (E : Sets) (A : Algebras R) (f : {hom[Sets] E -> A}).

Let Adj := adjoint_FreeAlgebra_forget_to_Sets R.

Definition univmap_FreeAlgebra := AdjointFunctors.hom_inv Adj f.

Lemma univmap_FreeAlgebraP i : univmap_FreeAlgebra (falg_gen i) = f i.
Proof.
rewrite -[RHS](AdjointFunctors.hom_invK Adj _ _ f i) /=; repeat congr (_ _).
by rewrite !HCompId /= !HIdComp /= HCompId.
Qed.

Lemma eta_FreeAlgebraE i : AdjointFunctors.eta Adj E i = falg_gen i.
Proof.
rewrite /= !HCompId /transf_from_multmon /transf_from_multmon_fun /=.
by rewrite HIdComp /= HCompId.
Qed.

Lemma univmap_FreeAlgebra_uniq (g : {hom[Algebras R] {freealg R[E]} -> A}) :
  (forall e : E, g (falg_gen e) = f e) -> g =m= univmap_FreeAlgebra.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
move=> e; rewrite AdjointFunctors.hom_invK -{}eq.
by have /= -> := eta_FreeAlgebraE e.
Qed.

End UniversalProperty.


Section FunctorialityInRing.
Variable (R S : ComRings) (f : {rmorphism R -> S}) (E : Sets).

Definition homRing_FreeAlgebra : {freealg R[E]} -> {freealg S[E]} :=
  @homRing_MonoidLAlgebra R S f (FreeMonoid E).
HB.instance Definition _ := GRing.LRMorphism.on homRing_FreeAlgebra.

Lemma homRing_FreeAlgebraP i :
  homRing_FreeAlgebra (falg_gen i) = falg_gen i.
Proof. by rewrite /homRing_FreeAlgebra homRing_MonoidLAlgebraP. Qed.
Lemma homRing_FreeAlgebra_uniq
  (g : {lrmorphism {freealg R[E]} -> {freealg S[E]} | f \; *:%R }) :
  (forall e : E, g (falg_gen e) = falg_gen e) ->
  g =m= homRing_FreeAlgebra.
Proof.
move=> eq; apply: homRing_MonoidLAlgebra_uniq => /= x.
rewrite -!/[fm / _ |-> _] -(freemonE x) !prodmaE rmorph_prod.
by apply: eq_bigr => e _; exact: eq.
Qed.

End FunctorialityInRing.

Section HomRingFreeAlgebraFunctor.
Variables (M : Monoids) (R S T : ComRings).

Fact homRing_FreeAlgebra_ext (f g : {rmorphism R -> S}) :
  f =m= g -> homRing_FreeAlgebra f (E := M) =m= homRing_FreeAlgebra g (E := M).
Proof. exact: homRing_FreeLModule_ext. Qed.
Fact homRing_FreeAlgebra_id :
  homRing_FreeAlgebra (E := M) (R := R) idfun =m= idfun.
Proof. exact: homRing_FreeLModule_id. Qed.
Fact homRing_FreeAlgebra_comp
  (f : {rmorphism R -> S}) (g : {rmorphism S -> T}):
  homRing_FreeAlgebra g (E := M) \@ homRing_FreeAlgebra f (E := M)
  =m= homRing_FreeAlgebra (g \o f) (E := M).
Proof. exact: homRing_FreeLModule_comp. Qed.

End HomRingFreeAlgebraFunctor.


Section ComMonoidAlgebra.

Variable (R : ComRings) (M : ComMonoids).
Implicit Types (r s : R) (a b c : M) (x y z : {monalg R[M]}).

Fact mulma_comm : commutative (@GRing.mul {monalg R[M]}).
Proof.
move=> x y; rewrite -(fmE y) mulr_suml mulr_sumr; apply eq_bigr => b _.
rewrite -(fmE x) mulr_suml mulr_sumr; apply eq_bigr => a _.
by rewrite !mulmacE mulrC mulmC.
Qed.
HB.instance Definition _ :=
  GRing.SemiRing_hasCommutativeMul.Build {monalg R[M]} mulma_comm.

End ComMonoidAlgebra.


Section ComMonoidAlgebraHoms.

Variables (R : ComRings) (M N : ComMonoids) (f : M -> N).
Hypothesis f_homcm : @inhom ComMonoids M N f.

Let fm : (M : Monoids) -> (N : Monoids) := f.
Lemma fm_homm : @inhom Monoids M N fm.
Proof. exact: f_homcm. Qed.
HB.instance Definition _  :=
  isHom.Build Monoids (M : Monoids) (N : Monoids) fm fm_homm.
Definition fm_tmp : {hom[Monoids] M -> N} := fm.
Definition cmonalg_mor : ({monalg R[M]} : ComAlgebras R)
             -> ({monalg R[N]} : ComAlgebras R) := MonoidAlgebra R # fm_tmp.
HB.instance Definition _  :=
  @isHom.Build (ComAlgebras R) {monalg R[M]} {monalg R[N]}
    cmonalg_mor (@hom_MonoidLAlgebra_is_lalg_morphism R M N fm).

End ComMonoidAlgebraHoms.


Section FunctorComMonoidAlgebra.

Variable R : ComRings.

Definition forget_Hom_ComMonoid_to_Monoid M N (f : {hom[ComMonoids] M -> N}) :=
  fm_tmp (isHom_inhom f).
Definition ComMonoidAlgebra_mor M N (f : {hom[ComMonoids] M -> N}) :=
  cmonalg_mor (R := R) (isHom_inhom f).

Fact ComMonoidAlgebra_ext : FunctorLaws.ext ComMonoidAlgebra_mor.
Proof. by move=> M N f g eq; apply: MonoidAlgebra_ext. Qed.
Fact ComMonoidAlgebra_id : FunctorLaws.id ComMonoidAlgebra_mor.
Proof. exact: MonoidLAlgebra_id. Qed.
Fact ComMonoidAlgebra_comp  : FunctorLaws.comp ComMonoidAlgebra_mor.
Proof.
move=> M N O f g /=.
exact: (MonoidLAlgebra_comp
    (forget_Hom_ComMonoid_to_Monoid f) (forget_Hom_ComMonoid_to_Monoid g)).
Qed.

Definition ComMonoidAlgebra_functor (M : ComMonoids) : ComAlgebras R
  := {monalg R[M]}.
HB.instance Definition _ :=
  @isFunctor.Build ComMonoids (ComAlgebras R)
    ComMonoidAlgebra_functor ComMonoidAlgebra_mor
    ComMonoidAlgebra_ext ComMonoidAlgebra_id ComMonoidAlgebra_comp.

End FunctorComMonoidAlgebra.
Definition ComMonoidAlgebra (R : ComRings)
  : {functor ComMonoids -> ComAlgebras R} := ComMonoidAlgebra_functor R.


(** Adjunction ComMonoid Algebras |- forget ComAlgebras to ComMonoids *)
Definition forget_ComAlgebras_to_ComMonoids R
  := forget_ComSemiRings_to_ComMonoids
    \O forget_ComRings_to_ComSemiRings \O forget_ComAlgebras_to_ComRings R.

Module ComMonoidAlgebraAdjoint.
Section Adjoint.
Variable R : ComRings.
Implicit Types (M : ComMonoids) (A : ComAlgebras R).

Local Abbreviation forgetf := (forget_ComAlgebras_to_ComMonoids R).
Local Abbreviation fMA := (ComMonoidAlgebra R).

Section def_ETA.
Variable M : ComMonoids.

Definition eta_fun (m : M) : (forgetf \O fMA) M := @to_multMon _ [ma / m |-> 1].
Fact eta_fun_monmorphism : monmorphism eta_fun.
Proof.
split => //; rewrite /eta_fun => a b.
by rewrite monME mulmacE mulr1.
Qed.
HB.instance Definition _ :=
  isHom.Build ComMonoids M ((forgetf \O fMA) M) eta_fun eta_fun_monmorphism.

End def_ETA.

Definition eta : FId ~~> forgetf \O fMA := eta_fun.
Fact eta_natural : naturality FId (forgetf \O fMA) eta.
Proof.
move=> /= M N h x /=; rewrite FIdf /eta_fun /=.
rewrite /ForgetSemiRings_to_Monoids.multComMon_mor /multMon_mor.
by rewrite /= /hom_MonoidAlgebra univmap_FreeLModuleP.
Qed.
HB.instance Definition _ :=
  @isNatural.Build ComMonoids ComMonoids FId (forgetf \O fMA) eta eta_natural.

Section def_EPS.
Variable A : ComAlgebras R.

Definition eps_fun (m : (fMA \o forgetf) A) : A :=
  (\sum_(i <- finsupp (m : {monalg R[_]})) (m i *: \val i)).

Lemma eps_fun1E t r : eps_fun [ma / t |-> r] = r *: \val t.
Proof.
rewrite /eps_fun.
case : (altP (r =P 0)) => [-> | /finsupp_fmZ ->].
  by rewrite /= fm0eq0 scale0r finsupp0 big_nil.
by rewrite big_seq_fset1 fm1E eqxx.
Qed.

Fact eps_fun_linear : linear eps_fun.
Proof.
(* TODO : copypasted from eps_fun_linear / problem with \val due to not forgetful *)
rewrite /eps_fun => r x y; rewrite scaler_sumr /=.
rewrite -!(finsupp_widen _ (S := (finsupp x `|` finsupp y)%fset)) /=.
rewrite -big_split /=; apply: eq_bigr => a _.
  by rewrite fmD scalefmE scalerDl scalerA.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- by move=> a; rewrite inE orbC => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r scaler0.
- by move=> a; rewrite inE => ->.
- by move=> i /[!memNfinsupp] /eqP ->; rewrite scale0r.
- move=> a; rewrite inE; apply contraLR.
  rewrite negb_or !memNfinsupp fmD scalefmE => /andP [/eqP -> /eqP ->].
  by rewrite mulr0 addr0.
Qed.
HB.instance Definition _ :=
  GRing.isLinear.Build R ((fMA \o forgetf) A) A _ eps_fun eps_fun_linear.

Fact eps_fun_is_lalg_morphism : lalg_morphism eps_fun.
Proof.
repeat split.
- exact: eps_fun_linear.
- by rewrite /eps_fun finsupp_fm1 big_seq_fset1 fsfunE inE eqxx scale1r.
move=> x y; rewrite -(fmE y) mulr_sumr !linear_sum mulr_sumr.
apply eq_bigr => b _; rewrite /= eps_fun1E /=.
rewrite -(fmE x) mulr_suml !linear_sum /= mulr_suml; apply eq_bigr => a _.
rewrite mulmacE !eps_fun1E /=.
by rewrite -!scalerAr -!scalerAl scalerA mulrC.
Qed.
HB.instance Definition _ :=
  isHom.Build (ComAlgebras R) ((fMA \o forgetf) A) A
    eps_fun eps_fun_is_lalg_morphism.

End def_EPS.

Definition eps : fMA \o forgetf ~~> FId := eps_fun.
Fact eps_natural : naturality (fMA \o forgetf) FId eps.
Proof.
move=> /= A B h x /=; rewrite FIdf -(fmE x); move: (finsupp x) => S.
rewrite [eps_fun _]linear_sum /= -lrmorphism_of_ComAlgebrasE [LHS]linear_sum.
rewrite -(lrmorphism_of_ComAlgebrasE (cmonalg_mor _)).
rewrite [X in _ = eps_fun X]linear_sum [eps_fun _]linear_sum.
apply eq_bigr => {S} a _ /=.
rewrite eps_fun1E -[X in eps_fun (_ _ X)](fm1ZE _ (x _)).
rewrite -!lrmorphism_of_AlgebrasE linearZ /= [eps_fun _]linearZ /=.
rewrite univmap_FreeLModuleP eps_fun1E scale1r /=.
have /= -> := forget_ComAlgebras_to_AlgebrasE h.
by rewrite -!lrmorphism_of_ComAlgebrasE linearZ.
Qed.
HB.instance Definition _ :=
  @isNatural.Build (ComAlgebras R) (ComAlgebras R) (fMA \o forgetf) FId
    eps eps_natural.

Fact triL : TriangularLaws.left eta eps.
Proof.
move=> /= a.
rewrite /FreeNModule_mor /eq_morphism /comp_morphism /=.
rewrite -linear_of_LmodE; apply: linear_fmE => x /=.
rewrite -[X in eps_fun X]/(univmap_FreeLModule _ _) univmap_FreeLModuleP /=.
by rewrite /eta_fun /= eps_fun1E scale1r /=.
Qed.
Fact triR : TriangularLaws.right eta eps.
Proof.
move=> /= M m; rewrite /eta_fun /= /ForgetSemiRings_to_Monoids.multComMon_mor.
rewrite /multMon_mor /= eps_fun1E scale1r /=.
exact: val_inj.
Qed.

Definition adjoint : fMA -| forgetf := AdjointFunctors.mk triL triR.

End Adjoint.
End ComMonoidAlgebraAdjoint.
Abbreviation adjoint_ComMonoidAlgebra_forget_to_ComMonoids :=
  ComMonoidAlgebraAdjoint.adjoint.


Section UniversalProperty.

Variable (R : ComRings).

Variables (M : ComMonoids) (A : ComAlgebras R)
  (f : {hom[ComMonoids] M -> forget_ComAlgebras_to_ComMonoids R A}).

Let Adj := adjoint_ComMonoidAlgebra_forget_to_ComMonoids R.

Definition univmap_ComMonoidAlgebra : {hom[ComAlgebras R] {monalg R[M]} -> A}
  := AdjointFunctors.hom_inv Adj f.

Lemma univmap_ComMonoidAlgebraP a :
  univmap_ComMonoidAlgebra [ma / a |-> 1] = \val (f a).
Proof. by rewrite -[in RHS](AdjointFunctors.hom_invK Adj _ _ f a). Qed.

Lemma univmap_ComMonoidAlgebra_uniq
  (g : {hom[ComAlgebras R] {monalg R[M]} -> A}) :
  (forall a : M, g [ma / a |-> 1] = \val (f a))
  -> g =m= univmap_ComMonoidAlgebra.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
move=> a; rewrite AdjointFunctors.hom_invK.
by apply val_inj; rewrite -eq.
Qed.

End UniversalProperty.
Definition homRing_ComMonoidAlgebra (R S : ComRings) (f : {rmorphism R -> S})
           (M : ComMonoids) := homRing_MonoidAlgebra f (M := M).



(** Fix the non HB forgetful inheritance ComSemiRings -> ComMonoids *)
(* Multiplicative forgetful Sets of a ComSemiRings *)
Local Abbreviation multCSet :=
  (forget_ComMonoids_to_Sets \o forget_ComSemiRings_to_ComMonoids).

Section FixForgetMultComMon.
Variable (R : ComSemiRings).

Definition transf_to_multcmon_fun :
  forget_SemiRings_to_Sets R -> multCSet R := fun (r : R) => to_multMon r.
Definition transf_from_multcmon_fun :
  multCSet R -> forget_SemiRings_to_Sets R := fun (r : multCSet R) => \val r.
Lemma transf_to_multcmonK : cancel transf_to_multcmon_fun transf_from_multcmon_fun.
Proof. by []. Qed.
Lemma transf_from_multcmonK : cancel transf_from_multcmon_fun transf_to_multcmon_fun.
Proof. by move=> x; apply val_inj. Qed.

HB.instance Definition _ :=
  isHom.Build Sets (forget_SemiRings_to_Sets R) (multCSet R)
    transf_to_multcmon_fun I.
HB.instance Definition _ :=
  isIsom.Build Sets (forget_SemiRings_to_Sets R) (multCSet R)
    transf_to_multcmon_fun I transf_to_multcmonK transf_from_multcmonK.

Lemma transf_to_multcmon_invE :
  inv_hom transf_to_multcmon_fun = transf_from_multcmon_fun.
Proof. by []. Qed.

End FixForgetMultComMon.

Definition transf_to_multcmon :
  forget_ComSemiRings_to_Sets ~~> multCSet := transf_to_multcmon_fun.
Definition transf_from_multcmon :
  multCSet ~~> forget_ComSemiRings_to_Sets := transf_from_multcmon_fun.
Fact transf_to_multcmon_natural :
  naturality forget_ComSemiRings_to_Sets multCSet transf_to_multcmon.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build ComSemiRings Sets forget_ComSemiRings_to_Sets multCSet
    transf_to_multcmon transf_to_multcmon_natural.
Fact transf_from_multcmon_natural :
  naturality multCSet forget_ComSemiRings_to_Sets transf_from_multcmon.
Proof. by []. Qed.
HB.instance Definition _ :=
  @isNatural.Build ComSemiRings Sets multCSet forget_ComSemiRings_to_Sets
    transf_from_multcmon transf_from_multcmon_natural.


Definition FreeComAlgebra R := ComMonoidAlgebra R \O FreeComMonoid.
Notation "{ 'freecalg' R [ T ] }" := (FreeComAlgebra R T)
  (at level 0, format "{ 'freecalg'  R [ T ] }").

Definition fcalg_gen R S i : {freecalg R[S]} := [ma / cmon_gen i |-> 1].

Section FreeComAlgebraTheory.
Variable (R : ComRings) (A : Sets).
Implicit Types (x y : {freecalg R[A]}).

Lemma freecalg1E : 1%R = [ma / 1%g |-> 1] :> {freecalg R[A]}.
Proof. by []. Qed.
Lemma freecalgE x :
  \sum_(m <- finsupp x) x m *: \prod_(i <- enum_freecmon m) fcalg_gen R i = x.
Proof.
rewrite -[RHS](fmE x); apply: eq_bigr => m _.
rewrite -fm1ZE; congr (_ *: _).
rewrite /fcalg_gen -prodmaE; congr [fm / _ |-> 1].
by rewrite freecmonE.
Qed.

End FreeComAlgebraTheory.

Module FreeComAlgebraAdjoint.
Section FixAdjunctionFreeComAlgebra.
Variable (R : ComRings).

Definition forgetCMult :=
  forget_ComMonoids_to_Sets \O forget_ComAlgebras_to_ComMonoids R.

Definition forget_ComAlgebra_to_ComSemirings :=
  forget_ComRings_to_ComSemiRings \O forget_ComAlgebras_to_ComRings R.

Definition transf_ComAlgebra_to_multcmon :
  forget_ComAlgebras_to_Sets R ~> forgetCMult
  :=
  [NEq forget_ComMonoids_to_Sets \O forget_ComSemiRings_to_ComMonoids \O
         forget_ComAlgebra_to_ComSemirings,
       forgetCMult]
    \v (transf_to_multcmon \h NId forget_ComAlgebra_to_ComSemirings)
    \v [NEq forget_ComAlgebras_to_Sets R,
            forget_ComSemiRings_to_Sets \O forget_ComAlgebra_to_ComSemirings].

Definition transf_multcmon_to_ComAlgebra :
  forgetCMult ~> forget_ComAlgebras_to_Sets R
  :=
  [NEq forget_ComSemiRings_to_Sets \O forget_ComAlgebra_to_ComSemirings,
       forget_ComAlgebras_to_Sets R]
    \v (transf_from_multcmon \h NId forget_ComAlgebra_to_ComSemirings)
    \v [NEq forgetCMult,
            forget_ComMonoids_to_Sets \O forget_ComSemiRings_to_ComMonoids \O
              forget_ComAlgebra_to_ComSemirings].

Lemma transf_ComAlgebra_to_multcmonE A :
  transf_ComAlgebra_to_multcmon A =m= transf_to_multcmon A.
Proof. by move=> a; rewrite /= !HCompId. Qed.
Lemma transf_multcmon_to_ComAlgebraE A :
  transf_multcmon_to_ComAlgebra A =m= transf_from_multcmon A.
Proof. by move=> a; rewrite /= !HCompId. Qed.
Lemma transf_ComAlgebra_to_multcmonK A :
  cancel (transf_ComAlgebra_to_multcmon A) (transf_multcmon_to_ComAlgebra A).
Proof. by move=> a; rewrite /= !HCompId /= transf_to_multcmonK. Qed.
Lemma transf_multcmon_to_ComAlgebraK A :
  cancel (transf_multcmon_to_ComAlgebra A) (transf_ComAlgebra_to_multcmon A).
Proof. by move=> a; rewrite /= !HCompId /= transf_from_multcmonK. Qed.

Definition adjoint : FreeComAlgebra R -| forget_ComAlgebras_to_Sets R :=
  adj_natisomR transf_multcmon_to_ComAlgebraK transf_ComAlgebra_to_multcmonK
    (adj_comp
       (adjoint_FreeComMonoid_forget_to_Sets)
       (adjoint_ComMonoidAlgebra_forget_to_ComMonoids R)).

End FixAdjunctionFreeComAlgebra.
End FreeComAlgebraAdjoint.
Abbreviation adjoint_FreeComAlgebra_forget_to_Sets :=
  FreeComAlgebraAdjoint.adjoint.


Section UniversalProperty.

Variable (R : ComRings).

Variables (E : Sets) (A : ComAlgebras R) (f : {hom[Sets] E -> A}).

Let Adj := adjoint_FreeComAlgebra_forget_to_Sets R.

Definition univmap_FreeComAlgebra :
  {hom[ComAlgebras R] {freecalg R[E]} -> A} := AdjointFunctors.hom_inv Adj f.

Lemma eta_FreeComAlgebraE i : AdjointFunctors.eta Adj E i = fcalg_gen R i.
Proof.
rewrite /= !HCompId /transf_from_multcmon /transf_from_multcmon_fun /=.
by rewrite !HIdComp /= !HCompId.
Qed.

Lemma univmap_FreeComAlgebraP i : univmap_FreeComAlgebra (fcalg_gen R i) = f i.
Proof.
rewrite -[RHS](AdjointFunctors.hom_invK Adj _ _ f i) /=; do 4 congr (_ _).
by rewrite -eta_FreeComAlgebraE.
Qed.

Lemma univmap_FreeComAlgebra_uniq (g : {hom[ComAlgebras R] {freecalg R[E]} -> A}) :
  (forall e : E, g (fcalg_gen R e) = f e) -> g =m= univmap_FreeComAlgebra.
Proof.
move=> eq; apply: (AdjointFunctors.hom_iso_inj Adj).
move=> e; rewrite AdjointFunctors.hom_invK -{}eq.
by have /= -> := eta_FreeComAlgebraE e.
Qed.

End UniversalProperty.


Section FunctorialityInRing.
Variable (R S : ComRings) (f : {rmorphism R -> S}) (E : Sets).

Definition homRing_FreeComAlgebra : {freecalg R[E]} -> {freecalg S[E]} :=
  @homRing_MonoidLAlgebra R S f (FreeComMonoid E).
HB.instance Definition _ := GRing.LRMorphism.on homRing_FreeComAlgebra.
Lemma homRing_FreeComAlgebraP i :
  homRing_FreeComAlgebra (fcalg_gen R i) = (fcalg_gen S i).
Proof. by rewrite /homRing_FreeComAlgebra homRing_MonoidLAlgebraP. Qed.
Lemma homRing_FreeComAlgebra_uniq
  (g : {lrmorphism {freecalg R[E]} -> {freecalg S[E]} | f \; *:%R }) :
  (forall e : E, g (fcalg_gen R e) = fcalg_gen S e)
  -> g =m= homRing_FreeComAlgebra.
Proof.
move=> eqg x; rewrite -(freecalgE x).
rewrite [LHS]linear_sum [RHS]linear_sum; apply: eq_bigr => m _.
rewrite !linearZ_LR !rmorph_prod /=; congr (_ *: _); apply: eq_bigr => e _.
by rewrite eqg homRing_FreeComAlgebraP.
Qed.

End FunctorialityInRing.

Section HomRingFreeComAlgebraFunctor.
Variables (E : Sets) (R S T : ComRings).

Fact homRing_FreeComAlgebra_ext (f g : {rmorphism R -> S}) :
  f =m= g ->
  homRing_FreeComAlgebra f (E := E) =m= homRing_FreeComAlgebra g (E := E).
Proof. exact: homRing_FreeLModule_ext. Qed.
Fact homRing_FreeComAlgebra_id :
  homRing_FreeComAlgebra (E := E) (R := R) idfun =m= idfun.
Proof. exact: homRing_FreeLModule_id. Qed.
Fact homRing_FreeComAlgebra_comp
  (f : {rmorphism R -> S}) (g : {rmorphism S -> T}) :
  homRing_FreeComAlgebra g (E := E) \@ homRing_FreeComAlgebra f (E := E)
  =m= homRing_FreeComAlgebra (g \o f) (E := E).
Proof. exact: homRing_FreeLModule_comp. Qed.

End HomRingFreeComAlgebraFunctor.


Section RingUniversalProperty.

Variable (R S : ComRings).

Variables (E : Sets) (A : ComAlgebras S)
  (fR : {hom[ComRings] R -> S})
  (fE : {hom[Sets] E -> forget_ComAlgebras_to_Sets S A}).

Let fRm := rmorph_of_ComRing fR.
Definition univmap_RingFreeComAlgebra : {freecalg R[E]} -> A :=
  lrmorphism_of_ComAlgebras (@univmap_FreeComAlgebra S E A fE)
    \o @homRing_FreeComAlgebra R S fRm E.
HB.instance Definition _ := GRing.RMorphism.on univmap_RingFreeComAlgebra.
Fact univmap_RingFreeComAlgebra_is_scalable :
  scalable_for (fRm \; *:%R) univmap_RingFreeComAlgebra.
Proof.
(* TODO : Big problem with locking *)
rewrite /univmap_RingFreeComAlgebra => r x.
by rewrite !compapp !linearZ_LR.
Qed.
HB.instance Definition _ :=
  GRing.isScalable.Build R {freecalg R[E]} A (fRm \; *:%R)
    univmap_RingFreeComAlgebra univmap_RingFreeComAlgebra_is_scalable.

Lemma univmap_RingFreeComAlgebraP i :
  univmap_RingFreeComAlgebra (fcalg_gen R i) = fE i.
Proof.
(* TODO : Big problem with locking *)
rewrite /univmap_RingFreeComAlgebra !compapp homRing_FreeComAlgebraP.
exact: univmap_FreeComAlgebraP.
Qed.

Lemma univmap_RingFreeComAlgebra_uniq
  (g : {lrmorphism {freecalg R[E]} -> A | fRm \; *:%R }) :
  (forall e : E, g (fcalg_gen R e) = fE e)
  -> g =m= univmap_RingFreeComAlgebra.
Proof.
move=> eqg a; rewrite -(freecalgE a).
rewrite [LHS]linear_sum [RHS]linear_sum; apply eq_bigr => m _.
rewrite !linearZ /=; congr (_ *: _).
rewrite !rmorph_prod; apply: eq_bigr => {m} e _ /=.
by rewrite eqg univmap_RingFreeComAlgebraP.
Qed.

End RingUniversalProperty.
