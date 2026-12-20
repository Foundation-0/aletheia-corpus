# PR 10 source statements

The five challenge files contain six intentional placeholders. The next six files give the internal rank definitions and the two terminal conversions. Each code block preserves the original file including comments. The copied sources are covered by the [repository license](SOURCE_LICENSE.txt).

## [lean/ComparatorChallenges/BSD.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/ComparatorChallenges/BSD.lean)

```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib

@[expose] public section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve.Affine

open HasseWeil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD : NumberField.WeakBSD E := by
  sorry

end Rat

end WeierstrassCurve.Affine
```

## [lean/ComparatorChallenges/ShaAV.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/ComparatorChallenges/ShaAV.lean)

```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The copied Mathlib source carries the following attribution:
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
module

public import Mathlib

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory

universe u v

/-- Classes whose restriction to every local Galois group vanishes. -/
noncomputable def tateShafarevich {K : Type u} {V : Type v} [Field K]
    (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker

end ContinuousCohomology

noncomputable section

namespace SAV

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- Abelian variety over a field. -/
structure AbVar (k : Type) [Field k] where
  sch : Over (Spec (.of k))
  [proper : IsProper sch.hom]
  [integral : GeometricallyIntegral sch.hom]
  [group : GrpObj sch]

attribute [instance] AbVar.proper AbVar.integral AbVar.group

/-- `Spec R` viewed as a scheme over `k`. -/
abbrev spec (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- `Spec` in schemes over `k`, on arrows. -/
def specMap (f : R →ₐ[k] S) : spec k S ⟶ spec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

namespace AbVar

variable (A : AbVar k)

instance : IsCommMonObj A.sch :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.sch

/-- Points of `A` over a `k`-algebra; additive notation. -/
def Point (R : Type) [CommRing R] [Algebra k R] : Type :=
  Additive (spec k R ⟶ A.sch)

instance : AddCommGroup (A.Point R) := by unfold Point; infer_instance

/-- Map of point groups induced by a `k`-algebra homomorphism. -/
def map (f : R →ₐ[k] S) : A.Point R →+ A.Point S where
  toFun P := Additive.ofMul (specMap f ≫ Additive.toMul P)
  map_zero' := MonObj.comp_one (M := A.sch) (specMap f)
  map_add' P Q := MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q)

local instance : TopologicalSpace (A.Point (AlgebraicClosure k)) := ⊥
local instance : DiscreteTopology (A.Point (AlgebraicClosure k)) := ⟨rfl⟩

/-- The natural Galois action on the geometric points with their discrete topology. -/
def galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup k) := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (A.map σ.toAlgHom).toIntLinearMap }
    map_one' := by
      ext P
      have h : specMap (AlgHom.id k (AlgebraicClosure k)) = 𝟙 _ :=
        (algSpec (.of k)).map_id (.op (CommAlgCat.of k (AlgebraicClosure k)))
      change specMap (AlgHom.id k (AlgebraicClosure k)) ≫ Additive.toMul P = Additive.toMul P
      rw [h, Category.id_comp]
    map_mul' σ τ := by
      ext P
      have h : specMap (σ.toAlgHom.comp τ.toAlgHom) =
          specMap σ.toAlgHom ≫ specMap τ.toAlgHom :=
        (algSpec (.of k)).map_comp (CommAlgCat.ofHom σ.toAlgHom).op (CommAlgCat.ofHom τ.toAlgHom).op
      change specMap (σ.toAlgHom.comp τ.toAlgHom) ≫ Additive.toMul P = _
      rw [h, Category.assoc]
      rfl }

open IsDedekindDomain NumberField

/-- The subgroup of the first continuous Galois cohomology group consisting of classes
whose restrictions vanish at every infinite and finite place. -/
def tateShafarevich [NumberField k] :
    AddSubgroup <| continuousCohomology 1 A.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace k ↦ v.Completion) A.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 k ↦ v.adicCompletion k) A.galoisRepresentation 1

theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) :
    Finite A.tateShafarevich := by
  sorry

end AbVar

end SAV
```

## [lean/ComparatorChallenges/ShaFiniteness.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/ComparatorChallenges/ShaFiniteness.lean)

```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The copied Mathlib source carries the following attribution:
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
module

public import Mathlib

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory

universe u v

/-- Classes whose restriction to every local Galois group vanishes. -/
noncomputable def tateShafarevich {K : Type u} {V : Type v} [Field K]
    (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker

end ContinuousCohomology

namespace WeierstrassCurve.Affine

open IsDedekindDomain _root_.NumberField

variable {K : Type*} [Field K] (W : Affine K)

local instance : TopologicalSpace (W⁄(AlgebraicClosure K)).Point := ⊥
local instance : DiscreteTopology (W⁄(AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- The natural Galois action on the geometric points with their discrete topology. -/
noncomputable def galoisRepresentation : TopRep ℤ <| Field.absoluteGaloisGroup K := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by ext P; cases P <;> rfl
    map_mul' σ τ := by ext P; cases P <;> rfl }

/-- The subgroup of the first continuous Galois cohomology group consisting of classes
whose restrictions vanish at every infinite and finite place. -/
noncomputable def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1

namespace Rat

/-- The Tate–Shafarevich group of an elliptic curve over ℚ is finite. -/
theorem finite_tateShafarevich (E : Affine ℚ) [E.IsElliptic] : Finite E.tateShafarevich := by
  sorry

end Rat

end WeierstrassCurve.Affine
```

## [lean/ComparatorChallenges/FunctionFieldBSD.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/ComparatorChallenges/FunctionFieldBSD.lean)

```lean
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

/-! # Birch and Swinnerton-Dyer over global function fields -/

@[expose] public section

set_option autoImplicit false

noncomputable section

-- Use the category instance from the solution's scheme definitions.
attribute [-instance] CategoryTheory.catToReflQuiver

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace OAI.ArithmeticGeometry.FunctionField

/-! ## Projectivity and line bundles -/

section Lines

variable {X Y : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in projective space (used with field base). -/
def Projective (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift f g)

/-!
We use line bundles defined by Zariski transition functions. For convenience
use one chart per point, containing that point.
-/

def germ {U : X.Opens} (s : Γ(X, U)ˣ) (x : X) (h : x ∈ U) :
    (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x h).hom.toMonoidHom s

structure Atlas (X : Scheme.{0}) where
  U (i : X) : X.Opens
  mem (i : X) : i ∈ U i
  /-- Frame j divided by frame i. -/
  g (i j : X) : Γ(X, U i ⊓ U j)ˣ

structure Line (X : Scheme.{0}) extends Atlas X where
  cocycle (i j k x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    germ (g i j) x ⟨hi,hj⟩ * germ (g j k) x ⟨hj,hk⟩ = germ (g i k) x ⟨hi,hk⟩

def Coboundary (a : Atlas X) : Prop :=
  ∃ u : ∀ i, Γ(X, a.U i)ˣ,
    ∀ i j x (hi : x ∈ a.U i) (hj : x ∈ a.U j),
      germ (a.g i j) x ⟨hi,hj⟩ = germ (u j) x hj / germ (u i) x hi

def restrictUnit {V U : X.Opens} (s : Γ(X, U)ˣ) (h : V ≤ U) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom s

/-- Tensor quotient on the common cover. -/
def ratio (L M : Line X) : Atlas X where
  U i := L.U i ⊓ M.U i
  mem i := ⟨L.mem i, M.mem i⟩
  g i j := restrictUnit (L.g i j) (inf_le_inf inf_le_left inf_le_left) /
    restrictUnit (M.g i j) (inf_le_inf inf_le_right inf_le_right)

def inverseImage (f : X ⟶ Y) (L : Line Y) : Atlas X where
  U i := f ⁻¹ᵁ L.U (f i)
  mem i := L.mem (f i)
  g i j := Units.map (f.app _).hom.toMonoidHom (L.g (f i) (f j))

/-- Picard group: specify the quotient by isomorphism, group law and pullback. -/
structure Picard where
  Pic (X : Scheme.{0}) : Type
  [group : ∀ X, AddCommGroup (Pic X)]
  pull {X Y : Scheme} (f : X ⟶ Y) : Pic Y →+ Pic X
  cl {X : Scheme} (L : Line X) : Pic X
  surj {X : Scheme} : Function.Surjective (@cl X)
  iso {X : Scheme} (L M : Line X) : cl L = cl M ↔ Coboundary (ratio L M)
  sub {X : Scheme} (L M : Line X) :
    ∃ N : Line X, N.toAtlas = ratio L M ∧ cl N = cl L - cl M
  pull_cl {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    ∃ M : Line X, M.toAtlas = inverseImage f L ∧ pull f (cl L) = cl M

attribute [instance] Picard.group

end Lines

/-! ## The base curve and its completions -/

section BaseCurve

structure Curve where
  k : Type
  [field : Field k]
  [finite : Finite k]
  X : Scheme.{0}
  π : X ⟶ Spec (.of k)
  smooth : Smooth π
  projective : Projective π
  connected : GeometricallyConnected π
  dim : Order.krullDim X = 1

attribute [instance] Curve.field Curve.finite

namespace Curve

variable (B : Curve)

def q := Nat.card B.k

structure Place where
  x : B.X
  closed : IsClosed ({x} : Set B.X)

variable {B}

def Place.q (v : B.Place) := Nat.card (B.X.residueField v.x)

abbrev Place.stalk (v : B.Place) := B.X.presheaf.stalk v.x

variable (B)

/-- Properties of the base curve. -/
class Good : Prop where
  integral : IsIntegral B.X
  noetherian : IsLocallyNoetherian B.X
  codim (v : B.Place) : Order.coheight v.x = 1
  finite (v : B.Place) : Finite (B.X.residueField v.x)

attribute [instance] Good.integral Good.noetherian

section
variable {B} [B.Good]

/-- Order at v of the given rational section (a times the generic frame). -/
def orderAt (L : Line B.X) (a : B.X.functionFieldˣ) (v : B.Place) : ℤ :=
  let η := genericPoint B.X
  have h : η ∈ L.U v.x :=
    ((genericPoint_spec B.X).specializes (show v.x ∈ Set.univ from trivial)).mem_open
      (L.U v.x).isOpen (L.mem _)
  B.X.ord ((a : B.X.functionField) * (germ (L.g v.x η) η ⟨h, L.mem _⟩).val) v.x

variable (B)

structure Degrees (P : Picard) where
  degree : P.Pic B.X → ℝ
  support (L : Line B.X) (a : B.X.functionFieldˣ) : {v : B.Place | orderAt L a v ≠ 0}.Finite
  log_normalization (L : Line B.X) (a : B.X.functionFieldˣ) :
    degree (P.cl L) = ∑ᶠ v : B.Place, Real.log v.q * (orderAt L a v : ℝ)

end

/-- The function field and its maps from the local rings. -/
class Generic extends Good B where
  K : Type
  [fieldK : Field K]
  η : Spec (.of K) ⟶ B.X
  incl (v : B.Place) : v.stalk →+* K

attribute [implicit_reducible, instance] Generic.fieldK

export Generic (K η)

/-- The function field and structure maps. -/
abbrev canonical [Good B] : Generic B where
  K := B.X.functionField
  η := B.X.fromSpecStalk (genericPoint B.X)
  incl _ := algebraMap _ _

variable [Generic B]

open IsLocalRing

/-- Completions: fraction fields of adic completions. -/
class Completions where
  Ohat (v : B.Place) : Type
  [ring (v : B.Place) : CommRing (Ohat v)]
  domain (v : B.Place) : IsDomain (Ohat v)
  completeIso (v : B.Place) :
    AdicCompletion (maximalIdeal v.stalk) v.stalk ≃+* Ohat v
  Kv (v : B.Place) : Type
  [field (v : B.Place) : Field (Kv v)]
  [algebra (v : B.Place) : Algebra (Ohat v) (Kv v)]
  fraction (v : B.Place) : IsFractionRing (Ohat v) (Kv v)
  localization (v : B.Place) : B.K →+* Kv v
  compatible (v : B.Place) (a : v.stalk) :
    localization v (Generic.incl v a) =
      algebraMap (Ohat v) (Kv v) (completeIso v (algebraMap _ _ a))

attribute [implicit_reducible, instance] Completions.ring Completions.field Completions.algebra

namespace Place

export Completions (Ohat localization)

variable {B} [B.Completions]

abbrev K (v : B.Place) := Completions.Kv v

end Place
end Curve

end BaseCurve

/-! ## Dual abelian varieties, Néron–Tate heights and regulators -/

section Heights

open MonoidalCategory CartesianMonoidalCategory MonObj Filter
open scoped Topology

/-- Abelian varieties: proper geometrically integral group varieties. -/
structure AV (K : Type) [Field K] where
  obj : Over (Spec (.of K))
  [group : GrpObj obj]
  [proper : IsProper obj.hom]
  [geom : GeometricallyIntegral obj.hom]

attribute [instance] AV.group AV.proper AV.geom

section Dual

variable {K : Type} [Field K] (P : Picard)
  (A D : AV K) {S T : Over (Spec (.of K))}

instance : IsCommMonObj A.obj :=
  isCommMonObj_of_isProper_of_geometricallyIntegral _

/-- Rational points. -/
abbrev AV.points := Additive (𝟙_ _ ⟶ A.obj)

/-- Algebraic triviality, used over algebraically closed fields. -/
def AlgTrivial (X : Over (Spec (.of K))) (L : P.Pic X.left) : Prop :=
  ∃ (T : Over (Spec (.of K))) (_ : IsSeparated T.hom)
    (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom)
    (_ : ConnectedSpace T.left)
    (F : P.Pic (X ⊗ T).left) (s t : 𝟙_ _ ⟶ T),
    P.pull (lift (𝟙 _) (toUnit X ≫ s)).left F = L ∧
    P.pull (lift (𝟙 _) (toUnit X ≫ t)).left F = 0

def reindex (f : S ⟶ T) :=
  P.pull (A.obj ◁ f).left

/-- A family of line classes on A, trivial along the zero section
and algebraically trivial on every geometric fibre. -/
def Family0 (L : P.Pic (A.obj ⊗ T).left) : Prop :=
  P.pull (lift (toUnit T ≫ η[A.obj]) (𝟙 T)).left L = 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : Spec (.of Ω) ⟶ Spec (.of K))
      (t : Over.mk i ⟶ T),
    AlgTrivial P (Over.mk (pullback.snd A.obj.hom i)) (reindex P A t L)

/-- D is the dual abelian variety, with Poincaré bundle L:
it represents the families above (addition corresponds to tensoring). -/
def Dual (L : P.Pic (A.obj ⊗ D.obj).left) : Prop :=
  Family0 P A L ∧
  (∀ (T : Over (Spec (.of K))) (F : P.Pic (A.obj ⊗ T).left),
    Family0 P A F → ∃! f : T ⟶ D.obj, reindex P A f L = F) ∧
  reindex P A μ[D.obj] L =
    reindex P A (fst _ _) L + reindex P A (snd _ _) L

end Dual

section Height

variable {B : Curve} [B.Generic]
  {P : Picard}
  (d : B.Degrees P)

/-- Proper model equipped with an extension of the line bundle. We allow
non-flat models. -/
structure Model (Y : Over (Spec (.of B.K))) (L : P.Pic Y.left) where
  obj : Over B.X
  proper : IsProper obj.hom
  inclusion : Y.left ⟶ obj.left
  generic : IsPullback inclusion Y.hom obj.hom B.η
  line : P.Pic obj.left
  extension : P.pull inclusion line = L

variable {Y : Over (Spec (.of B.K))} {L : P.Pic Y.left}

def Model.Extends (m : Model Y L) (p : 𝟙_ _ ⟶ Y) (s : 𝟙_ _ ⟶ m.obj) : Prop :=
  p.left ≫ m.inclusion = B.η ≫ s.left

def Model.height (m : Model Y L) (s : 𝟙_ _ ⟶ m.obj) : ℝ :=
  d.degree (P.pull s.left m.line)

variable (A D : AV B.K) (L : P.Pic (A.obj ⊗ D.obj).left)

/-- Canonical height pairing for the Poincaré bundle, via Weil heights
(model definition, natural logs). We use the sign for the bundle itself,
not its inverse; sign is immaterial for the absolute regulator. -/
structure NT (h : A.points →+ D.points →+ ℝ) : Prop where
  existence : Nonempty (Model (A.obj ⊗ D.obj) L)
  sections (m : Model (A.obj ⊗ D.obj) L) (p : 𝟙_ _ ⟶ A.obj ⊗ D.obj) :
    ∃! s, m.Extends p s
  limit (m : Model (A.obj ⊗ D.obj) L) (x : A.points) (y : D.points)
      (s : ℕ → (𝟙_ _ ⟶ m.obj)) :
    (∀ n, m.Extends (lift (n • x).toMul (n • y).toMul) (s n)) →
    Tendsto (fun n => m.height d (s n) / (n : ℝ)^2) atTop (𝓝 (h x y))

end Height

variable {K : Type} [Field K]

def AV.rank (A : AV K) := Module.finrank ℤ A.points

def AV.tor (A : AV K) := Submodule.torsion ℤ A.points

def BasisModTor (A : AV K) {n : ℕ} (x : Fin n → A.points) : Prop :=
  ∃ b : Module.Basis (Fin n) ℤ (A.points ⧸ A.tor), ∀ i, A.tor.mkQ (x i) = b i

/-- Absolute determinant (also for rank zero: empty determinant). -/
def Regulator (A D : AV K) (h : A.points →+ D.points →+ ℝ) (r : ℝ) : Prop :=
  ∃ (x : Fin A.rank → A.points) (y : Fin A.rank → D.points),
    BasisModTor A x ∧ BasisModTor D y ∧
    r = |(Matrix.of (fun i j => h (x i) (y j))).det|

end Heights

/-! ## Étale cohomology -/

section Et

open Abelian

abbrev EtSh (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

scoped instance (X : Scheme.{0}) : HasExt.{1} (EtSh X) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  have : IsGrothendieckAbelian.{1} (EtSh X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  infer_instance

variable {X Y : Scheme.{0}}

abbrev H (F : EtSh X) (i : ℕ) : Type 1 := Sheaf.H F i

def baseChange (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale.{0}) f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) f :=
    ⟨fun sq h => MorphismProperty.IsStableUnderBaseChange.of_isPullback sq h⟩
  MorphismProperty.Over.pullback (@Etale.{0}) ⊤ f

abbrev small (R : Type) [AddCommGroup R] : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift R)

-- Spell out the right adjoint used to construct the constant sheaf and its unit.
abbrev Const (X : Scheme.{0}) : AddCommGrpCat.{1} ⥤ EtSh X :=
  @constantSheaf _ _ _ _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)

def generator (M : AddCommGrpCat.{1}) (U : X.Etale) :
    M ⟶ ((Const X).obj M).obj.obj (op U) :=
  (@toSheafify _ _ X.smallEtaleTopology _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)
    ((Functor.const _).obj M)).app _

/-- Exact inverse image adjoint to pushforward, and canonical pull on constants. -/
structure InverseImage (f : X ⟶ Y) where
  [continuous : (baseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology]
  star : EtSh Y ⥤ EtSh X
  adj : star ⊣ (baseChange f).sheafPushforwardContinuous AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  [add : star.Additive]
  [lex : PreservesFiniteLimits star]
  [rex : PreservesFiniteColimits star]
  constant (M : AddCommGrpCat.{1}) : star.obj ((Const Y).obj M) ≅ (Const X).obj M
  canonical (M : AddCommGrpCat.{1}) (U : Y.Etale) :
    generator M U ≫ (adj.homEquiv _ _ (constant M).hom).hom.app (op U)
      = generator M ((baseChange f).obj U)

attribute [instance] InverseImage.add InverseImage.lex InverseImage.rex

variable {f : X ⟶ Y}

abbrev InverseImage.onSections (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (U : Y.Etale) :
    A.obj.obj (op U) ⟶ B.obj.obj (op ((baseChange f).obj U)) :=
  (p.adj.homEquiv _ _ a).hom.app (op U)

/-- Pullback on sheaf cohomology for a map of coefficients. -/
def InverseImage.pull (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (i : ℕ) (x : H A i) : H B i :=
  (Ext.mk₀ (p.constant (small ℤ)).inv).comp
    ((x.mapExactFunctor p.star).comp (Ext.mk₀ a) (add_zero i)) (zero_add i)

open scoped TensorProduct

set_option maxHeartbeats 1000000 in
/-- Ordinary inverse-limit convention at ℓ.

`F X n` will be the level ℓⁿ sheaf, either constant or roots of unity.
-/
structure Adic (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) where
  F (X : Scheme.{0}) (n : ℕ) : EtSh X
  lower (X : Scheme.{0}) (n : ℕ) : F X (n+1) ⟶ F X n
  invImage {X Y : Scheme} (f : X ⟶ Y) : InverseImage f
  coeff {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.obj (F Y n) ⟶ F X n

  /-- Integral adic cohomology. -/
  HZ (X : Scheme.{0}) : Type 1
  [group : ∀ X, AddCommGroup (HZ X)]
  [scalars : ∀ X, Module ℤ_[ℓ] (HZ X)]
  proj {X : Scheme} (n : ℕ) : HZ X →+ H (F X n) i
  smul {X : Scheme} (a : ℤ_[ℓ]) (n : ℕ) (x : HZ X) :
    proj n (a • x) = (a.toZModPow n).val • proj n x
  compat {X : Scheme} (x : HZ X) (n : ℕ) :
    Sheaf.H.map (lower X n) i (proj (n+1) x) = proj n x
  limit {X : Scheme} (y : ∀ n, H (F X n) i) :
    (∀ n, Sheaf.H.map (lower X n) i (y (n+1)) = y n) →
    ∃! x : HZ X, ∀ n, proj n x = y n

  pullZ {X Y : Scheme} (f : X ⟶ Y) : HZ Y →ₗ[ℤ_[ℓ]] HZ X
  pullZ_proj {X Y : Scheme} (f : X ⟶ Y) (x : HZ Y) (n : ℕ) :
    proj n (pullZ f x) = (invImage f).pull (coeff f n) i (proj n x)

attribute [instance] Adic.group Adic.scalars

variable {ℓ : ℕ} [Fact ℓ.Prime] {i : ℕ} (h : Adic ℓ i)

/-- Rational adic cohomology. -/
abbrev Adic.HQ (X : Scheme.{0}) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] h.HZ X

def Adic.pullQ (f : X ⟶ Y) : h.HQ Y →ₗ[ℚ_[ℓ]] h.HQ X :=
  (h.pullZ f).baseChange ℚ_[ℓ]

end Et

/-! ## The L-function via inertia invariants -/

section LSeries

attribute [-instance] instCommCStarAlgebraComplex RCLike.innerProductSpace
attribute [-instance] Module.Flat.isTorsionFree IsDomain.of_isSimpleRing

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Reduction (ℓ : ℕ) (n : ℕ) :
    small (ZMod (ℓ^(n+1))) ⟶ small (ZMod (ℓ^n)) :=
  AddCommGrpCat.uliftFunctor.map (X := AddCommGrpCat.of (ZMod (ℓ^(n+1))))
    (Y := AddCommGrpCat.of (ZMod (ℓ^n))) (AddCommGrpCat.ofHom
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n))).toAddMonoidHom)

/-- Adic H¹ (untwisted). -/
structure AdicOne (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 1 where
  iso (X : Scheme.{0}) (n : ℕ) :
    (Const X).obj (small (ZMod (ℓ^n))) ≅ F X n
  transition (X : Scheme.{0}) (n : ℕ) :
    (iso X (n+1)).hom ≫ lower X n = (Const X).map (Reduction ℓ n) ≫ (iso X n).hom
  canonical {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.map (iso Y n).hom ≫ coeff f n =
    ((invImage f).constant _).hom ≫ (iso X n).hom

variable {B : Curve} [B.Generic] [B.Completions]

namespace Curve.Place

variable (v : B.Place)

abbrev closure := AlgebraicClosure v.K

abbrev G := v.closure ≃ₐ[v.K] v.closure

abbrev integers := integralClosure v.Ohat v.closure

/-- σ^* on the residue field is an inverse to raising to m
(we use m=1 or q_v). Written using the maximal ideal in the local ring. -/
def ResidueAction (m : ℕ) (σ : v.G) : Prop :=
  ∀ x : v.integers, ∃ y : v.integers, y.val = σ x.val ∧ ¬ IsUnit (y^m - x)

def Inertia (σ : v.G) := v.ResidueAction 1 σ

def Geometric (σ : v.G) := v.ResidueAction v.q σ

scoped instance instAlgebraKK : Algebra B.K v.K := v.localization.toAlgebra

/-- Algebraic closure of K in the chosen local algebraic closure. -/
abbrev bar : Type := ↥(algebraicClosure B.K v.closure)

def onBar (σ : v.G) : v.bar ≃ₐ[B.K] v.bar :=
  algebraicClosure.algEquivOfAlgEquiv (σ.restrictScalars B.K)

variable (A : AV B.K)

abbrev geom :=
  pullback A.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap B.K v.bar)))

/-- id × Spec σ -/
def semi (σ : v.G) : v.geom A ⟶ v.geom A :=
  pullback.map _ _ _ _ (𝟙 _)
    (Spec.map (CommRingCat.ofHom (v.onBar σ).toRingEquiv.toRingHom))
    (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext x
      exact congrArg Subtype.val ((v.onBar σ).commutes x).symm)

def act (T : AdicOne ℓ) (σ : v.G) : Module.End ℚ_[ℓ] (T.HQ (v.geom A)) :=
  T.pullQ (v.semi A σ)

/-- Inertia invariants on geometric H¹. -/
def invSpace (T : AdicOne ℓ) : Submodule ℚ_[ℓ] (T.HQ (v.geom A)) where
  carrier := {x | ∀ σ, v.Inertia σ → v.act A T σ x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' c _ hx σ h := by rw [map_smul, hx σ h]

structure Setup : Prop where
  isAlgClosure : IsAlgClosure B.K v.bar
  localRing : IsLocalRing v.integers
  frobenius : ∃ σ, v.Geometric σ

/-- Local polynomial in rational coefficients with shifted variable.
For geometric Frobenius Φ on inertia invariants, it is det(1 - t/q_v Φ). -/
structure LocalPolynomial (T : AdicOne ℓ) (P : Polynomial ℚ) : Prop where
  finite : Module.Finite ℚ_[ℓ] (T.HQ (v.geom A))
  determinant (σ : v.G) (hσ : v.Geometric σ) :
    ∃ hs : ∀ x ∈ v.invSpace A T, v.act A T σ x ∈ v.invSpace A T,
      ∀ t : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval t =
        LinearMap.det (1 - (t/(v.q : ℚ_[ℓ])) • (v.act A T σ).restrict hs)

end Curve.Place

abbrev AllPrimes := ∀ (ℓ : ℕ) [Fact ℓ.Prime], AdicOne ℓ

def LocalPolynomials (T : AllPrimes) (A : AV B.K) (P : B.Place → Polynomial ℚ) : Prop :=
  ∀ (v : B.Place) (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : B.K) ≠ 0 →
    v.LocalPolynomial A (T ℓ) (P v)

/-- Evaluate at q^{1-s}. -/
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))

/-- L-function represented as a quotient. We only care about meromorphic
germs (values at zeros of the denominator are immaterial). -/
def L (B : Curve) (num den : Polynomial ℚ) (s : ℂ) : ℂ :=
  atShift B.q num s / atShift B.q den s

def Continuation (P : B.Place → Polynomial ℚ) (num den : Polynomial ℚ) : Prop :=
  den ≠ 0 ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (∀ v, atShift v.q (P v) s ≠ 0) ∧
    atShift B.q den s ≠ 0 ∧
    L B num den s ≠ 0 ∧
    HasProd (fun v => (atShift v.q (P v) s)⁻¹) (L B num den s)

end LSeries

/-! ## The Néron model and its volume -/

section Volume

open MonoidalCategory MonObj

variable {B : Curve} [B.Generic]

structure Neron (A : AV B.K) where
  obj : Over B.X
  [group : GrpObj obj]
  [comm : IsCommMonObj obj]
  smooth : Smooth obj.hom
  separated : IsSeparated obj.hom
  qc : QuasiCompact obj.hom
  incl : A.obj.left ⟶ obj.left
  generic : IsPullback incl A.obj.hom obj.hom B.η
  addition :
    pullback.map A.obj.hom A.obj.hom obj.hom obj.hom incl incl B.η
      generic.w.symm generic.w.symm ≫ μ[obj].left =
    μ[A.obj].left ≫ incl
  mapping (T : Scheme.{0}) (t : T ⟶ B.X) [Smooth t]
      (g : pullback t B.η ⟶ obj.left) :
    g ≫ obj.hom = pullback.fst t B.η ≫ t →
      ∃! f : T ⟶ obj.left, f ≫ obj.hom = t ∧ pullback.fst t B.η ≫ f = g

attribute [instance] Neron.group Neron.comm

section Lie

variable {X : Scheme.{0}}

abbrev Zar (X : Scheme.{0}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

scoped instance : HasExt.{0} (Zar X) :=
  have : IsGrothendieckAbelian.{0} (Zar X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  inferInstance

abbrev HZar (F : Zar X) (i : ℕ) : Type := Sheaf.H F i

abbrev thick {U : X.Opens} (h : IsAffineOpen U) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) (DualNumber Γ(X, U)))) ≫ h.fromSpec)

def thin (R : Type) [CommRing R] :
    Spec (.of R) ⟶ Spec (.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

/-- Lie algebra sheaf, as abelian sheaf.
Specify its sections over affine opens as dual-number points reducing to zero. -/
structure LieBundle (G : Over X) [GrpObj G] [IsCommMonObj G] where
  sheaf : Zar X
  tangent {U : X.Opens} (h : IsAffineOpen U) :
    sheaf.obj.obj (op U) →+ Additive (thick h ⟶ G)
  inj {U : X.Opens} (h : IsAffineOpen U) : Function.Injective (tangent h)
  image {U : X.Opens} (h : IsAffineOpen U) (p : thick h ⟶ G) :
    Additive.ofMul p ∈ Set.range (tangent h) ↔
    thin _ ≫ p.left = h.fromSpec ≫ η[G].left
  restriction {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : U ⟶ V) :
    ∃ f : DualNumber Γ(X, V) →+* DualNumber Γ(X, U),
      (∀ a, (f a).fst = X.presheaf.map i.op a.fst ∧
            (f a).snd = X.presheaf.map i.op a.snd) ∧
      ∀ s, (tangent hU (sheaf.obj.map i.op s)).toMul.left =
          Spec.map (CommRingCat.ofHom f) ≫ (tangent hV s).toMul.left

end Lie

namespace Component

variable {X S : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ S) (s : Spec (.of k) ⟶ S)

abbrev geomPt :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ s

abbrev geom := pullback p (geomPt s)

def aut (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : geom p s ⟶ geom p s :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (𝟙 S) (by simp) (by
      rw [Category.comp_id, geomPt, ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact (σ.commutes x).symm)

/-- Galois-fixed geometric connected components. -/
def Fixed : Type :=
  {c : _root_.ConnectedComponents (geom p s) //
    ∀ σ (x : geom p s), _root_.ConnectedComponents.mk x = c →
      _root_.ConnectedComponents.mk (aut p s σ x) = c}

end Component

variable {A : AV B.K}

def Neron.c (M : Neron A) (v : B.Place) : ℕ :=
  Nat.card (Component.Fixed M.obj.hom (B.X.fromSpecResidueField v.x))

structure VolumeData (M : Neron A) where
  lie : LieBundle M.obj
  /-- Cohomology dimensions: we specify via cardinality q^dim. -/
  dim (i : ℕ) : ℕ
  card (i : ℕ) : Nat.card (HZar lie.sheaf i) = B.q ^ dim i
  high (i : ℕ) : 1 < i → dim i = 0
  components (v : B.Place) : M.c v ≠ 0
  support : {v : B.Place | M.c v ≠ 1}.Finite

/-- Euler characteristic of Lie M. -/
def VolumeData.χ {M : Neron A} (v : VolumeData M) : ℤ :=
  (v.dim 0 : ℤ) - v.dim 1

end Volume

/-! ## Birch and Swinnerton-Dyer -/

section Birch

open Filter MonoidalCategory MonObj
open scoped Topology

variable {B : Curve} [B.Generic] [B.Completions] (A : AV B.K)

abbrev Curve.Place.map (v : B.Place) : Spec (.of v.K) ⟶ Spec (.of B.K) :=
  Spec.map (CommRingCat.ofHom v.localization)

/-- The sheaf on the small étale site represented by A after base change. -/
structure Represented {S : Scheme.{0}} (i : S ⟶ Spec (.of B.K)) where
  sheaf : EtSh S
  sections (U : S.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive (Over.mk (U.hom ≫ i) ⟶ A.obj)
  res {U V : S.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul.left =
      f.left ≫ (sections V s).toMul.left

/-- Set up restriction maps. -/
structure Restrictions where
  globalA : Represented A (𝟙 _)
  localA (v : B.Place) : Represented A v.map
  inverseImage (v : B.Place) : InverseImage v.map
  coeff (v : B.Place) :
    (inverseImage v).star.obj globalA.sheaf ⟶ (localA v).sheaf
  canonical (v : B.Place) (U : (Spec (.of B.K)).Etale)
      (s : globalA.sheaf.obj.obj (op U)) :
    ((localA v).sections _ ((inverseImage v).onSections (coeff v) U s)).toMul.left =
      pullback.fst U.hom v.map ≫ (globalA.sections U s).toMul.left

  restriction (v : B.Place) : H globalA.sheaf 1 →+ H (localA v).sheaf 1
  pull (v : B.Place) (x : H globalA.sheaf 1) :
    restriction v x = (inverseImage v).pull (coeff v) 1 x

/-- Kernel of global to local. -/
abbrev Sha (R : Restrictions A) : AddSubgroup (H R.globalA.sheaf 1) :=
  ⨅ v, (R.restriction v).ker

/-- The predicted leading coefficient. -/
def formula (R : Restrictions A) (D : AV B.K) (reg : ℝ)
    (M : Neron A) (V : VolumeData M) : ℝ :=
  (((Nat.card (Sha A R) : ℝ) * reg) /
    ((Nat.card A.tor : ℝ) * (Nat.card D.tor : ℝ))) *
    (B.q : ℝ) ^ V.χ *
    ∏ᶠ v : B.Place, (M.c v : ℝ)

/-- Full Birch and Swinnerton-Dyer for every abelian variety over a global function field,
including finiteness of Sha, the rank identity and the leading coefficient at one. -/
theorem Comparator.birch_swinnerton_dyer :
    ∃ (P : Picard) (T : AllPrimes), ∀ B : Curve, ∃ _ : B.Good,
      letI : B.Generic := B.canonical
      ∃ (_ : B.Completions) (d : B.Degrees P),
        (∀ v : B.Place, v.Setup) ∧
        ∀ A : AV B.K, ∃ (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M),
          Finite (Sha A R) ∧
          Module.Finite ℤ A.points ∧
          Finite A.tor ∧
          (∃ D F, Dual P A D F) ∧
          (∀ D F, Dual P A D F →
            A.rank = D.rank ∧
            (∃! h, NT d A D F h) ∧
            (∀ h, NT d A D F h → ∃! reg, Regulator A D h reg)) ∧
          Nonempty (Neron A) ∧
          (∃! pol, LocalPolynomials T A pol) ∧
          (∀ pol, LocalPolynomials T A pol → ∃ num den, Continuation pol num den) ∧
          ∀ D F, Dual P A D F →
          ∀ h, NT d A D F h →
          ∀ reg, Regulator A D h reg →
          ∀ pol, LocalPolynomials T A pol →
          ∀ num den, Continuation pol num den →
          ∀ M : Neron A,
            let f := L B num den
            let c : ℂ := formula A R D reg M (V M)
            Meromorphic f ∧
            meromorphicOrderAt f 1 = A.rank ∧
            c ≠ 0 ∧ Tendsto (fun s => f s / (s - 1)^A.rank) (𝓝[≠] 1) (𝓝 c) := by
  sorry

end Birch

end OAI.ArithmeticGeometry.FunctionField
```

## [lean/ComparatorChallenges/TateDivisorsSurface.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/ComparatorChallenges/TateDivisorsSurface.lean)

```lean
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

/-! # The Tate conjecture for divisors on smooth projective surfaces over finite fields -/

@[expose] public section

set_option autoImplicit false

noncomputable section

-- Use the category instance from the solution's scheme definitions.
attribute [-instance] CategoryTheory.catToReflQuiver

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace OAI.ArithmeticGeometry.FunctionField

/-! ## Projectivity and line bundles -/

section Lines

variable {X Y : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in projective space (used with field base). -/
def Projective (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift f g)

/-!
We use line bundles defined by Zariski transition functions. For convenience
use one chart per point, containing that point.
-/

def germ {U : X.Opens} (s : Γ(X, U)ˣ) (x : X) (h : x ∈ U) :
    (X.presheaf.stalk x)ˣ :=
  Units.map (X.presheaf.germ U x h).hom.toMonoidHom s

structure Atlas (X : Scheme.{0}) where
  U (i : X) : X.Opens
  mem (i : X) : i ∈ U i
  /-- Frame j divided by frame i. -/
  g (i j : X) : Γ(X, U i ⊓ U j)ˣ

structure Line (X : Scheme.{0}) extends Atlas X where
  cocycle (i j k x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    germ (g i j) x ⟨hi,hj⟩ * germ (g j k) x ⟨hj,hk⟩ = germ (g i k) x ⟨hi,hk⟩

def Coboundary (a : Atlas X) : Prop :=
  ∃ u : ∀ i, Γ(X, a.U i)ˣ,
    ∀ i j x (hi : x ∈ a.U i) (hj : x ∈ a.U j),
      germ (a.g i j) x ⟨hi,hj⟩ = germ (u j) x hj / germ (u i) x hi

def restrictUnit {V U : X.Opens} (s : Γ(X, U)ˣ) (h : V ≤ U) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom s

/-- Tensor quotient on the common cover. -/
def ratio (L M : Line X) : Atlas X where
  U i := L.U i ⊓ M.U i
  mem i := ⟨L.mem i, M.mem i⟩
  g i j := restrictUnit (L.g i j) (inf_le_inf inf_le_left inf_le_left) /
    restrictUnit (M.g i j) (inf_le_inf inf_le_right inf_le_right)

def inverseImage (f : X ⟶ Y) (L : Line Y) : Atlas X where
  U i := f ⁻¹ᵁ L.U (f i)
  mem i := L.mem (f i)
  g i j := Units.map (f.app _).hom.toMonoidHom (L.g (f i) (f j))

/-- Picard group: specify the quotient by isomorphism, group law and pullback. -/
structure Picard where
  Pic (X : Scheme.{0}) : Type
  [group : ∀ X, AddCommGroup (Pic X)]
  pull {X Y : Scheme} (f : X ⟶ Y) : Pic Y →+ Pic X
  cl {X : Scheme} (L : Line X) : Pic X
  surj {X : Scheme} : Function.Surjective (@cl X)
  iso {X : Scheme} (L M : Line X) : cl L = cl M ↔ Coboundary (ratio L M)
  sub {X : Scheme} (L M : Line X) :
    ∃ N : Line X, N.toAtlas = ratio L M ∧ cl N = cl L - cl M
  pull_cl {X Y : Scheme} (f : X ⟶ Y) (L : Line Y) :
    ∃ M : Line X, M.toAtlas = inverseImage f L ∧ pull f (cl L) = cl M

attribute [instance] Picard.group

end Lines

/-! ## Étale cohomology -/

section Et

open Abelian

abbrev EtSh (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

scoped instance (X : Scheme.{0}) : HasExt.{1} (EtSh X) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  have : IsGrothendieckAbelian.{1} (EtSh X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  infer_instance

variable {X Y : Scheme.{0}}

abbrev H (F : EtSh X) (i : ℕ) : Type 1 := Sheaf.H F i

def baseChange (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale.{0}) f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) f :=
    ⟨fun sq h => MorphismProperty.IsStableUnderBaseChange.of_isPullback sq h⟩
  MorphismProperty.Over.pullback (@Etale.{0}) ⊤ f

abbrev small (R : Type) [AddCommGroup R] : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift R)

-- Spell out the right adjoint used to construct the constant sheaf and its unit.
abbrev Const (X : Scheme.{0}) : AddCommGrpCat.{1} ⥤ EtSh X :=
  @constantSheaf _ _ _ _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)

def generator (M : AddCommGrpCat.{1}) (U : X.Etale) :
    M ⟶ ((Const X).obj M).obj.obj (op U) :=
  (@toSheafify _ _ X.smallEtaleTopology _ _
    (show (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).IsRightAdjoint from inferInstance)
    ((Functor.const _).obj M)).app _

/-- Exact inverse image adjoint to pushforward, and canonical pull on constants. -/
structure InverseImage (f : X ⟶ Y) where
  [continuous : (baseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology]
  star : EtSh Y ⥤ EtSh X
  adj : star ⊣ (baseChange f).sheafPushforwardContinuous AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  [add : star.Additive]
  [lex : PreservesFiniteLimits star]
  [rex : PreservesFiniteColimits star]
  constant (M : AddCommGrpCat.{1}) : star.obj ((Const Y).obj M) ≅ (Const X).obj M
  canonical (M : AddCommGrpCat.{1}) (U : Y.Etale) :
    generator M U ≫ (adj.homEquiv _ _ (constant M).hom).hom.app (op U)
      = generator M ((baseChange f).obj U)

attribute [instance] InverseImage.add InverseImage.lex InverseImage.rex

variable {f : X ⟶ Y}

abbrev InverseImage.onSections (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (U : Y.Etale) :
    A.obj.obj (op U) ⟶ B.obj.obj (op ((baseChange f).obj U)) :=
  (p.adj.homEquiv _ _ a).hom.app (op U)

/-- Pullback on sheaf cohomology for a map of coefficients. -/
def InverseImage.pull (p : InverseImage f) {A : EtSh Y} {B : EtSh X}
    (a : p.star.obj A ⟶ B) (i : ℕ) (x : H A i) : H B i :=
  (Ext.mk₀ (p.constant (small ℤ)).inv).comp
    ((x.mapExactFunctor p.star).comp (Ext.mk₀ a) (add_zero i)) (zero_add i)

open scoped TensorProduct

set_option maxHeartbeats 1000000 in
/-- Ordinary inverse-limit convention at ℓ.

`F X n` will be the level ℓⁿ sheaf, either constant or roots of unity.
-/
structure Adic (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) where
  F (X : Scheme.{0}) (n : ℕ) : EtSh X
  lower (X : Scheme.{0}) (n : ℕ) : F X (n+1) ⟶ F X n
  invImage {X Y : Scheme} (f : X ⟶ Y) : InverseImage f
  coeff {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.obj (F Y n) ⟶ F X n

  /-- Integral adic cohomology. -/
  HZ (X : Scheme.{0}) : Type 1
  [group : ∀ X, AddCommGroup (HZ X)]
  [scalars : ∀ X, Module ℤ_[ℓ] (HZ X)]
  proj {X : Scheme} (n : ℕ) : HZ X →+ H (F X n) i
  smul {X : Scheme} (a : ℤ_[ℓ]) (n : ℕ) (x : HZ X) :
    proj n (a • x) = (a.toZModPow n).val • proj n x
  compat {X : Scheme} (x : HZ X) (n : ℕ) :
    Sheaf.H.map (lower X n) i (proj (n+1) x) = proj n x
  limit {X : Scheme} (y : ∀ n, H (F X n) i) :
    (∀ n, Sheaf.H.map (lower X n) i (y (n+1)) = y n) →
    ∃! x : HZ X, ∀ n, proj n x = y n

  pullZ {X Y : Scheme} (f : X ⟶ Y) : HZ Y →ₗ[ℤ_[ℓ]] HZ X
  pullZ_proj {X Y : Scheme} (f : X ⟶ Y) (x : HZ Y) (n : ℕ) :
    proj n (pullZ f x) = (invImage f).pull (coeff f n) i (proj n x)

attribute [instance] Adic.group Adic.scalars

variable {ℓ : ℕ} [Fact ℓ.Prime] {i : ℕ} (h : Adic ℓ i)

/-- Rational adic cohomology. -/
abbrev Adic.HQ (X : Scheme.{0}) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] h.HZ X

def Adic.pullQ (f : X ⟶ Y) : h.HQ Y →ₗ[ℚ_[ℓ]] h.HQ X :=
  (h.pullZ f).baseChange ℚ_[ℓ]

end Et

section Tate

attribute [-instance] Module.Flat.isTorsionFree IsDomain.of_isSimpleRing

open Abelian
open scoped TensorProduct

variable {X Y : Scheme.{0}}

def unitMap (f : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

def et (U : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk _ U.ι inferInstance

def leEt {U V : X.Opens} (h : U ≤ V) : et U ⟶ et V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

def etUnit {U : X.Opens} : Γ(X, U)ˣ →* Γ((et U).left, ⊤)ˣ :=
  Units.map (U.ι.appLE U ⊤ (by simp)).hom.toMonoidHom

structure Gm (X : Scheme.{0}) where
  sheaf : EtSh X
  sections (U : X.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive Γ(U.left, ⊤)ˣ
  res {U V : X.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul = unitMap f.left (sections V s).toMul

/-- An extension representing the line in H¹(G_m).
Lifts of 1 differ by the transition functions. -/
structure Extension (g : Gm X) (L : Line X) where
  E : EtSh X
  incl : g.sheaf ⟶ E
  proj : E ⟶ (Const X).obj (small ℤ)
  zero : incl ≫ proj = 0
  ses : (ShortComplex.mk incl proj zero).ShortExact
  lift (i : X) : E.obj.obj (op (et (L.U i)))
  one (i : X) : proj.hom.app _ (lift i) = generator (small ℤ) _ ⟨1⟩
  diff (i j : X) :
    E.obj.map (leEt (inf_le_right (a := L.U i))).op (lift j) -
      E.obj.map (leEt inf_le_left).op (lift i) =
    incl.hom.app _ ((g.sections _).symm (.ofMul (etUnit (L.g i j))))

/-- Adic H² with Tate twist 1, and divisor cycle class (first Chern
class) defined using Kummer short exact sequences. -/
structure Kummer (P : Picard) (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 2 where
  g (X : Scheme.{0}) : Gm X
  incl (X : Scheme.{0}) (n : ℕ) : F X n ⟶ (g X).sheaf
  zero (X : Scheme.{0}) (n : ℕ) :
    incl X n ≫ (ℓ^n • 𝟙 _) = 0
  mono (X : Scheme.{0}) (n : ℕ) : Mono (incl X n)
  kernel (X : Scheme.{0}) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).Exact
  ses {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).ShortExact
  transition (X : Scheme.{0}) (n : ℕ) :
    lower X n ≫ incl X n = ℓ • incl X (n+1)
  canonical {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) (U : Y.Etale)
      (s : (F Y n).obj.obj (op U)) :
    ((g X).sections _ ((incl X n).hom.app _
        ((invImage f).onSections (coeff f n) U s))).toMul =
      unitMap (pullback.fst U.hom f)
        ((g Y).sections U ((incl Y n).hom.app _ s)).toMul

  picIso (X : Scheme.{0}) : P.Pic X ≃+ H (g X).sheaf 1
  picIso_cl {X : Scheme} (L : Line X) :
    ∃ e : Extension (g X) L, picIso X (P.cl L) = e.ses.extClass

  c1 {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) : P.Pic X →+ HZ X
  c1_proj {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (x : P.Pic X) (n : ℕ) :
    proj n (c1 h x) = (picIso X x).comp (ses h n).extClass rfl

-- Geometric base change and Galois action

variable {k : Type} [Field k] (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]

abbrev bar :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

variable {Ω}

/-- id × Spec σ -/
def galMap (σ : Gal(Ω/k)) : bar f Ω ⟶ bar f Ω :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (𝟙 _)
    (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp]
        congr 1
        ext x
        exact (σ.commutes x).symm)

/-- Geometric Frobenius: inverse q-power. -/
def geometric (k Ω : Type) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] :
    Gal(Ω/k) :=
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {P : Picard}

include f in
omit [Fact ℓ.Prime] in
lemma unit (h : (ℓ : k) ≠ 0) : IsUnit (ℓ : Γ(X, ⊤)) := by
  simpa using (isUnit_iff_ne_zero.mpr h).map
    (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)

def Kummer.c1Q (T : Kummer P ℓ) (h : IsUnit (ℓ : Γ(X, ⊤))) :
    P.Pic X →+ T.HQ X :=
  (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] _ 1).toAddMonoidHom.comp (T.c1 h)

variable (Ω)

/-- Integral cycle class map to geometric cohomology. -/
def cycleZ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℤ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℤ_[ℓ]] T.HZ (bar f Ω) :=
  T.pullZ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℤ_[ℓ] (T.c1 (unit f h)).toIntLinearMap

/-- Rational cycle class map to geometric cohomology. -/
def cycleQ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℚ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℚ_[ℓ]] T.HQ (bar f Ω) :=
  T.pullQ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℚ_[ℓ] (T.c1Q (unit f h)).toIntLinearMap

/-- Rational divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℚ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x} := by
  sorry

/-- Integral divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℤ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface_integral :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleZ f Ω T h) =
      {x | T.pullZ (galMap f (geometric k Ω)) x = x} := by
  sorry

end Tate

end OAI.ArithmeticGeometry.FunctionField
```

## [lean/OAI/NumberTheory/EllipticRank/Statement.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/EllipticRank/Statement.lean)

```lean
module
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/- This statement uses Mathlib’s Weierstrass curves and `analyticOrderAt`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.EllipticRank

variable (E : WeierstrassCurve ℚ)

/-- Rank of E(ℚ): we use directly Mathlib's group `E.toAffine.Point` (including
the point at infinity), as a ℤ-module. -/
def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- Euler factor: evaluate Mathlib's local polynomial at p^(−s), then invert.

`WeierstrassCurve.localPolynomial` uses a minimal model over ℤₚ after
base change to ℚₚ. At good reduction the polynomial is
1 − aₚX + pX², with aₚ = p + 1 − the point count over the residue field.
At bad reduction it is respectively 1 − X (split multiplicative),
1 + X (nonsplit multiplicative) or 1 (additive). -/
def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- L is the Hasse–Weil L-function, characterized as the entire
continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- **Upper**. -/
def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

end OAI.NumberTheory.EllipticRank
```

## [lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean)

```lean
module
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open Filter
open scoped Topology

namespace HW

variable (E : WeierstrassCurve ℚ)

/-- Rank of E(ℚ) (cardinal-valued so we need not assume finite generation).
`Point` includes the point at infinity. -/
noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- The Euler factor at a rational prime; using mathlib's local polynomial over ℚₚ,
which uses a minimal Weierstrass model, Frobenius trace by point counting in
good reduction, and split multiplicative / multiplicative reduction tests in
bad reduction. -/
noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- The Euler product in its half-plane of absolute convergence. -/
def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- L is the Hasse–Weil L-function: entire continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

/-- Λ is the completed L-function, with its functional equation.
We quantify over conductor candidates as there is no need to compute the conductor.
The normalization on Re s > 0 suffices by analytic continuation. -/
def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

/-- Rank inequality, including finiteness of the order at 1. -/
def RankBound : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

/-- Elliptic RH: every zero of the completed function is on the line Re s = 1. -/
def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

/-- Direct radial/right half-plane formulation. -/
def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

end HW

/-- The arithmetic branch. -/
def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    HW.RankBound E ∧ HW.EllipticRH E ∧ HW.Radial E

def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ

end OAI.NumberTheory.RankCircuits
```

## [lean/OAI/NumberTheory/BSD/Statement.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/BSD/Statement.lean)

```lean
module
public import OAI.NumberTheory.EllipticRank.Statement

/-!
# The rank form of Birch and Swinnerton-Dyer over the rationals

The point group, Euler factors at all primes and entire continuation come from
the frozen EllipticRank statement. Both ranks are compared with a finite natural
number. In particular no conversion can turn an infinite order into zero.
-/

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD

/-- The rank identity, including existence and uniqueness of the L-function. -/
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)

/-- A sufficient form of the new direction on the same curve and L-function. -/
def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ EllipticRank.pointRank E

end OAI.NumberTheory.BSD
```

## [lean/OAI/NumberTheory/BSD/RADCOM/HasOrder.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/BSD/RADCOM/HasOrder.lean)

```lean
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.EllipticRank.Statement

/-!
# Analytic rank input for short models
We use a short integral model internally. When using its analytic order,
we can always refer back to the L-function of the original model, in order
to prove a theorem about precisely that L-function and its Euler factors.
Thus there is no need to transport the factors at finitely many bad primes
across a change of variables unless convenient.
-/

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = W.weier ℚ)
    (L : ℂ → ℂ), OAI.NumberTheory.EllipticRank.IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ), 0 < a → HasOrder W a →
    ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end OAI.NumberTheory.BSD.RADCOM
```

## [lean/OAI/NumberTheory/BSD/Assembly.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/BSD/Assembly.lean)

```lean
module
public import OAI.NumberTheory.BSD.Statement

set_option autoImplicit false
namespace OAI.NumberTheory.BSD

/-- The two rank bounds suffice. Supply both proofs at final assembly. -/
public theorem of_bounds (upper : EllipticRank.Upper) (lower : Lower) : MainStatement := by
  intro E hE
  obtain ⟨unique, bound⟩ := upper E hE
  refine ⟨unique, ?_⟩
  intro L hL
  obtain ⟨a, ha, hr⟩ := (bound L hL).2
  exact ⟨a, ha, le_antisymm hr (lower E hE L hL a (le_of_eq ha.symm))⟩

end OAI.NumberTheory.BSD
```

## [lean/OAI/NumberTheory/BSD/WeakBSD.lean](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/BSD/WeakBSD.lean)

```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib
import OAI.NumberTheory.BSD.RADCOM
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof

namespace OAI.NumberTheory.BSD

open RankCircuits.XL.Classic Transcendence.Modularity

/-- The matching local polynomials determine all coefficients of Mathlib's L-series. -/
private theorem atlas_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (n : ℕ) : E.LFunction n = A.coeff n := by
  have hpair (q : Nat.Primes) : EC.pair E q = (A.trace q, A.det q) := by
    have h := hp q
    rw [EC.localPolynomial_eq, Atlas.poly] at h
    have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
    have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
    exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)
  have he : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) = euler A.trace A.det := by
    refine (eq_euler_iff ..).2 ⟨A.coeff_one, ?_⟩
    intro q m
    simp only [ArithmeticFunction.coe_mk, A.coeff_rec q m, mul_ite, mul_zero, sub_add_cancel]
  rw [EC.LFunction_eq]
  simp only [hpair]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n) he.symm

private theorem lSeries_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction E L) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = E.LSeries s := by
  obtain ⟨A, _, hp⟩ := RankCircuits.LT.modularity E inferInstance
  apply (hL.2 s hs).unique
  change HasProd (EllipticRank.localFactor E s) (LSeries (fun n => (E.LFunction n : ℂ)) s)
  unfold EllipticRank.localFactor
  simp_rw [hp, atlas_coeff E A hp]
  exact A.euler hs

end OAI.NumberTheory.BSD

@[expose] public section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve.Affine

open HasseWeil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD : NumberField.WeakBSD E := by
  obtain ⟨hex, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  obtain ⟨L, hL, _⟩ := hex
  obtain ⟨a, ha, hr⟩ := hrank L hL
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, OAI.NumberTheory.BSD.lSeries_eq E hL⟩, ?_⟩
  change Module.rank ℤ E.Point = (a : Cardinal) at hr
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
  rfl

end Rat

end WeierstrassCurve.Affine
```

