/- Reading edition
Defines curve function fields over algebraically closed characteristic zero fields, places
as valuation subrings, orders, Laurent expansions, divisors, Riemann–Roch spaces, regular
differentials, genus, frames with derivations, and restriction or transport of places.
-/

import Mathlib

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

class IsCurveFunctionField (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  isAlgClosed2 : IsAlgClosed k
  charZero3 : CharZero k
  exists_transcendental5 : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure Place5 (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  algebraMapMem : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace Place5

variable (P : Place5 k F)

noncomputable def idealOrder2 (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def order3 (a : F) : ℤ :=
  if a ∈ P.R then (P.idealOrder2 a : ℤ) else -(P.idealOrder2 a⁻¹ : ℤ)

def OrderAtLeast3 (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.order3 a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def uniformizer5 : F :=
  if h : ∃ z : F, P.order3 z = 1 then Classical.choose h else 0

noncomputable def normalizedTail (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.order3 f))
  | n + 1 => (normalizedTail z f n - algebraMap k F (P.val (normalizedTail z f n))) / z

noncomputable def laurentCoeff (z : F) (i : ℤ) (f : F) : k :=
  if i < P.order3 f then 0 else P.val (P.normalizedTail z f (i - P.order3 f).toNat)

noncomputable def laurentExpansion (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.laurentCoeff z i f).IsPWO then ⟨fun i => P.laurentCoeff z i f, h⟩ else 0

end Place5

abbrev Divisor2 (k F : Type) [Field k] [Field F] [Algebra k F] := Place5 k F →₀ ℤ

namespace Divisor2

def indexWeight (D : Divisor2 k F) : ℤ := D.sum fun _ n => n

noncomputable def ofFunctionOrZero (φ : Place5 k F → ℤ) : Divisor2 k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end Divisor2

noncomputable def principalDivisor (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    Divisor2 k F :=
  Divisor2.ofFunctionOrZero fun P : Place5 k F => P.order3 f

noncomputable def riemannRochSpace2 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : Divisor2 k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) f}

noncomputable def regularDifferentials4 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : Place5 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def genus2 (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (regularDifferentials4 k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : Divisor2 k F :=
  Divisor2.ofFunctionOrZero fun P : Place5 k F => -(P.order3 (Φ.D P.uniformizer5))

noncomputable def R (n : ℤ) (E : Divisor2 k F) : Submodule k F :=
  riemannRochSpace2 k (n • Φ.K + E)

noncomputable def residue4 (P : Place5 k F) (f : F) : k :=
  P.laurentCoeff P.uniformizer5 (-1) (f / Φ.D P.uniformizer5)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem comap_valuation_subring_ne_top [FiniteDimensional F E] (Q : Place5 k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def Place5.le_ack_five_factorial_add (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place5 k E) : Place5 k F where
  R := Q.R.comap (algebraMap F E)
  algebraMapMem c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.algebraMapMem c
  ne_top := comap_valuation_subring_ne_top Q

noncomputable def Place5.ramificationIndex (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place5 k E) : ℕ :=
  (Q.order3 (algebraMap F E (Q.le_ack_five_factorial_add F).uniformizer5)).toNat

end Ext

structure SemilinearFieldIso (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def Place5.mapPlace {F' : Type} [Field F'] [Algebra k F'] (φ : SemilinearFieldIso k F F') (P : Place5 k F) :
    Place5 k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  algebraMapMem c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.algebraMapMem (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end ArithmeticCore.ValuedFunctionFields
