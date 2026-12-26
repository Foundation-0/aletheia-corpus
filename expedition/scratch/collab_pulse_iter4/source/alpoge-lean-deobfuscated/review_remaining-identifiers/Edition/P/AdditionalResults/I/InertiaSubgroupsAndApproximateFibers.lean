/- Reading edition
Defines the inertia-type subgroup of automorphisms fixing a tuple and nearly fixing
integral elements, a residual independence condition, and proposition statements
identifying nearby fibre points with inertia orbits and comparing local exponents.
-/

import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem is_integral_of_aut_fixing_generators {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def inertiaSubgroup6 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (is_integral_of_aut_fixing_generators h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (is_integral_of_aut_fixing_generators h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem mem_inertiaGroup_iff {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ inertiaSubgroup6 k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def ResiduallyIndependent (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace PolarizedDynamicalSystem
variable (S : PolarizedDynamicalSystem k)
def point2 (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def HasDivisorialValueCoverage (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.IsPrimeDivisor D' → D' ≤ D →
  IsValuationCenter O y D' → ∀ a ∈ S.kerFixedField y', ∃ (r : ℕ) (b : Ω), b ∈ S.kerFixedField y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end PolarizedDynamicalSystem

def NearbyFiberEqInertiaOrbit : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.GeneralPosition2 y → Algebra.IsAlgebraic (S.kerFixedField y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.localIterateFiber O l y = {w | ∃ τ ∈ inertiaSubgroup6 k O (S.map_mem2^[l] y), w = τ ∘ y}

def InertiaFixesIterateFiber : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k), S.ShiftChainCondition → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.GeneralPosition2 y → Algebra.IsAlgebraic (S.kerFixedField y) Ω → S.On2 y' → S.map_mem2^[l] y' = S.map_mem2^[l] y → IsValuationCenter O y D → Δ ∉ D → S.HasDivisorialValueCoverage y y' D →
  ∀ τ ∈ inertiaSubgroup6 k O y, τ ∘ y' = y'

def LocalExponentsAgree : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k), S.ShiftChainCondition → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.GeneralPosition2 y → Algebra.IsAlgebraic (S.kerFixedField y) Ω → S.On2 y' → S.map_mem2^[l] y' = S.map_mem2^[l] y → IsValuationCenter O y D →
  IsValuationCenter O y' D' → Δ ∉ D → Δ ∉ D' → S.HasDivisorialValueCoverage y y' D → S.HasDivisorialValueCoverage y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def ResidualIndependenceObstruction : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k), S.ShiftChainCondition → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.GeneralPosition2 y → Algebra.IsAlgebraic (S.kerFixedField y) Ω →
  (∀ σ ∈ G, ∃ l, S.map_mem2^[l] (σ ∘ y) = S.map_mem2^[l] y) → translateWitt (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), IsValuationCenter O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.map_mem2^[i] (σ ∘ y)) h) < 1 ∧ S.HasDivisorialValueCoverage y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.map_mem2^[i] y) h) = 1 ∧ ResiduallyIndependent O' (fixedField G) fun a => aeval y (w a)) → False

end
end BoundContext
