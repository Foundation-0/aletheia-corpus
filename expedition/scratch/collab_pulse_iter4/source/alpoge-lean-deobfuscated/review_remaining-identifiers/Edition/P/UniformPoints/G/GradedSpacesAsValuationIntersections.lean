/- Reading edition
Combines valuation constructions and graded space properties to characterize membership by
integrality at a family of valuations and a degree bound at infinity.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.W.WeightedGaussValuations
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.GaussValuations.C
open Polynomial WithZero UniformBounds2 UniformPoints2.C Set

theorem graded_mem_iff_valuation_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (dichotomy3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (coordBounds : UniformBounds2.localJacobianBoundProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hSq : UniformPoints2.W.SupportFromAdaptedValuations) : UniformPoints2.C.GradedSpanValuationDescription := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E hCoordData g hEvenForm μ
  have rr := fun m => ((weighted_section_properties k K hCoordData.fg σ z D hCoordData).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ weightedSections D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ gradedSectionSpan D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, hIDominates, hAlphaBound, hIOnMonomials⟩ := exists_degree_valuation_with_differential_bound g hCoordData hEvenForm
  have hIyEqExp : I y = exp 1 := by simpa using hIOnMonomials 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have hValuationLeIff : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, hIyEqExp, ← exp_nsmul, nsmul_one]
  have hIyInvEqExp : I y⁻¹ = exp (-1) := by rw [map_inv₀, hIyEqExp, exp_neg]
  refine ⟨{O | DominatesLocalSections E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ gradedSectionSpan D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨hIDominates, fun O h => h.1⟩,
    ⟨inv_ne_zero (hyPos hCoordData hEvenForm), q.lt_one_iff_lt_one.1 (by rw [hIyInvEqExp, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((le_exp_neg_one_of_lt_one2 (q.lt_one_iff_lt_one.2 l)).trans hIyInvEqExp.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (hValuationLeIff f c).2 (sp I _ c hIDominates.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [hIOnMonomials s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g hCoordData hEvenForm (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have hBoundAtPrime : ∀ P (u : σ → K) i, IsValuationAdaptedBasis k P u i → IsValuationUniformizer P (u i) → ∀ a π, IsValuationUniformizer P π → HasLogJacobianValuationBound D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, hWDominates, hDistLe, hWeights⟩ := cone2 g hCoordData hEvenForm hDualDerivations hAdaptedBasisProps d n (μ P)
    have hOverP := (hAdaptedBasisProps k K hCoordData.fg σ P u i d).1
    have t : ∀ s a π, IsValuationUniformizer P π → (HasLogJacobianValuationBound D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(coordBounds k K hCoordData.fg σ z D hCoordData P hOverP).2.1 u i _ _ _ d n, one_mul, ← map_pow, hWeights s a π r]
    exact (t _ a π r).2 ((hDistLe p a).trans (h _ ⟨hWDominates, fun c => sp W 1 c hWDominates.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P hOverP _ n)⟩))
  rw [aeval_eq_sum_support]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (hAlphaBound p a).trans ((hValuationLeIff _ c).1 l)
    rw [hIOnMonomials _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases dichotomy3 k K hCoordData.fg σ z D hCoordData P d with e | ⟨u, i, e, n⟩
  swap
  · exact hBoundAtPrime P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [heightConductorBound_zero_iff, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w hWDominates hDistLe using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (hDistLe j).elim (· ▸ this) (· ▸ inv_mem this))
    have := hCoordData.fin
    refine hSq k K hCoordData.fg σ z D hCoordData (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using hWDominates)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := hAdaptedBasisProps k K hCoordData.fg σ O u i t
    have := hBoundAtPrime O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [heightConductorBound_zero_iff, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end UniformPoints2.GaussValuations.C
