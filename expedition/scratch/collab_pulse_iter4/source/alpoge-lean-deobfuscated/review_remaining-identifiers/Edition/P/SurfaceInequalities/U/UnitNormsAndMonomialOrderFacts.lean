/- Reading edition
Proves ultrametric behavior of unit-ball norms on spans, realizability of norm values by
scalars, strict-order properties induced by monomial orders and constructs imported chains
from diagonal generating sets.
-/

import P.SurfaceInequalities.V.ValuationClosureAndBudgetLemmas
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem norm_zero4 (h : HasOrthogonalBasis b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.apply_zero2

theorem norm_smul4 (h : HasOrthogonalBasis b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem add_le_of_le (h : HasOrthogonalBasis b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.norm_add_le_max6 hφ hψ).trans (sup_le h1 h2)

theorem sum_le_of_forall_le3 (h : HasOrthogonalBasis b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, add_le_of_le h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [norm_zero4 h]⟩ hφ).2

theorem exists_scalar_eq_norm (h : HasOrthogonalBasis b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem differenceQuotient_map_le {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    quotientNorm2 ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem varPrecedes.irrefl2 (o : MonomialOrd σ) (i : σ) : ¬varPrecedes o i i := lt_irrefl _

theorem varPrecedes.trans {o : MonomialOrd σ} {i j k : σ} (h : varPrecedes o i j) (h' : varPrecedes o j k) : varPrecedes o i k := lt_trans h h'

theorem varPrecedes.total_layout_size_le (o : MonomialOrd σ) {i j : σ} (h : i ≠ j) : varPrecedes o i j ∨ varPrecedes o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem isLeadingDivisorBasis_of_diagonal [IsAlgClosed K] [Fintype σ] (o : MonomialOrd σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, HasNonzero2 (S i)) :
    IsLeadingDivisorBasis L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => finsetDivisor K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | varPrecedes o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact varPrecedes.irrefl2 o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := valuation_le_of_mem_closure (γ' := divisorValue (finsetDivisor K (S i)) V) ?_ (map_mem_of_mem (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using valuation_le_budget_valClosure (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, hsVal⟩ := exists_valuation_eq_budget_valClosure (K := K) (h i) V
    have es' : V.valuation s = divisorValue (finsetDivisor K (S i)) V := hsVal
    have s0 : s ≠ 0 := fun e0 => budget_ne_zero _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine smul_mem_closure (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (pos2 _ V)]

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
