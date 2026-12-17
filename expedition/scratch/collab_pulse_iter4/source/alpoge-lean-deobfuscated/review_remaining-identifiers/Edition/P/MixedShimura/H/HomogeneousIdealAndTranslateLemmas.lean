/- Reading edition
Proves a pigeonhole bound for finite sets, finite generation of homogeneous polynomials
vanishing on a theta image, monomial evaluation and degree identities, and that coordinate
models persist under integral translates.
-/

import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem exists_subset_card_gt_of_cover {α β : Type} [Fintype β] (C : β → ℝ) {y : ℝ} {S : Finset α} (P : β → α → Prop) (h : ∀ a ∈ S, ∃ b, P b a)
    (hc : (∑ b, C b) * y < S.card) : ∃ b, ∃ S' ⊆ S, (∀ a ∈ S', P b a) ∧ C b * y < S'.card := by
  classical
  by_contra! h'
  refine hc.not_ge ((Nat.cast_le.2 ((Finset.card_le_card (t := Finset.univ.biUnion fun b => S.filter (P b))
    fun a ha => by simpa [ha] using h a ha).trans Finset.card_biUnion_le)).trans ?_)
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => h' b _ (S.filter_subset _) fun a ha => (Finset.mem_filter.1 ha).2
theorem integralChange_mono_const {c c' : ℝ} (h0 : 0 < c') (h : c' ≤ c) {τ : CoordinateFamily g} (a : IsReduced3 c τ) : IsReduced3 c' τ :=
  ⟨a.1, fun i => h.trans (a.2.1 i), fun i j => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (a.2.2.1 i j), fun m =>
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mul_nonneg ((h0.le.trans h).trans (a.2.1 i))
      (sq_nonneg _))).trans (a.2.2.2.1 m), a.2.2.2.2⟩
theorem exists_finite_homogeneous_defining_set {A κ : Type} [Finite κ] (θ : A → κ → ℂ) (W : Set A) : ∃ s : Finset (MvPolynomial κ ℂ),
    (∀ P ∈ s, (∃ k, P.IsHomogeneous k) ∧ ∀ T ∈ W, eval (θ T) P = 0) ∧ ∀ x, (∀ P ∈ s, eval x P = 0) →
      ∀ P k, P.IsHomogeneous k → (∀ T ∈ W, eval (θ T) P = 0) → eval x P = 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial κ ℂ)
    {P : MvPolynomial κ ℂ | (∃ k, P.IsHomogeneous k) ∧ ∀ T ∈ W, eval (θ T) P = 0}).1 (IsNoetherian.noetherian _)
  exact ⟨s, a, fun x h P k h1 h2 => (Submodule.span_le (p := RingHom.ker (eval x))).2 h
    (b.le (Submodule.subset_span ⟨⟨k, h1⟩, h2⟩))⟩
theorem monomial_map_apply {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : monomialMap α x i = eval x (monomial (α i) 1) := by
  simp [eval_monomial, monomialMap]

theorem slotDegree {o κ : Type} (π : o → κ → κ) (e : ℕ) (β : o × κ →₀ ℕ) :
    (e • β.mapDomain fun k => (k.1, π k.1 k.2)).degree = e * β.degree ∧ (∀ χ : o → ℚ,
      ((e • β.mapDomain fun k => (k.1, π k.1 k.2)).sum fun k n => (n : ℚ) * χ k.1) = e * β.sum fun k n => (n : ℚ) * χ k.1) ∧
    ∀ (x y : o × κ → ℂ) (s : ℂ), (∀ k, x (k.1, π k.1 k.2) ^ e = s * y k ^ e) →
      ((e • β.mapDomain fun k => (k.1, π k.1 k.2)).prod fun k n => x k ^ n) = s ^ β.degree * (β.prod fun k n => y k ^ n) ^ e := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, smul_add, map_add, map_add, ha.1, hb.1]
    refine ⟨(mul_add _ _ _).symm, fun χ => ?_, fun x y s h => ?_⟩
    · simp [Finsupp.sum_add_index', add_mul, ha.2.1, hb.2.1, mul_add]
    · simp only [Finsupp.prod_add_index', pow_zero, pow_add, implies_true, ha.2.2 x y s h, hb.2.2 x y s h]
      ring
  | single k n =>
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]
    exact ⟨by simp [-Finsupp.single_mul], fun χ => by simp [-Finsupp.single_mul, mul_assoc], fun x y s h => by
      simp [-Finsupp.single_mul, pow_mul, h, mul_pow, pow_right_comm _ n]⟩
theorem exists_model_stable_under_translate (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {𝔲 : Sub r}
    (Z : coefficientSpace g r M 𝔲) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ) : ∃ Z' : coefficientSpace g r M 𝔲, ∀ δ ∈ degree_closure_realization g r M, ∀ T ∈ Z.CoordPolynomial ∩ Z.Z,
      act2 (γ * δ).1 T ∈ Z'.CoordPolynomial ∩ Z'.Z := by
  obtain ⟨e, e0, h⟩ := blockSumEmbedding.mono
  obtain ⟨π, ζ, h1, -, h2⟩ := h γ hγ
  have t := slotDegree (fun o => π o) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => pairIndicator o ⬝ᵥ S' *ᵥ pairIndicator o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => pairIndicator o ⬝ᵥ S' *ᵥ pairIndicator o)))⟩⟩, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (blockSumEmbedding.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, hsEq⟩ := h2 _ (arithmeticAction_mem_of_terms G l d1 a)
  rw [← arithmeticAction_mul_apply G l d1 hγ a, d3] at hsEq
  have m := arithmeticAction_mem_of_terms G l (fixes_low_mul l hγ d1) a
  have hCoordPow : ∀ k : PreservesUpper g r M, co M (act2 (γ * δ).1 T) (k.1, π k.1 k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [hsEq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have hScaleNeZero : (s * u) ^ e ≠ 0 := fun z => ((blockSumEmbedding.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using hCoordPow (none, (π none).symm k))
  have hTransform := fun β => (t β).2.2 _ _ _ hCoordPow
  exact ⟨⟨m, fun i => ⟨(hTransform _).trans_ne (mul_ne_zero (pow_ne_zero _ hScaleNeZero) (pow_ne_zero _ (b i).1)), (hTransform _).trans_ne
    (mul_ne_zero (pow_ne_zero _ hScaleNeZero) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (hTransform _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (hTransform _).symm)⟩

end N
end MixedShimura2
