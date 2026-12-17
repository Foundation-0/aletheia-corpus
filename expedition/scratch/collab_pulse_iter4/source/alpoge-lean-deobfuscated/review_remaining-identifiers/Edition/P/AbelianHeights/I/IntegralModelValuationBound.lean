/- Reading edition
Combines closure, swapping and scaled transcendence coordinate hypotheses to bound
valuations of elements in an integral model, giving the assumed reduction statement for
the stated fields.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.C.ChartLogarithmicDerivativeFrames

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron2 ExistsAbovePlace

public theorem integral_model_valuation_bound : PadicEmbeddingStep := by
  intro K₀ L K F _ _ _ _ _ _ a ψ hClosed g s w O T v hSwap hch hTransBasis hvc cut
  classical
  have hValLeOneIff : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, hClosedSpec⟩ := K₀.dual_reduction_witness L K F a ψ hClosed
  have hLevelAux : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : AlgebraicNumbers3), (S : Set F) ⊆ K₁ ∧
      algebraMap AlgebraicNumbers3 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → HasBoundedDifferential v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* AlgebraicNumbers3 := algebraMap L₁ AlgebraicNumbers3
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, hAdj⟩ := hClosedSpec L₁ b a' hab
    obtain ⟨ψ', hPsiInj, hPsiAlg, hrange⟩ := hAdj K' hK'
    obtain ⟨w', hw'⟩ := exists_rational_pair_above_le s a'
    letI : Algebra L L₁ := b.toAlgebra
    have hRel : IsAbovePlace2 w w' := isAbovePlace_of_rational_pairs hab hSwap hw'
    have hvComp : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, hPsiAlg]
    have hvL1 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, hPsiInj.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, hExists25, hRSpec⟩ := CompositumValuationDiscrete.compositum_valuation_discrete_holds L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' hRel
      (fun x => by rw [Valuation.comap_apply, hvComp]; exact hValLeOneIff x)
      (fun c => by rw [Valuation.comap_apply, hvL1]; exact hw' c)
    rw [Valuation.comap_apply, hvL1] at hr1
    simp only [Valuation.comap_apply, hvL1] at hExists25
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := hExists25 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [hvL1, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | hnNonneg
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n hnNonneg] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ HasBoundedDifferential v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, hPsiAlg]
        exact ⟨(hValLeOneIff o).2 ho, hasBoundedDifferential_of_chart hClosed hch (fun z hz => (hValLeOneIff z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, hPsiInj.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), hasBoundedDifferential_const v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have hRange : Set.range a' = (L₁ : Set AlgebraicNumbers3) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, hRange]
      exact hS
    · rw [← RingHom.comp_apply, hPsiInj.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact hExists25 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, hRatio⟩ := hRSpec y hx1
      simp only [Valuation.comap_apply] at hvt
      have hPsiTNe : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have hPsiY : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← hRatio, map_mul, mul_inv_cancel_right₀ hPsiTNe]
      rw [hPsiY]
      exact (hA z hz).2.mul ((hA t ht).2.inv2 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.dual_points_consequence L K F a ψ hClosed g 1 T).1).1 hTransBasis, fun i => (hValLeOneIff _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, hK1Prop, hK1Spec, hExists25, -⟩ := hLevelAux S
    exact ⟨K₁, π, hS, hπ, hK1Prop, hK1Spec, hExists25⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := hLevelAux {f}
    exact hfr f (hS (by simp)) hf

end ArithmeticCore.AbelianHeights2.Semistable2
