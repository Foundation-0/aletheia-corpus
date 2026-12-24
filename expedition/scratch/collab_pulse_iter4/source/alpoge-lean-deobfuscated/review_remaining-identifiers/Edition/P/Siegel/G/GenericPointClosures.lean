/- Reading edition
Constructs generic points of irreducible closed sets relative to countable coefficient
fields and shows the closure of such a point is irreducible, has the expected chart ideal,
and has dimension equal to transcendence degree.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F
open MvPolynomial

section
variable {κ : Type}

private theorem eval_smul_of_isHomogeneous {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem int_coeff_mem_range (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem eval_eq_zero_of_mem_definingIdeal {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ definingIdealOver K x) : eval x Q = 0 := by
  have hle : definingIdealOver K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem algebraicNumbers_le_algClosed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    AlgNumbers ≤ K := by
  intro z hz
  have hzAlg : z ∈ algebraicClosure ℚ ℂ := hz
  have hzIntegral : IsIntegral K z := (mem_algebraicClosure_iff'.mp hzAlg).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hzIntegral))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem coords_eq_smul_chart2 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • embed2 θ c₀ τ := by
  funext c
  simp [embed2, mul_div_cancel₀ _ h]

private theorem chart_eval_zero_of_eval_zero {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (embed2 θ c₀ τ) F = 0 := by
  rw [coords_eq_smul_chart2 h, eval_smul_of_isHomogeneous hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem eval_zero_of_chart_eval_zero {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (embed2 θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [coords_eq_smul_chart2 h, eval_smul_of_isHomogeneous hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem exists_generic_point5 (hK2 : OperatorAnticommutators) (hG : GenericPointOverCountable) (hM : ImportedModel X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : Subvariety2 X (coordForm θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ pointClosureOver X θ K p := by
  have hWSubX : W ⊆ X := by
    obtain ⟨⟨T₀, -, hT0Eq⟩, -⟩ := hW
    rw [hT0Eq]
    exact fun τ h => h.1
  obtain ⟨τ₀, hTau0⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (hWSubX hTau0))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, hSecond, T, hT, hTProp⟩ := hB W hW ⟨τ₀, hTau0, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (hSegment θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have hProdNe : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine hTProp (hgen _ (fun m => Or.inr ?_) ?_)
    · have hMapEq12 : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [hMapEq12]
      exact int_coeff_mem_range _ m
    · simp only [map_prod, eval_X]
      exact h0
  have hIdealAnti : hSegment θ c₀ X ≤ hSegment θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨hWSubX h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ hIdealAnti).1 x hx ⟨T, hT, hProdNe⟩
  rw [hSecond] at hp
  refine ⟨p, hp, fun σ hσ => ⟨hWSubX hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, hCoeffMem38, rfl⟩ hfp
  have hEvalZero53 : eval x F = 0 := hpx ▸ chart_eval_zero_of_eval_zero hpc hF hfp
  rw [← hSecond] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (hCoeffMem38 m)) hEvalZero53) k hF

private theorem generic_closure_properties (hK1 : AdjointPairs) (hK2 : OperatorAnticommutators) (hKeyInput4 : ModelDimensionFormula) (hP1 : hMulBound6)
    (hM : ImportedModel X θ 𝒯) (hX : idealDefinedOver θ AlgNumbers X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    Subvariety2 X (coordForm θ) (pointClosureOver X θ K p) ∧ hSegment θ c₀ (pointClosureOver X θ K p) = definingIdealOver K (embed2 θ c₀ p) ∧
      ∀ r, r ≤ dim X (coordForm θ) (pointClosureOver X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (embed2 θ c₀ p ∘ j) := by
  have hprime : (definingIdealOver K (embed2 θ c₀ p)).IsPrime := (hP1 κ K (embed2 θ c₀ p)).1 hK
  have hCoordOne : embed2 θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ definingIdealOver K (embed2 θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [hCoordOne]⟩
    have hMapEq12 : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := hMapEq12 ▸ int_coeff_mem_range (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have hEvalEq23 : gradingPoly X θ (definingIdealOver K (embed2 θ c₀ p)) = pointClosureOver X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, hCoeffMem38, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨hCoeffMem38, chart_eval_zero_of_eval_zero hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k hk2 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (embed2 θ c₀ p)).2.1 Q hQ k hk2)
      · rintro F ⟨hF, hCoeffMem38, hEvalZero53⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, hCoeffMem38, rfl⟩ (eval_zero_of_chart_eval_zero hc₀ hF hEvalZero53)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ definingIdealOver K (embed2 θ c₀ p) := by
    obtain ⟨T, hT, hTSpec⟩ := hM.ratIndicator p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := eval_eq_zero_of_mem_definingIdeal hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have hDivZero : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp hTSpec i hi ((div_eq_zero_iff.mp hDivZero).resolve_right hc₀)
  have hIdealLe : hSegment θ c₀ X ≤ definingIdealOver K (embed2 θ c₀ p) := by
    intro Q hQ
    have hEvalZero : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (embed2 θ c₀ τ) Q = 0 := fun τ hτ hTauC0Ne =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, hTauC0Ne⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have hEvalEq : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have hEvalH : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases hTauC0Ne : θ τ c₀ = 0
      · simp [H, hTauC0Ne]
      · exact eval_zero_of_chart_eval_zero hTauC0Ne hH
          ((hEvalEq (embed2 θ c₀ τ) (div_self hTauC0Ne)).trans (hEvalZero τ hτ hTauC0Ne))
    have hHMem : H ∈ definingIdealOver K (embed2 θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ definingIdealOver K (embed2 θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH hEvalH)
      · rintro F ⟨hF, hCoeffMem12, hCoeffProp⟩
        exact Ideal.subset_span ⟨fun m => algebraicNumbers_le_algClosed K hK (hCoeffMem12 m),
          chart_eval_zero_of_eval_zero hc₀ hF (hCoeffProp p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have hXOne : Ideal.Quotient.mk (definingIdealOver K (embed2 θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have hHQuot : Ideal.Quotient.mk (definingIdealOver K (embed2 θ c₀ p)) H =
        Ideal.Quotient.mk (definingIdealOver K (embed2 θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hXOne]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hHMem ⊢
    rw [← hHQuot]
    exact hHMem
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hFirstEq, hSecondEq⟩ := (hC _ hIdealLe).2 hprime hT
  rw [hEvalEq23] at hFirstEq hSecondEq
  refine ⟨hFirstEq, hSecondEq, fun r => ?_⟩
  rw [(hKeyInput4 A κ X θ 𝒯 hM).2 _ c₀ hFirstEq ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, hSecondEq,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (embed2 θ c₀ p)).2.2 r j

end
end Siegel2.F

theorem Siegel2.F.generic_point_existence : Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.hMulBound6 → Siegel2.F.GenericPointOverCountable → Siegel2.F.BinaryPolynomial2 := by
  intro hK1 hK2 hKeyInput4 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => exists_generic_point5 hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(generic_closure_properties hK1 hK2 hKeyInput4 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (generic_closure_properties hK1 hK2 hKeyInput4 hP1 hM hX K hK hp hc₁).2⟩
