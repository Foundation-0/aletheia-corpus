import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.SliceChart
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
set_option autoImplicit false

namespace SiegelZilberPink

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma complexStructure_commutator_mem_realSpan {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) {Y : Mat g ℝ}
    (hY : Y ∈ rs 𝔩) : cx τ * Y - Y * cx τ ∈ rs 𝔩 := by
  unfold rs realSpan at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma isSymplecticLie_of_mem_realSpan {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : IsSymplecticLie Y := by
  unfold rs realSpan at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have hJ : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold IsSymplecticLie
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, hJ] using hA'
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsSymplecticLie at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma isSymm_of_isSymplecticLie_nil {S : Matrix (Fin g) (Fin g) ℝ} (h : IsSymplecticLie (nil S)) : S.IsSymm := by
  unfold IsSymplecticLie nil at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : Mat g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma nil_mul_nil (S : Matrix (Fin g) (Fin g) ℝ) : nil S * nil S = 0 := by
  simp [nil, fromBlocks_multiply]

private lemma complexStructure_add_real_smul (τ : Pt g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    cx (τ + (a : ℂ) • S.map ofReal) =
      cx τ + a • (nil S * cx τ - cx τ * nil S) - a ^ 2 • (nil S * cx τ * nil S) := by
  have hre : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have him : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [cx, nil, hre, him, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma adjugate_sub_mem_of_real {W : Submodule ℂ (Pt g)} (w S c : Pt g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : Pt g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : Pt g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem nilpotentTranslationStable_holds : NilpotentTranslationStable := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ siegel g := hN.1
  have hS : S.IsSymm := isSymm_of_isSymplecticLie_nil (isSymplecticLie_of_mem_realSpan hN.2.1 hn)
  have h1 : nil S * cx τ - cx τ * nil S ∈ rs 𝔩 := by
    have h := neg_mem (complexStructure_commutator_mem_realSpan hN hn)
    rwa [neg_sub] at h
  have h2 : nil S * cx τ * nil S ∈ rs 𝔩 := by
    have h3 := ((L3_holds g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := nil_mul_nil S
    have e : cx τ * nil S * nil S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : nil S * cx τ * nil S = (-(1 / 2 : ℝ)) • (nil S * (nil S * cx τ - cx τ * nil S) -
        (nil S * cx τ - cx τ * nil S) * nil S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have hreal : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ ws 𝔩 τ := by
    intro a
    have him : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), him ▸ hτ.2⟩, ?_⟩
    rw [complexStructure_add_real_smul]
    have e : cx τ + a • (nil S * cx τ - cx τ * nil S) - a ^ 2 • (nil S * cx τ * nil S) - cx τ =
        a • (nil S * cx τ - cx τ * nil S) - a ^ 2 • (nil S * cx τ * nil S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - bar τ with hw
  have hco : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have hdet : ∀ u : ℂ, τ + u • S.map ofReal ∈ siegel g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((L6_holds g τ hτ).2.1 _ ((L6_holds g τ hτ).1 _ hu).1).2.2
    rw [hco, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have hkey : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (L8_holds g 𝔩 τ hN _ (hreal a).1).1 (hreal a)
    have hd := hdet a (hreal a).1
    rw [hco] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := hdet z hz
  rw [L8_holds g 𝔩 τ hN _ hz, hco]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (adjugate_sub_mem_of_real w (S.map ofReal) w⁻¹ hkey z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end SiegelZilberPink
