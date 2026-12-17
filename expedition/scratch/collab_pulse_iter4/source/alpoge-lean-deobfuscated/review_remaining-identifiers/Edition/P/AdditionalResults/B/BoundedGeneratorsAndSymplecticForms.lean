/- Reading edition
Derives bounds on a symplectic form and generators of the Hodge Lie algebra
from Siegel reduction, using integral matrix products and spanning sets.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.D.DominanceClosurePropertiesOfForms
import P.Siegel.E.ExplicitReducedHodgeMetricBounds

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace TorsionPoints2.P.BoundedGeneratorsAndForms
open Matrix
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 LaurentPoly)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem int_matrix_cast_apply {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : intMatrixCast4 R a i k = (a i k : R) := rfl
theorem abs_mul_entry_le {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem abs_triple_product_le_pow_five {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (abs_mul_entry_le (abs_mul_entry_le hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem bounded_constants_of_bounded_span (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = intMatrixCast4 ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : Small2 Z {a | intMatrixCast4 ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = intMatrixCast4 ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = intMatrixCast4 ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have hfFirst := fun i => (hf i).1
  choose z hSplit5 hBound94 using fun i => (hf i).2
  have k : intMatrixCast4 ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, hSplit5, int_matrix_cast_apply, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show intMatrixCast4 ℚ (z l) ∈ W from hSplit5 l ▸ hfFirst l, fun i j => (hBound94 l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show intMatrixCast4 ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (hfFirst l)
  have : |intMatrixCast4 ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, hSplit5, int_matrix_cast_apply, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast hBound94 l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [int_matrix_cast_apply] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : intMatrixCast4 ℝ a * j = j' * intMatrixCast4 ℝ a) (h : IsPolarizationForm2 1 (LatticeRepresentationData.ofComplexStructure j') E) : IsPolarizationForm2 1 (LatticeRepresentationData.ofComplexStructure j) (aᵀ * E * a) := by
  obtain ⟨hjSq, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : intMatrixCast4 ℝ a' * intMatrixCast4 ℝ a = (δ : ℝ) • 1 := by
    rw [← int_matrix_cast_mul, e]
    ext i k
    rw [int_matrix_cast_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [LatticeRepresentationData.ofComplexStructure]⟩
  · have : intMatrixCast4 ℝ a' * intMatrixCast4 ℝ a * (j * j) = intMatrixCast4 ℝ a' * intMatrixCast4 ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from hjSq]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := intMatrixCast4 ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (intMatrixCast4 ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * intMatrixCast4 ℝ E) * _ = jᵀ * intMatrixCast4 ℝ (aᵀ * E * a)
    rw [int_matrix_cast_mul, int_matrix_cast_mul, conjTranspose_eq_transpose_of_trivial, show intMatrixCast4 ℝ aᵀ = (intMatrixCast4 ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : CoordinateFamily h}
theorem neg_structure_mul_neg_form (m : τ ∈ siegelProof h) : (-hcLe2 τ)ᵀ * intMatrixCast4 ℝ (-J (Fin h) ℤ) = Siegel2.extendModuli τ := by
  have : intMatrixCast4 ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [domainActionMatrix_neg, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((Siegel2.complex_structure_properties h).1 τ m).2.1
theorem neg_symplectic_form_compatible (m : τ ∈ siegelProof h) : IsPolarizationForm2 1 (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (hcLe2 τ) (hcLe2 τ)).trans ((Siegel2.complex_structure_properties h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (neg_structure_mul_neg_form m)).mpr ((Siegel2.complex_structure_properties h).1 τ m).2.2.1⟩, fun s => by simp [LatticeRepresentationData.ofComplexStructure]⟩
theorem lie_of_neg_complex_structure : lieHullOfMatrix (-hcLe2 τ) = Siegel2.partner τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (Siegel2.project2 𝔥) (x := hcLe2 τ))
theorem abs_neg_symplectic_entry_le_one (i k : SymplecticIndex h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem scale_le_level_bound (k R X : ℕ) : R ≤ scale2 k R X :=
  (GrowthBounds.le_E k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end TorsionPoints2.P.BoundedGeneratorsAndForms

open Matrix TorsionPoints2.P.BoundedGeneratorsAndForms Fintype in
theorem TorsionPoints2.P.third_joint_of_generation_and_bounds (red : TorsionPoints2.ReducedPolarizationBasis) (consequence_of_common_and_shared : TorsionPoints2.SiegelProjectionStatement) (joint_consequence_of_inputs : TorsionPoints2.SmallHomSetStatement) (gen : TorsionPoints2.BoundedScaledLeftInverse) (hpr : TorsionPoints2.HodgeAlgebraTransport) (num : TorsionPoints2.NumericalBounds) : TorsionPoints2.FormBoundFromCore := by
  intro ι _ _ h R X τ j ⟨hHundredLeLam, sc⟩ ⟨a, b, hDistLe, hj, hIntertwineB⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (Siegel2.SymplecticIndex h) = h + h := by simp
  have c1 : card ι ≤ card (Siegel2.SymplecticIndex h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← hDistLe]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, hRed, wt⟩ := red Unit ι (.ofComplexStructure j) 1 ⟨_, pull one_pos (hDistLe.trans (one_smul _ _).symm) hj (neg_symplectic_form_compatible m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : intMatrixCast4 ℝ γ.1 * j₁ = j * intMatrixCast4 ℝ γ.1 := g1.1
  replace g2 : intMatrixCast4 ℝ γ⁻¹.1 * j = j₁ * intMatrixCast4 ℝ γ⁻¹.1 := g2.1
  have hConjOne : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, hDistLe, Matrix.one_mul, Units.inv_mul]
  have hIntertwine2 : intMatrixCast4 ℝ (a * γ.1) * j₁ = -Siegel2.hcLe2 τ * intMatrixCast4 ℝ (a * γ.1) := by rw [int_matrix_cast_mul, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (consequence_of_common_and_shared ι h R X τ j₁ hHundredLeLam hR ⟨_, _, hConjOne, hIntertwine2, by
    rw [int_matrix_cast_mul, Matrix.mul_assoc, hIntertwineB, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have hNPos : (0 : ℝ) < Siegel2.N.reduce2 h := Nat.cast_pos.2 (Siegel2.N.siegelConstant_pos h)
  obtain ⟨c', hcBound, c0, hMetric⟩ := Siegel2.explicit_reduced_metric_bounds h (1 / Siegel2.N.reduce2 h) (one_div_pos.2 hNPos) R hHundredLeLam (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have hInvFactPos : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min hInvFactPos c0
  have hTauCore := (hMetric τ core.1).1
  rw [← neg_structure_mul_neg_form m] at hTauCore
  have hFactLe : (card ι + 1).factorial ≤ GrowthBounds.E 2 R :=
    GrowthBounds.up (GrowthBounds.le_E_one_of_Le hHundredLeLam (GrowthBounds.Le.factorial3 (GrowthBounds.Le.add (GrowthBounds.Le.pairSub (by omega)) GrowthBounds.Le.discriminant_estimates_le_bound)))
  have hMain := joint_consequence_of_inputs Unit ι (Siegel2.SymplecticIndex h) (.ofComplexStructure j₁) (.ofComplexStructure (-Siegel2.hcLe2 τ)) (GrowthBounds.E 2 R) N _ 1 E₁ _ w _ ⊥ (hHundredLeLam.E 2) (GrowthBounds.le_E_of_le 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 hFactLe
      · exact hcBound) hRed (neg_symplectic_form_compatible m) ((Siegel2.dominance_closure_properties ι ι _ _ _ hInvFactPos wt).1 _ m0 (min_le_left _ _))
    ((Siegel2.dominance_closure_properties _ ι _ _ _ c0 hTauCore).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, hGen⟩ := gen ι (Siegel2.SymplecticIndex h) R _ _ hHundredLeLam (by omega) hMain
    ⟨a * γ.1, ⟨hIntertwine2, fun s _ => by simp [LatticeRepresentationData.ofComplexStructure]⟩, 1, one_pos, _, hConjOne.trans (one_smul _ _).symm⟩
  have hTowerLe : scale2 1 R (scale2 12 (GrowthBounds.E 2 R) N) ≤ scale2 16 R X := num.1 1 15 16 R _ X hHundredLeLam (by omega) (by omega) (by
    rw [scale2, GrowthBounds.E_comp]
    exact num.1 14 4 15 R N X hHundredLeLam (by omega) (by omega) hN)
  have hTowerBase := scale_le_level_bound 16 R X
  have y2 := (num.2.1 16 R X hHundredLeLam).1
  have hPowEightLe : scale2 16 R X ^ 8 ≤ scale2 17 R X := ((num.2.1 0 R _ hHundredLeLam).2.2 8 (le_trans (by norm_num) hHundredLeLam)).2.1.trans (num.1 1 16 17 R _ X hHundredLeLam (by omega) (by omega) le_rfl)
  have hPowCardLe : scale2 17 R X ^ card ι ≤ scale2 24 R X := ((num.2.1 0 R _ hHundredLeLam).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X hHundredLeLam (by omega) (by omega) le_rfl)
  have hTowerMono : scale2 17 R X ≤ scale2 24 R X := num.1 17 0 24 R X X hHundredLeLam (by omega) (by omega) (num.2.1 0 R X hHundredLeLam).1
  have hEntryBound : ∀ i k, |a₁ i k| ≤ scale2 16 R X := fun i k => (hGen i k).1.trans (Nat.cast_le.2 hTowerLe)
  have hEntryBoundT : ∀ i k, |a₁' i k| ≤ scale2 16 R X := fun i k => (hGen k i).2.trans (Nat.cast_le.2 hTowerLe)
  generalize scale2 16 R X = Y at hTowerBase y2 hPowEightLe hEntryBound hEntryBoundT
  have hOneLeY : 1 ≤ Y := le_trans (by norm_num) (le_trans hHundredLeLam hTowerBase)
  have hCardIndexLe : card (Siegel2.SymplecticIndex h) ≤ Y := by omega
  have hCardLe : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ scale2 17 R X := fun k l => (Nat.pow_le_pow_right hOneLeY l).trans hPowEightLe
  have hSiegel := abs_triple_product_le_pow_five (p := a₁ᵀ) (fun i k => hEntryBound k i) (fun i k => (abs_neg_symplectic_entry_le_one i k).trans (Nat.one_le_cast.2 hOneLeY)) hEntryBound hCardIndexLe
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (neg_symplectic_form_compatible m)).2.1, bounded_constants_of_bounded_span (lieHullOfMatrix j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans hTowerMono) ?_,
    fun i k => (hSiegel i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans hTowerMono)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) hSiegel).trans ?_)⟩
  · have H := hpr ι (Siegel2.SymplecticIndex h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, hxMem, rfl⟩ := (H y).1 my
    replace hxMem : x ∈ Submodule.span ℚ _ := core.2 ((lie_of_neg_complex_structure (τ := τ)).le hxMem)
    clear my
    induction hxMem using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, hBound94⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (lie_of_neg_complex_structure (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [int_matrix_cast_mul, int_matrix_cast_mul]; rfl,
        abs_triple_product_le_pow_five hEntryBoundT (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) hEntryBound hCardIndexLe⟩
      exact_mod_cast hBound94 i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hCardLe hCardLe)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans hTowerMono)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ scale2 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans hPowCardLe)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hCardLe _))
    exact_mod_cast this
