import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Assembly
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation
import AbelianVarieties.IsogenyEstimate.Velu.HeightBounds
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ComplexBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma lat_le {l : ℂ} (Λ : Lat l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.hM0]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma l_ne {l : ℂ} (Λ : Lat l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := IsogenyEstimate.TranscendenceArgument.weierstrassP_surjective_off_lattice Λ.L1 (l + a2 l / 3)
    have hns := IsogenyEstimate.TranscendenceArgument.WeierstrassUniformization.latticeCubicCurve_nonsingular Λ.L1 (a2 l) hz
    rw [IsogenyEstimate.TranscendenceArgument.U.latticeCubicCurve_eq_leg Λ.L1 l Λ.legendre] at hns
    have hx : IsogenyEstimate.TranscendenceArgument.U.xL Λ.L1 (a2 l) z = l := by
      simp only [IsogenyEstimate.TranscendenceArgument.U.xL, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [Leg, a2] at he hd
    have hy : IsogenyEstimate.TranscendenceArgument.U.yL Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : IsogenyEstimate.TranscendenceArgument.U.yL Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      · have : IsogenyEstimate.TranscendenceArgument.U.yL Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma tr_nsmul (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma leg_map (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (Leg lF).map (algebraMap F ℂ) = Leg l := by
  simp only [WeierstrassCurve.map, Leg, a2, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma pt_down (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (Leg l).toAffine.Point) (hT : T ≠ 0) (hx : xc T ∈ F) (hy : IsogenyEstimate.V.yc T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ TF : (Leg lF).toAffine.Point, ((xc TF : F) : ℂ) = xc T ∧ n • TF = 0 ∧ TF ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := leg_map F lF hl
    have hF : (Leg lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (Leg lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((Leg lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (IsogenyEstimate.V.bc lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact tr_nsmul ((Leg lF).baseChange ℂ) (Leg l) hW x y _ h n hn

lemma exists_nf (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (hSi : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin hSi
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma abs_cubic_root_le_of_nonarchimedean (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have hr3 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [hr3, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have p3 : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) p3)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma abs_cubic_root_le_one_add (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have hr3 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [hr3, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluHeightBounds

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def S1 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * a2 l * x i + l)

def S2 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * a2 l * x i + l))

lemma abs_S1_S2_le_of_nonarchimedean (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (S1 s x l) ≤ X ^ 2 ∧ w (S2 s x l) ≤ X ^ 3 := by
  have hX0 : 0 ≤ X := by linarith
  have w1 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2 : w (a2 l) ≤ X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    exact nonarchimedean_add_le w hna w1 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * a2 l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine nonarchimedean_add_le w hna (nonarchimedean_add_le w hna ?_ ?_) (hl.trans hX2)
    · exact absoluteValue_ofNat_mul_le w hint 3 (abv_pow_le w hxi 2)
    · exact (abv_mul_le w (absoluteValue_ofNat_mul_le w hint 2 ha2) hxi hX0).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (abv_mul_le w (abv_mul_le w hxi (nonarchimedean_sub_le w hna hxi w1) hX0) (nonarchimedean_sub_le w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨nonarchimedean_finsum_le w hna hs _ _ (by positivity) hf', ?_⟩
  refine nonarchimedean_finsum_le w hna hs _ _ (by positivity) fun i hi => ?_
  refine nonarchimedean_add_le w hna (absoluteValue_ofNat_mul_le w hint 2 (hf i hi)) ?_
  exact (abv_mul_le w (hx i hi) (hf' i hi) hX0).trans_eq (by ring)

lemma abs_S1_S2_le_of_archimedean (w : AbsoluteValue F ℝ) (hnat : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (S1 s x l) ≤ N * (8 * X ^ 2) ∧ w (S2 s x l) ≤ N * (16 * X ^ 3) := by
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (abv_finsum_le w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have ha2 : w (a2 l) ≤ 2 * X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * a2 l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * a2 l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * a2 l * x i)
    rw [abv_ofNat w hnat 3, map_mul, abv_ofNat w hnat 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (a2 l) * w (x i) ≤ (2 * X) * X := mul_le_mul ha2 hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have q1 : w (x i - 1) ≤ 2 * X := by
      have := abv_sub_le' w (x i) 1
      rw [map_one] at this
      linarith
    have q2 : w (x i - l) ≤ 2 * X := by
      have := abv_sub_le' w (x i) l
      linarith
    exact (abv_mul_le w (abv_mul_le w hxi q1 hX0) q2 (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * a2 l * x i + l))
  rw [abv_ofNat w hnat 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * a2 l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) hX0
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure Rel (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * a2 l * t1 - 7 * t2

lemma root_eq (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma abs_hvec_le_of_nonarchimedean (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : Rel l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (hvec l r i.succ) ≤ X ^ 3 := by
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have w1 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2 : w (a2 l) ≤ X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    exact nonarchimedean_add_le w hna w1 hl
  have e3 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact ha2.trans (hX2.trans hX3)
  have e4 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (nonarchimedean_sub_le w hna (hl.trans hX2) (absoluteValue_ofNat_mul_le w hint 5 h1)).trans hX3
  have e5 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine nonarchimedean_sub_le w hna ?_ (absoluteValue_ofNat_mul_le w hint 7 h2)
    have : w (-4 * a2 l * t1) = w (4 * (a2 l * t1)) := by
      rw [show (-4 : F) * a2 l * t1 = -(4 * (a2 l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact absoluteValue_ofNat_mul_le w hint 4 ((abv_mul_le w ha2 h1 hX0).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    abs_cubic_root_le_of_nonarchimedean w hna (one_le_pow₀ hX) e3 e4 e5 (root_eq r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans hX3)
  · show w (-(1 + l)) ≤ _
    exact (show w (a2 l) ≤ X by exact ha2).trans (hX2.trans hX3)
  · exact e3
  · exact e4
  · exact e5
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma abs_hvec_le_of_archimedean (w : AbsoluteValue F ℝ) (hnat : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : Rel l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (hvec l r i.succ) ≤ 220 * N * X ^ 3 := by
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have ha2 : w (a2 l) ≤ 2 * X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have e3 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact ha2
  have e4 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := abv_sub_le' w l (5 * t1)
    rw [abv_ofNat w hnat 5] at this
    linarith
  have e5 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := abv_sub_le' w (-4 * a2 l * t1) (7 * t2)
    rw [abv_ofNat w hnat 7] at this
    have h4 : w (-4 * a2 l * t1) = 4 * (w (a2 l) * w t1) := by
      rw [show (-4 : F) * a2 l * t1 = -(4 * (a2 l * t1)) by ring, AbsoluteValue.map_neg,
        abv_ofNat w hnat 4, map_mul]
    have p : w (a2 l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul ha2 h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := abs_cubic_root_le_one_add w (root_eq r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have norms_le_uniformBound : X ≤ N * X ^ 3 := hX2.trans (hX3.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (a2 l) ≤ 2 * X := ha2
    unfold a2 at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluHeightBounds NumberField

noncomputable section

lemma cubic_coeff {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma prod_three {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_ten_pow_six_le : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have h14 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h14
  exact le_of_lt (this.trans (by norm_num))

theorem root_height_bound_reduction_aux (hU4c : IsogenyEstimate.TranscendenceArgument.U.U4c) : IsogenyEstimate.TranscendenceArgument.IsogenyAssembly.HtRoots := by
  intro l Λ K1 _ _ ι l1 r hl1 hg
  obtain ⟨hl0, hl1n⟩ := l_ne Λ
  have hLL := lat_le Λ
  set Cg := IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup Λ.L1 Λ.L2 (a2 l) (Leg l) with hCdef
  haveI : Finite Cg := (IsogenyEstimate.TranscendenceArgument.U3a_holds l Λ.L1 Λ.L2 Λ.legendre hLL).1
  have hord : ord l Cg = Λ.N := IsogenyEstimate.TranscendenceArgument.U3d_holds l Λ.L1 Λ.L2 Λ.M Λ.legendre Λ.hM0 Λ.hM1
  have hgC : Λ.fc 2 = g l Cg := by
    have hb : Λ.blk 2 = Λ.L2 := by simp [Lat.blk]
    rw [Lat.fc, hb]
    exact IsogenyEstimate.TranscendenceArgument.U3c_holds l Λ.L1 Λ.L2 Λ.legendre hLL
  have hn : 0 < ord l Cg := ord_pos l Cg
  rw [hgC, prod_three] at hg
  obtain ⟨hc2, hc1, hc0⟩ := cubic_coeff _ _ _ _ _ _ hg
  have hlalg : IsAlgebraic ℚ l := by
    rw [← hl1]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have hcoord : ∀ T ∈ Cstar l Cg, IsIntegral ℚ (xc T) ∧ IsIntegral ℚ (IsogenyEstimate.V.yc T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have hnT := nsmul_ord l Cg hT.1
      have hfo : addOrderOf (Point.some x y h : (Leg l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, hnT⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := hU4c l hlalg x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := xc '' Cstar l Cg ∪ IsogenyEstimate.V.yc '' Cstar l Cg with hS
  have hSfin : S.Finite := ((cstar_finite l Cg).image _).union ((cstar_finite l Cg).image _)
  have hSint : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (hcoord T hT).1
    · exact (hcoord T hT).2
  obtain ⟨F, hfd, hιF, hSF⟩ := exists_nf K1 ι S hSfin hSint
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F hιF
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with hlFdef
  have hlF : (lF : ℂ) = l := hl1
  have hlF0 : lF ≠ 0 := by
    intro h; apply hl0; rw [← hlF, h]; rfl
  have hlF1 : lF ≠ 1 := by
    intro h; apply hl1n; rw [← hlF, h]; rfl
  let xF : (Leg l).toAffine.Point → F := fun T =>
    @dite _ (xc T ∈ F) (Classical.propDecidable _) (fun h => ⟨xc T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ Cstar l Cg, ((xF T : F) : ℂ) = xc T := by
    intro T hT
    simp only [xF]
    split
    · rfl
    · next h => exact absurd (hSF (Or.inl ⟨T, hT, rfl⟩)) h
  have hpts : ∀ T ∈ Cstar l Cg, ∃ TF : (Leg lF).toAffine.Point,
      xc TF = xF T ∧ ord l Cg • TF = 0 ∧ TF ≠ 0 := by
    intro T hT
    obtain ⟨TF, h1, h2, h3⟩ := pt_down F lF hlF T hT.2 (hSF (Or.inl ⟨T, hT, rfl⟩))
      (hSF (Or.inr ⟨T, hT, rfl⟩)) _ (nsmul_ord l Cg hT.1)
    exact ⟨TF, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set t1F : F := S1 (Cstar l Cg) xF lF with ht1F
  set t2F : F := S2 (Cstar l Cg) xF lF with ht2F
  have hfinC := cstar_finite l Cg
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have hcoe1 : (t1F : ℂ) = t1 l Cg := by
    rw [ht1F, S1, t1, finsum_mem_eq_finite_toFinset_sum _ hfinC,
      finsum_mem_eq_finite_toFinset_sum _ hfinC, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_legendre_cubic]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, a2]
    simp only [hA, hxF T hT, hlF]
  have hcoe2 : (t2F : ℂ) = t2 l Cg := by
    rw [ht2F, S2, t2, finsum_mem_eq_finite_toFinset_sum _ hfinC,
      finsum_mem_eq_finite_toFinset_sum _ hfinC, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_derivative_legendre_cubic, eval_legendreCubic_factored]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, a2]
    simp only [hA, hxF T hT, hlF]
  set rF : Fin 3 → F := fun i => φ (r i) with hrF
  have hR : Rel lF t1F t2F rF := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a2]
      simp only [hA, hrF, hφ, hlF]
      have h := hc2
      simp only [a2] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a2]
      simp only [hA, hrF, hφ, hlF, hcoe1]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a2]
      simp only [hA, hrF, hφ, hlF, hcoe1, hcoe2]
      have h := hc0
      simp only [a2] at h
      linear_combination -h
  have hne : hvec l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hB3 := IsogenyEstimate.G.htBridge_hb3 K1 F φ (Fin 9) (hvec l1 r) hne
  have hmap : (fun i => φ (hvec l1 r i)) = hvec lF rF := by
    funext i
    fin_cases i <;> simp [hvec, hrF, hlFdef]
  rw [hmap] at hB3
  rw [← hB3, ← (IsogenyEstimate.G.htBridge_hb2 K1 F φ l1), ← hord]
  set N : ℕ := ord l Cg with hNdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => hvec lF rF i.succ with hy
  have he : hvec lF rF = IsogenyEstimate.G.projectivePointOfAffine y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [IsogenyEstimate.G.projectivePointOfAffine, hvec]
    | succ j => simp [IsogenyEstimate.G.projectivePointOfAffine, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr hN0
    set ι' := (v (N : F))⁻¹ with hι'
    have hι1 : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (fin_hint v N)
    have hx : ∀ T ∈ Cstar l Cg, v (xF T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨TF, h1, h2, h3⟩ := hpts T hT
      have h := fin_C3 IsogenyEstimate.C.torsionAbscissaValuationBound_holds v hlF0 hlF1 hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hι1)
    have hlX : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hι1))
    obtain ⟨h1, h2⟩ := abs_S1_S2_le_of_nonarchimedean v.val (fun x y => v.add_le x y) (fin_hint v) (Cstar l Cg) hfinC xF lF
      (m * ι' ^ 2) hX hlX hx
    have := abs_hvec_le_of_nonarchimedean v.val (fun x y => v.add_le x y) (fin_hint v) hR (m * ι' ^ 2) hX hlX h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with hXd
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hXd]; nlinarith
    have hlX : v lF ≤ X := hlm.trans (by rw [hXd]; nlinarith)
    have hx : ∀ T ∈ Cstar l Cg, v (xF T) ≤ X := by
      intro T hT
      obtain ⟨TF, h1, h2, h3⟩ := hpts T hT
      have h := inf_C3 IsogenyEstimate.C.legendreTorsionComplexBound_holds v hlF0 hlF1 hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((Cstar l Cg).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast ncard_cstar l Cg
    obtain ⟨h1, h2⟩ := abs_S1_S2_le_of_archimedean v.val (fun k => InfinitePlace.map_natCast v k) (Cstar l Cg) hfinC
      xF lF N X hcard hX hlX hx
    have := abs_hvec_le_of_archimedean v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX hlX h1 h2 i
    refine this.trans ?_
    rw [hXd, hc]
    have hm3 : 0 ≤ m ^ 3 := by positivity
    have hN7 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := IsogenyEstimate.G.height_bound_of_local_bounds F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := IsogenyEstimate.G.htBridge_hb1 F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hlogc : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_ten_pow_six_le
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ hd0]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [hlogc]; linarith) hd0.le
  nlinarith [hG, hm]

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

namespace IsogenyEstimate.TranscendenceArgument

theorem root_height_bound_reduction (hU4c : IsogenyEstimate.TranscendenceArgument.U.U4c) : IsogenyEstimate.TranscendenceArgument.IsogenyAssembly.HtRoots :=
  IsogenyEstimate.TranscendenceArgument.CubicRootHeights.root_height_bound_reduction_aux hU4c

end IsogenyEstimate.TranscendenceArgument
