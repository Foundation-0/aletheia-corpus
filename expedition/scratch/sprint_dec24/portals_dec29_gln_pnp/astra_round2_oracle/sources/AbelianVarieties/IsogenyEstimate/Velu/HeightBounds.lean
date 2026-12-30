import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.V.VeluHeightBounds

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma eval_legendreCubic_factored (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma eval_derivative_legendre_cubic (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * a2 l * x + l := by
  simp [f, a2, derivative_mul]
  ring

lemma ncard_cstar (l : F) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (Cstar l C).ncard ≤ ord l C := by
  unfold ord
  calc (Cstar l C).ncard ≤ (C : Set (Leg l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma cstar_finite (l : F) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (Cstar l C).Finite :=
  (Set.toFinite (C : Set (Leg l).toAffine.Point)).sdiff

lemma ord_pos (l : F) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] : 0 < ord l C :=
  Nat.card_pos

lemma nsmul_ord (l : F) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    {T : (Leg l).toAffine.Point} (hT : T ∈ C) : ord l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma abv_finsum_le (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma nonarchimedean_finsum_le (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma nonarchimedean_add_le (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma nonarchimedean_sub_le (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_le w hna ha (by rwa [AbsoluteValue.map_neg])

lemma abv_mul_le (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma abv_pow_le (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma absoluteValue_ofNat_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma absoluteValue_natCast_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def C3valP : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Om Γ₀) (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (xc T) * v (n : Om) ^ 2 ≤ max 1 (v l)

def TorsionAbscissaNormBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section Places

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def toVal (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma toVal_apply (w : FinitePlace F) (x : F) : ((toVal w x : NNReal) : ℝ) = w x := rfl

lemma fin_C3 (hC : C3valP) (w : FinitePlace F) {l : F} (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    {T : (Leg l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hnT : n • T = 0) (hT : T ≠ 0) :
    w (xc T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (toVal w) l hl0 hl1 T n hn hnT hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, toVal_apply] at h
  exact h

lemma transport {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, xc T' = xc T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma abscissa_baseChange (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (Leg l).toAffine.Point) : xc (bc l L T) = algebraMap F L (xc T) := by
  cases T with
  | zero => simp [xc, bc]; rfl
  | some x y h => rfl

lemma bc_ne_zero (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (Leg l).toAffine.Point} (hT : T ≠ 0) : bc l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma inf_C3 (hC : TorsionAbscissaNormBound) (w : InfinitePlace F) {l : F} (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    {T : (Leg l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hnT : n • T = 0) (hT : T ≠ 0) :
    w (xc T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (Leg l).baseChange ℂ = Leg (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, Leg, a2,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := transport hE (bc l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr hl0
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply hl1
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • bc l ℂ T = 0 := by rw [← map_nsmul, hnT, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (bc_ne_zero l ℂ hT))
  rw [hx', abscissa_baseChange, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end Places

section Coords

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (Leg l).toAffine.Point)

lemma P_eq (hn : (ord l C : F) ≠ 0) :
    P l C = (a2 l - 3 * sx l C) * (3 * (ord l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma Q_eq (hn : (ord l C : F) ≠ 0) :
    Q l C = (a2 l ^ 2 - 3 * (l - 5 * t1 l C)) * ((3 * (ord l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma R_eq (hn : (ord l C : F) ≠ 0) :
    R l C = (2 * a2 l ^ 3 - 9 * (a2 l * (l - 5 * t1 l C)) -
        27 * (4 * (a2 l * t1 l C) + 7 * t2 l C)) * (6 * (ord l C : F))⁻¹ *
        ((3 * (ord l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end Coords

section FinLocal

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma fin_local (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ Cstar l C, w (xc T) ≤ X)
    (h3n : w ((3 * (ord l C : F))⁻¹) ≤ ι) (h6n : w ((6 * (ord l C : F))⁻¹) ≤ ι)
    (hn0 : (ord l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have hX0 : 0 ≤ X := by linarith
  have w1 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2 : w (a2 l) ≤ X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    exact nonarchimedean_add_le w hna w1 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ Cstar l C, w ((derivative (f l)).eval (xc T)) ≤ X ^ 2 := by
    intro T hT
    have hxT := hx T hT
    rw [eval_derivative_legendre_cubic]
    refine nonarchimedean_add_le w hna (nonarchimedean_add_le w hna ?_ ?_) (hl.trans hX2)
    · exact absoluteValue_ofNat_mul_le w hint 3 (abv_pow_le w hxT 2)
    · exact (abv_mul_le w (absoluteValue_ofNat_mul_le w hint 2 ha2) hxT hX0).trans_eq (by ring)
  have hf : ∀ T ∈ Cstar l C, w ((f l).eval (xc T)) ≤ X ^ 3 := by
    intro T hT
    have hxT := hx T hT
    rw [eval_legendreCubic_factored]
    exact (abv_mul_le w (abv_mul_le w hxT (nonarchimedean_sub_le w hna hxT w1) hX0) (nonarchimedean_sub_le w hna hxT hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ Cstar l C,
      w (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T)) ≤ X ^ 3 := by
    intro T hT
    refine nonarchimedean_add_le w hna (absoluteValue_ofNat_mul_le w hint 2 (hf T hT)) ?_
    exact (abv_mul_le w (hx T hT) (hf' T hT) hX0).trans_eq (by ring)
  have hsx : w (sx l C) ≤ X := nonarchimedean_finsum_le w hna (cstar_finite l C) _ X hX0 hx
  have ht1 : w (t1 l C) ≤ X ^ 2 :=
    nonarchimedean_finsum_le w hna (cstar_finite l C) _ _ (by positivity) hf'
  have ht2 : w (t2 l C) ≤ X ^ 3 :=
    nonarchimedean_finsum_le w hna (cstar_finite l C) _ _ (by positivity) ht
  have hl5 : w (l - 5 * t1 l C) ≤ X ^ 2 := nonarchimedean_sub_le w hna (hl.trans hX2) (absoluteValue_ofNat_mul_le w hint 5 ht1)
  refine ⟨?_, ?_, ?_⟩
  · rw [P_eq l C hn0]
    refine nonarchimedean_add_le w hna (abv_mul_le w (nonarchimedean_sub_le w hna ha2 (absoluteValue_ofNat_mul_le w hint 3 hsx)) h3n hX0) ?_
    exact hl.trans (le_mul_of_one_le_right hX0 hι)
  · rw [Q_eq l C hn0]
    exact abv_mul_le w (nonarchimedean_sub_le w hna (abv_pow_le w ha2 2) (absoluteValue_ofNat_mul_le w hint 3 hl5))
      (abv_pow_le w h3n 2) (by positivity)
  · rw [R_eq l C hn0]
    have e1 : w (2 * a2 l ^ 3) ≤ X ^ 3 := absoluteValue_ofNat_mul_le w hint 2 (abv_pow_le w ha2 3)
    have e2 : w (9 * (a2 l * (l - 5 * t1 l C))) ≤ X ^ 3 :=
      absoluteValue_ofNat_mul_le w hint 9 ((abv_mul_le w ha2 hl5 hX0).trans_eq (by ring))
    have e3 : w (27 * (4 * (a2 l * t1 l C) + 7 * t2 l C)) ≤ X ^ 3 :=
      absoluteValue_ofNat_mul_le w hint 27 (nonarchimedean_add_le w hna (absoluteValue_ofNat_mul_le w hint 4
        ((abv_mul_le w ha2 ht1 hX0).trans_eq (by ring))) (absoluteValue_ofNat_mul_le w hint 7 ht2))
    have hA := nonarchimedean_sub_le w hna (nonarchimedean_sub_le w hna e1 e2) e3
    exact (abv_mul_le w (abv_mul_le w hA h6n (by positivity)) (abv_pow_le w h3n 2)
      (by positivity)).trans_eq (by ring)

end FinLocal

section InfLocal

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma abv_ofNat (w : AbsoluteValue F ℝ) (hnat : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, hnat]

lemma abv_sub_le' (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma inf_local (w : AbsoluteValue F ℝ) (hnat : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ Cstar l C, w (xc T) ≤ X) (hn0 : (ord l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (ord l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (ord_pos l C)
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have hNX3 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have hwN : w (ord l C : F) = N := hnat _
  have hcard : ((Cstar l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_cstar l C
  have hsum : ∀ (g : (Leg l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ Cstar l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ Cstar l C, g T) ≤ N * B := fun g B hB h =>
    (abv_finsum_le w (cstar_finite l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have ha2 : w (a2 l) ≤ 2 * X := by
    unfold a2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ Cstar l C, w ((derivative (f l)).eval (xc T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have hxT := hx T hT
    rw [eval_derivative_legendre_cubic]
    have e1 := w.add_le (3 * xc T ^ 2 + 2 * a2 l * xc T) l
    have e2 := w.add_le (3 * xc T ^ 2) (2 * a2 l * xc T)
    rw [abv_ofNat w hnat 3, map_mul, abv_ofNat w hnat 2, map_pow] at e2
    have p1 : w (xc T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxT 2
    have p2 : w (a2 l) * w (xc T) ≤ (2 * X) * X := mul_le_mul ha2 hxT (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ Cstar l C, w ((f l).eval (xc T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have hxT := hx T hT
    rw [eval_legendreCubic_factored]
    have q1 : w (xc T - 1) ≤ 2 * X := by
      have := abv_sub_le' w (xc T) 1
      rw [map_one] at this
      linarith
    have q2 : w (xc T - l) ≤ 2 * X := by
      have := abv_sub_le' w (xc T) l
      linarith
    exact (abv_mul_le w (abv_mul_le w hxT q1 hX0) q2 (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ Cstar l C,
      w (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (xc T)) (xc T * (derivative (f l)).eval (xc T))
    rw [abv_ofNat w hnat 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) hX0
    have := hf T hT
    nlinarith
  have hsx : w (sx l C) ≤ N * X := hsum _ X hX0 hx
  have ht1 : w (t1 l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have ht2 : w (t2 l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (ord l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, abv_ofNat w hnat 3, hwN]
  have h6 : w ((6 * (ord l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, abv_ofNat w hnat 6, hwN]
  have hl5 : w (l - 5 * t1 l C) ≤ X + 40 * N * X ^ 2 := by
    have := abv_sub_le' w l (5 * t1 l C)
    rw [abv_ofNat w hnat 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [P_eq l C hn0]
    have e1 := w.add_le ((a2 l - 3 * sx l C) * (3 * (ord l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := abv_sub_le' w (a2 l) (3 * sx l C)
    rw [abv_ofNat w hnat 3] at e2
    have e3 : w (a2 l - 3 * sx l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [Q_eq l C hn0, map_mul, map_pow, h3]
    have e1 := abv_sub_le' w (a2 l ^ 2) (3 * (l - 5 * t1 l C))
    rw [abv_ofNat w hnat 3, map_pow] at e1
    have p1 : w (a2 l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) ha2 2
    have e2 : w (a2 l ^ 2 - 3 * (l - 5 * t1 l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have e3 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := e3
  · rw [R_eq l C hn0, map_mul, map_mul, map_pow, h3, h6]
    have e1 := abv_sub_le' w (2 * a2 l ^ 3 - 9 * (a2 l * (l - 5 * t1 l C)))
      (27 * (4 * (a2 l * t1 l C) + 7 * t2 l C))
    have e2 := abv_sub_le' w (2 * a2 l ^ 3) (9 * (a2 l * (l - 5 * t1 l C)))
    have e3 := w.add_le (4 * (a2 l * t1 l C)) (7 * t2 l C)
    rw [abv_ofNat w hnat 27] at e1
    rw [abv_ofNat w hnat 2, abv_ofNat w hnat 9, map_pow, map_mul] at e2
    rw [abv_ofNat w hnat 4, abv_ofNat w hnat 7, map_mul] at e3
    have p1 : w (a2 l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) ha2 3
    have p2 : w (a2 l) * w (l - 5 * t1 l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul ha2 hl5 (w.nonneg _) (by positivity)
    have p3 : w (a2 l) * w (t1 l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul ha2 ht1 (w.nonneg _) (by positivity)
    have e4 : w (2 * a2 l ^ 3 - 9 * (a2 l * (l - 5 * t1 l C)) -
        27 * (4 * (a2 l * t1 l C) + 7 * t2 l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have e5 : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := e5

end InfLocal

section VeluPointHeight

lemma log_bound (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (hKb : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h16 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h16]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul hKb (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_bound2 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (hKb : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h16 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h16]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul hKb (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma fin_hint (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using IsogenyEstimate.G.PolynomialHeightBounds.fin_int_le v (k : ℤ)

lemma logHeight_a_le (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have h44 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h44]
  linarith

theorem velu_height_bound_of_torsionAbscissaNormBound (hCv : C3valP) (hCc : TorsionAbscissaNormBound) : V6a := by
  intro F _ _ _ l hl0 hl1 C _
  have hn : 0 < ord l C := ord_pos l C
  have hn0 : (ord l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (ord l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (ord l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (ord l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * ord l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * ord l C : ℕ) : F) = 6 * (ord l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (ord l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (ord l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hn0)
    have hnpos : 0 < v (ord l C : F) := FinitePlace.pos_iff.mpr hn0
    have h3pos : 0 < v (3 * (ord l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hn0)
    have hι1 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := fin_hint v (6 * ord l C)
      push_cast at this
      exact this
    have h6n3 : v (6 * (ord l C : F)) ≤ v (3 * (ord l C : F)) := by
      rw [show (6 : F) * (ord l C : F) = 2 * (3 * (ord l C : F)) by ring, map_mul]
      have := fin_hint v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (ord l C : F))]
    have h6n1 : v (6 * (ord l C : F)) ≤ v (ord l C : F) := by
      rw [map_mul]
      have := fin_hint v 6
      push_cast at this
      nlinarith [v.val.nonneg (ord l C : F)]
    have h3n : v ((3 * (ord l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos h6n3
    have h6n : v ((6 * (ord l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have hninv : (v (ord l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos h6n1
    have hx : ∀ T ∈ Cstar l C, v (xc T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := fin_C3 hCv v hl0 hl1 hn (nsmul_ord l C hT.1) hT.2
      have h2 : v (xc T) ≤ m * ((v (ord l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hninv 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hι1)
    obtain ⟨hP, hQ, hR⟩ := fin_local v.val (fun x y => v.add_le x y) (fin_hint v) l C (m * ι ^ 2) ι
      hX hι1 (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hι1))) hx h3n h6n hn0
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ hι1 hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (ord l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with hXd
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hXd]; nlinarith
    have hx : ∀ T ∈ Cstar l C, v (xc T) ≤ X := fun T hT =>
      inf_C3 hCc v hl0 hl1 hn (nsmul_ord l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := inf_local v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [hXd]; nlinarith)) hx hn0
    have hN6 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have hm3 : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have hcm : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab hbb
      rw [hc]
      have h1 := hN6 a hab
      have h2 := hm3 b hbb
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (hcm 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (hcm 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [hXd]; ring).trans
        (hcm 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [hXd]; ring).trans
        (hcm 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [hXd]; ring).trans
        (hcm 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := IsogenyEstimate.G.height_bound_of_local_bounds F (Fin 5) y l 3 9 (6 * ord l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set w6 : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with hw6
  have e1 : oneVelu l C = u * w6 := by
    funext i; fin_cases i <;> simp [oneVelu, hu, hw6]
  have e2 : w6 = IsogenyEstimate.G.projectivePointOfAffine y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [hw6, hy, IsogenyEstimate.G.projectivePointOfAffine, finSuccEquiv] <;> rfl
  have e3 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (oneVelu l C) ≤ logHeight₁ (a l) + logHeight (IsogenyEstimate.G.projectivePointOfAffine y) := by
    rw [e1]
    refine (logHeight_mul_le u w6).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [e3, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := logHeight_a_le l
  have hb1 := IsogenyEstimate.G.htBridge_hb1 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (ord l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact log_bound (ord l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * ord l C : ℕ) : ℝ)) = 6 * (ord l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ hd0]
  have hm := mul_le_mul_of_nonneg_left hL hd0.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end VeluPointHeight

def LegendreSubgroupStatement : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C], e0 l hl ∉ C →
      gam l C = (ord l C : Om) * l +
        ∑ᶠ T ∈ Cstar l C, (2 * a2 l * xc (T + e0 l hl) + 3 * xc (T + e0 l hl) ^ 2)

section VeluSecondHeight

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma e0_add_self (l : F) (hl : l ≠ 0) : e0 l hl + e0 l hl = 0 := by
  unfold e0
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, Leg])

theorem gamma_height_bound_of_legendreSubgroupHeightBound (hCv : C3valP) (hCc : TorsionAbscissaNormBound) (hC6 : LegendreSubgroupStatement) : V6b := by
  intro F _ _ _ l hl hl1 C _ he0
  have hn : 0 < ord l C := ord_pos l C
  have hn0 : (ord l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (ord l C : ℝ) := Nat.one_le_cast.mpr hn
  have hEE := e0_add_self l hl
  have hnegE : -e0 l hl = e0 l hl := neg_eq_of_add_eq_zero_right hEE
  have hS : ∀ T ∈ Cstar l C, (2 * ord l C) • (T + e0 l hl) = 0 ∧ T + e0 l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, nsmul_ord l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, hEE, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [hnegE] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * ord l C := by omega
  have descentField2 := hC6 F l hl hl1 C he0
  set y : Fin 1 → F := ![gam l C] with hy
  set c : ℝ := 28800 * (ord l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (ord l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * ord l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * ord l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * ord l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have hι1 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact fin_hint v _
    have hX0 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hι1)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have hlX : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hι1))
    have hx : ∀ T ∈ Cstar l C, v (xc (T + e0 l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := fin_C3 hCv v hl hl1 h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have w1 : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have ha2 : v.val (a2 l) ≤ m * ι ^ 2 := by
      unfold a2
      rw [AbsoluteValue.map_neg]
      exact nonarchimedean_add_le v.val hna w1 hlX
    fin_cases i
    show v (gam l C) ≤ _
    rw [descentField2]
    refine (nonarchimedean_add_le v.val hna (absoluteValue_natCast_mul_le v.val (fin_hint v) _ (hlX.trans hX2))
      (nonarchimedean_finsum_le v.val hna (cstar_finite l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact nonarchimedean_add_le v.val hna ((abv_mul_le v.val (absoluteValue_ofNat_mul_le v.val (fin_hint v) 2 ha2) (hx T hT)
      hX0).trans_eq (by ring)) (absoluteValue_ofNat_mul_le v.val (fin_hint v) 3 (abv_pow_le v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (ord l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with hXd
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hXd]; nlinarith
    have hX0 : 0 ≤ X := by linarith
    have hlX : v l ≤ X := hlm.trans (by rw [hXd]; nlinarith)
    have hx : ∀ T ∈ Cstar l C, v (xc (T + e0 l hl)) ≤ X := by
      intro T hT
      have h := inf_C3 hCc v hl hl1 h2n (hS T hT).1 (hS T hT).2
      rw [hXd, hN]
      push_cast at h
      linarith
    have hnat : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have ha2 : v.val (a2 l) ≤ 2 * X := by
      unfold a2
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := hlX
      linarith
    have hterm : ∀ T ∈ Cstar l C,
        v.val (2 * a2 l * xc (T + e0 l hl) + 3 * xc (T + e0 l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * a2 l * xc (T + e0 l hl)) (3 * xc (T + e0 l hl) ^ 2)
      rw [map_mul, abv_ofNat v.val hnat 2, abv_ofNat v.val hnat 3, map_pow] at e
      have hxT : v.val (xc (T + e0 l hl)) ≤ X := hx T hT
      have p1 : v.val (xc (T + e0 l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) hxT 2
      have p2 : v.val (a2 l) * v.val (xc (T + e0 l hl)) ≤ 2 * X * X :=
        mul_le_mul ha2 hxT (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((Cstar l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_cstar l C
    have hsum := (abv_finsum_le v.val (cstar_finite l C) _ _ hterm).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (gam l C) ≤ _
    rw [descentField2]
    have e := v.val.add_le ((ord l C : F) * l)
      (∑ᶠ T ∈ Cstar l C, (2 * a2 l * xc (T + e0 l hl) + 3 * xc (T + e0 l hl) ^ 2))
    rw [map_mul, hnat] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left hlX (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have p3 : 8 * N * X ^ 2 = c * m ^ 2 := by rw [hXd, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := IsogenyEstimate.G.height_bound_of_local_bounds F (Fin 1) y l 2 4 (2 * ord l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (gam l C) ≤ logHeight (IsogenyEstimate.G.projectivePointOfAffine y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![gam l C, 1] = IsogenyEstimate.G.projectivePointOfAffine y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := IsogenyEstimate.G.htBridge_hb1 F (gam l C)
  have hbl := IsogenyEstimate.G.htBridge_hb1 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (ord l C : ℝ)) := by
    rw [hc]
    exact log_bound2 (ord l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * ord l C : ℕ) : ℝ)) = 2 * (ord l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL hd0.le
  apply le_of_mul_le_mul_left _ hd0
  nlinarith [h1, hG, hm]

end VeluSecondHeight

end

end IsogenyEstimate.V.VeluHeightBounds
