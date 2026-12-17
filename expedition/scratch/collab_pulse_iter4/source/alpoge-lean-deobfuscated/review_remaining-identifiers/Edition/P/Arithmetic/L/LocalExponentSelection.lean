/- Reading edition
Uses logarithmic floor estimates and finite place valuations to select bounded exponents,
then combines local costs with global height estimates.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations
import P.Arithmetic.S.SmallPrimeCostBound
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)
open Fintype (card)

namespace LocalExponentSelection

variable {F : Type} [Field F]

theorem abs_mul_pow_neg_le_one_iff (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have affine_height_linear_forms_le_add_const : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos affine_height_linear_forms_le_add_const _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

theorem abs_pow_div_le_one_iff (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have affine_height_linear_forms_le_add_const : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos affine_height_linear_forms_le_add_const _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith

theorem floor_div_bounds {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
    (⌊a / t⌋).natAbs ≤ W ∧ (⌊a / t⌋ : ℝ) * t ≤ a ∧ a ≤ ((⌊a / t⌋ + 1 : ℤ) : ℝ) * t := by
  have hq : |a / t| ≤ W := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact ha
  have h1 := Int.floor_le (a / t)
  have h2 := Int.lt_floor_add_one (a / t)
  have hlo : -(W : ℝ) ≤ a / t := (abs_le.1 hq).1
  have hhi : a / t ≤ W := (abs_le.1 hq).2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : -(W : ℤ) ≤ ⌊a / t⌋ := Int.le_floor.2 (by push_cast; linarith)
    have e2 : ⌊a / t⌋ ≤ (W : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  · have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  · have := mul_le_mul_of_nonneg_right h2.le ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    push_cast
    linarith


theorem sum_abs_log_places_eq_two_logHeight [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log (w x)| + ∑ᶠ w : FinitePlace F, |Real.log (w x)| =
      2 * Height.logHeight₁ x := by
  have hsupp : ∀ y : F, y ≠ 0 → (Function.support fun w : FinitePlace F => Real.posLog (w y)).Finite := by
    intro y hy
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.posLog_one]
  have hinv : ∀ w : FinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  have hinv' : ∀ w : InfinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  simp_rw [Real.abs_log_eq_posLog_add_posLog_inv, hinv, hinv']
  rw [finsum_add_distrib (hsupp x hx) (hsupp _ (inv_ne_zero hx))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 := NumberField.logHeight₁_eq x
  have e2 := NumberField.logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at e2
  linarith

theorem finitePlace_int_eq_one [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra hNonzero
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (SmallPrimeCostBound.place_natCast_le_one w _) hNonzero
  obtain ⟨q, hq, hqDvd, hqBound2⟩ := SmallPrimeCostBound.eventually_exists_prime w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) hqDvd).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by rw [hc]; push_cast; exact map_mul w _ _
  have h2 := SmallPrimeCostBound.place_natCast_le_one w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith

theorem exists_exponents_bracketing {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧ v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (floor_div_bounds ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := floor_div_bounds (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(abs_mul_pow_neg_le_one_iff v (hx l) hu _).2 h1, (abs_pow_div_le_one_iff v (hx l) hu _).2 h2⟩

theorem kappaWeight_le_kind_two {ι : Type} [Fintype ι] {κ : RectangleRepresentation ι} {W : ℕ} (D : ℕ) (hL : κ.IsAdmissible12 W)
    (hk : κ.kind = 2) : (κ.kindExponent D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.kindExponent D W = W + ∑ l, (κ.e l).natAbs := by simp [RectangleRepresentation.kindExponent, hk]
  have : κ.kindExponent D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this

theorem exists_kappa_infinite_place {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F] (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.kindExponent D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAvgNonneg : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have hSumLogBound : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, hValuationBracket⟩ := exists_exponents_bracketing w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hSumLogBound
  let κ : RectangleRepresentation ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.IsAdmissible12 W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, hValuationBracket, ?_⟩
  have hp := kappaWeight_le_kind_two D hL rfl
  calc (κ.kindExponent D W : ℝ) * -Real.log (w u) ≤ ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp

theorem neg_log_primorial_nonneg [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (SmallPrimeCostBound.place_natCast_le_one w _))

theorem log_norm_le_neg_log_primorial [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (SmallPrimeCostBound.place_natCast_le_one w _) hw
  have h1 := SmallPrimeCostBound.one_le_order_of_lt_one w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 := Real.log_pos (SmallPrimeCostBound.one_lt_absNorm8 w)
  have hOrderGe : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [SmallPrimeCostBound.neg_log_place_eq_order_mul w h0]
  nlinarith

theorem exists_kappa_finite_uniformizer {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (hSumNeZero : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.kindExponent D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have hLPos : 0 < L := Real.log_pos (SmallPrimeCostBound.one_lt_absNorm8 w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have hOrderU : order w u = 1 := by
    have h := SmallPrimeCostBound.neg_log_place_eq_order_mul w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ hLPos.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => SmallPrimeCostBound.neg_log_place_eq_order_mul w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos hLPos, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hExpBound : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 hLPos
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNeZero
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have hShiftBound : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(abs_mul_pow_neg_le_one_iff w.1 (hx l) hu _).2 ?_, (abs_pow_div_le_one_iff w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := neg_log_primorial_nonneg w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : RectangleRepresentation ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨hExpBound, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ => ⟨hOrderU, ?_⟩, ?_⟩
    · simpa [κ] using hShiftBound 0 le_rfl l
    · exact finitePlace_int_eq_one w hp hi₀ (hExpBound i₀)
    · have hCastEq10 : (κ.kindExponent D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, RectangleRepresentation.kindExponent]
      rw [hCastEq10, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : RectangleRepresentation ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨hExpBound, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h => absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using hShiftBound 1 zero_le_one l
    · have hCastEq10 : (κ.kindExponent D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, RectangleRepresentation.kindExponent]
      have hLogNormLe := log_norm_le_neg_log_primorial w hp
      rw [hCastEq10, ite_eq_right (by simp [κ]), hsum, ht]
      have hWNonneg22 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith

theorem exists_kappa_finite_trivial {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (hnNonneg : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.kindExponent D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 hnNonneg l (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩, ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [RectangleRepresentation.kindExponent]⟩
  simp [h1 l]

theorem exists_kappa_finite_small {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kindExponent D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, homogeneousEvaluation⟩ := exists_exponents_bracketing w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : RectangleRepresentation ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.IsAdmissible12 W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact homogeneousEvaluation l, ?_⟩
  exact mul_le_mul_of_nonneg_right (kappaWeight_le_kind_two D hL rfl) ht.le

theorem exists_kappa_finite_place {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop) [Decidable P]
    (hBounds2 : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.kindExponent D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (neg_log_primorial_nonneg w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := hBounds2 hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := exists_kappa_finite_small w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases hnNonneg : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := exists_kappa_finite_trivial w hx u W D hnNonneg
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h hnNonneg
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := exists_kappa_finite_uniformizer w hx hu D hwu hnNonneg hn
      refine ⟨κ, hL, hr, fun _ h => absurd h hnNonneg, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith

theorem abs_log_finitePlace_eq_order [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, SmallPrimeCostBound.neg_log_place_eq_order_mul w hz, abs_mul,
    abs_of_pos (Real.log_pos (SmallPrimeCostBound.one_lt_absNorm8 w)), Nat.cast_natAbs, Int.cast_abs]

theorem sum_abs_log_zero_or_ge [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (SmallPrimeCostBound.one_lt_absNorm8 w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => abs_log_finitePlace_eq_order w (hx l), ← Finset.sum_mul]
    push_cast
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos (∑ l, (order w (x l)).natAbs) with h | h
  · left
    rw [h]
    simp
  · right
    have : (1 : ℝ) ≤ (∑ l, (order w (x l)).natAbs : ℕ) := by exact_mod_cast h
    nlinarith

theorem finite_support_finite_places [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])

theorem sum_places_abs_log_eq_two_height [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have hFiniteSupport : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ hFiniteSupport]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => sum_abs_log_places_eq_two_logHeight (hx l)

theorem one_le_fieldConstant (F : Type) [Field F] [NumberField F] : 1 ≤ fieldConstant2 F := by
  have hOneLeD16 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hOneLeD16
  have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold fieldConstant2
  nlinarith

theorem parameter_lower_bounds {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E) (hIndexJ : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this hIndexJ ⊢
    linarith
  · nlinarith

theorem height_bound_combine {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (hCLeJ : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith

theorem local_sum_combine {d K W J archSum finiteSum archBound finiteBound X Y : ℝ} (hdNonneg : 0 ≤ d) (hK0 : 0 ≤ K) (hWNonneg22 : 0 ≤ W)
    (hIndexJ : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ archSum) (hSumBound : archSum + finiteSum ≤ 2 * (d * (K * J)))
    (hA : archBound ≤ (K + 1) * archSum + 3 * (K + 1) * W * d) (hB : finiteBound ≤ X + (K + 1) * W * Y + 2 * finiteSum + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * finiteSum) : archBound + finiteBound ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hIndexJ
  have hMulBound := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * archSum + (2 * K + 4) * finiteSum ≤ (2 * K + 4) * (archSum + finiteSum) := by nlinarith
  have hb : (2 * K + 4) * (archSum + finiteSum) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left hSumBound (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J := mul_le_mul_of_nonneg_left (by nlinarith) hdNonneg
  have hProdNonneg := mul_nonneg (mul_nonneg hdNonneg hJNonneg) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith

end LocalExponentSelection

open LocalExponentSelection in
theorem local_exponent_selection : LocalExponentSelection := by
  intro hPairFamilyNondeg hScale F ι _ _ _ _ K D W x J hK hOpenAux hW hx hIndexJ hHeight
  classical
  have hOneLeD16 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := one_le_fieldConstant F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, hJBound⟩ := parameter_lower_bounds hfE hIndexJ
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hJ1
  have hHeightSum : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at hHeight
    linarith
  have hUpperZero := sum_places_abs_log_eq_two_height hx (F := F)
  set archSum := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with hInfiniteLogSumDef
  set finiteSum := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with hFinite28
  have hInfSumNonneg : 0 ≤ archSum := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hFinSumNonneg : 0 ≤ finiteSum := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := finite_support_finite_places hx (F := F)
  obtain ⟨t, htBound, htSpec⟩ := hScale F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, hmBound, hS, hnS, hSumAux⟩ := hPairFamilyNondeg F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => sum_abs_log_zero_or_ge w hx
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (htSpec w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have hmNe : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : RectangleRepresentation ι, κ.IsAdmissible12 W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.kindExponent D W : ℝ) * -Real.log (w t) ≤ (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => exists_kappa_infinite_place w hx hTNeZero hW D (htSpec w).1 (htSpec w).2
  choose integerShift hKappaInfSpec using hinf
  have hfin := fun w : FinitePlace F => exists_kappa_finite_place w hx hmNe (hm1 w) D (w ∈ S') (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with hS4
  refine ⟨fun b => if b then t else (m : F), integerShift, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨hmNe, ?_⟩
      change ht (m : F) ≤ _
      have hmHeight : ArithmeticCore.HeightElimination.logHouse m ≤ 3 * finiteSum / finrank ℚ F + 2 * fieldConstant2 F := hmBound
      exact height_bound_combine (d := (finrank ℚ F : ℝ)) (B := 3 * finiteSum) (c := 2) (E := fieldConstant2 F) (by positivity)
        (by linarith) ((ArithmeticCore.V.QuotientClosure.height_le_log_house m).trans hmHeight) (by linarith)
    · refine ⟨hTNeZero, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) = archSum / W := by
        rw [hInfiniteLogSumDef, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : archSum / W ≤ archSum := div_le_self hInfSumNonneg (by exact_mod_cast hW)
      have h4 : archSum / W / finrank ℚ F ≤ archSum / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      have htHeight : ht t ≤ archSum / W / finrank ℚ F + 4 * fieldConstant2 F := by rw [← h1]; exact htBound
      exact height_bound_combine (d := (finrank ℚ F : ℝ)) (B := archSum) (c := 4) (E := fieldConstant2 F) (by positivity)
        (by linarith) (htHeight.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := hKappaInfSpec w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (htSpec w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun hNonzero => hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hNonzero))),
      hm1 w, hc, h1⟩
  · have hPowDvdPow : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((integerShift w).kindExponent D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := hKappaInfSpec w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have hInfPlaceBound : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((integerShift w).kindExponent D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * archSum + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [hInfiniteLogSumDef, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).kindExponent D W : ℝ) * -Real.log (w (m : F)) ≤
        (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) +
        (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
      intro w _
      obtain ⟨-, -, -, -, -, hp⟩ := hκ₁ w
      refine hp.trans ?_
      have hT : 0 ≤ -Real.log (w (m : F)) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (hm1 w))
      have h1 : ((card ι : ℝ) + 1) * W ≤ (K + 1) * W := mul_le_mul_of_nonneg_right (by linarith) hW'.le
      have h2 : (if w ∈ S' then ((card ι : ℝ) + 1) * W * -Real.log (w (m : F)) else 0) ≤
          (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) := by
        by_cases hP : w ∈ S'
        · rw [ite_eq_left hP, ite_eq_left hP]
          exact mul_le_mul_of_nonneg_right h1 hT
        · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]
      linarith
    have e1 : ∑ w ∈ S, (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) =
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have e2 : ∑ w ∈ S, (if w ∈ S' then -Real.log (w (m : F)) else 0) = ∑ w ∈ S', -Real.log (w (m : F)) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
    have hSumEq : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = finiteSum :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have hPrimorialBound : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (SmallPrimeCostBound.sum_neg_log_place_nat_le S (primorial_ne_zero W)).trans (mul_le_mul_of_nonneg_left ?_ hPowDvdPow)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have hLogFourLe : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left hLogFourLe hW'.le
        _ = 3 * W := by ring
    have hmLogBound : ∑ w ∈ S, ((κ₁ w).kindExponent D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * finiteSum + W * (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, hSumEq]
      have := mul_le_mul_of_nonneg_left hPrimorialBound hW'.le
      linarith
    have hmSumBound : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * finiteSum / W := hSumAux
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * finiteSum := by
      rw [le_div_iff₀ hW'] at hmSumBound
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((integerShift w).kindExponent D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).kindExponent D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((integerShift w).kindExponent D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).kindExponent D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((integerShift w).kindExponent D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).kindExponent D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact local_sum_combine hPowDvdPow hK0 hW'.le hJ1 hInfSumNonneg (by linarith) hInfPlaceBound hmLogBound hWY
    exact key

end ArithmeticCore.FixedDegree2
