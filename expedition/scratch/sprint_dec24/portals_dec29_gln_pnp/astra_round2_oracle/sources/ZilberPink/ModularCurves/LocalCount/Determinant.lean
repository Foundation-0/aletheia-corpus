import Mathlib
import ZilberPink.ModularCurves.LocalCount.Statements
import ZilberPink.ModularCurves.LocalCount.MonomialCounts
import ZilberPink.ModularCurves.LocalCount.DivisionMain
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.DeterminantStep₂

open MvPolynomial Finset Metric

noncomputable section





def integerForm (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem integerForm_coeff (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (integerForm B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold integerForm
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem integerForm_ne_zero (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    integerForm B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := integerForm_coeff B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem integerForm_isHomogeneous (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (integerForm (MonomialExponentsOn J D) w).IsHomogeneous D := by
  unfold integerForm
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [MonomialExponentsOn, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem integerForm_mem_supported (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    integerForm (MonomialExponentsOn J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold integerForm
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [MonomialExponentsOn, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra hJ
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j hJ)

theorem integerForm_eval (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (integerForm B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold integerForm
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem hH6_pos (ε : ℝ) (hε : 0 < ε) : 1 ≤ hH6 ε := by
  unfold hH6
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem e2_succ (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    AuxiliaryExponent δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * hH6 ε := by
  unfold AuxiliaryExponent
  have h1 := hH6_pos ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * hH6 ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem count_le (h1a : H1a) (h1b : H1b) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (hz8 : z ≤ 8) (J : Finset (Fin 8)) (hJ : J.card = z) :
    8 * (hH6 ε * (AuxiliaryExponent δ' ε + 1)) * (Red (z - 2) δ' (EightfoldAuxiliaryExponent δ' ε)).card ≤
      (MonomialExponentsOn J (EightfoldAuxiliaryExponent δ' ε)).card := by
  have he := e2_succ δ' ε hδ hε
  have hB := h1b J (AuxiliaryExponent δ' ε) (by rw [← Finset.card_pos, hJ]; omega)
  have hG := h1a (z - 2) δ' (EightfoldAuxiliaryExponent δ' ε) (by omega) (by omega) hδ
  have hD : EightfoldAuxiliaryExponent δ' ε + 1 ≤ 8 * (AuxiliaryExponent δ' ε + 1) := by unfold EightfoldAuxiliaryExponent; omega
  rw [hJ] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have h8 : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := AuxiliaryExponent δ' ε
  set h := hH6 ε
  calc 8 * (h * (E + 1)) * (Red (k + 3 - 2) δ' (EightfoldAuxiliaryExponent δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (EightfoldAuxiliaryExponent δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold EightfoldAuxiliaryExponent; exact hB





theorem pigeon {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (Λd : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ Λd) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λd)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * Λd)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v kb => ⌊(X : ℝ) * part kb.2 (S v kb.1)⌋
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * Λd := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * Λd := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * Λd := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * Λd := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hpart : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro kb
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((hpart kb.2 (S v kb.1)).trans (hS v kb.1)))
    have hc1 : (X : ℝ) * (B.card * X * Λd) ≤ ⌈(X : ℝ) * (B.card * X * Λd)⌉₊ := Nat.le_ceil _
    have hX0 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part kb.2 (S v kb.1))
      have h3 : (X : ℝ) * (-(B.card * X * Λd)) ≤ X * part kb.2 (S v kb.1) :=
        mul_le_mul_of_nonneg_left hp.1 hX0
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part kb.2 (S v kb.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part kb.2 (S v kb.1) ≤ X * (B.card * X * Λd) :=
        mul_le_mul_of_nonneg_left hp.2 hX0
      have h5 : (⌊(X : ℝ) * part kb.2 (S v kb.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part kb.2 (S v kb.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have hX0 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos hX0] at this
      rw [lt_div_iff₀ hX0]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem core {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp yv ypb : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e ρr Y X Λd ε0 : ℝ)
    (he : ∀ β ∈ B, ‖ypb β - ∑ γ ∈ Γ, φv β γ * yv γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ ρr)
    (hY : ∀ γ ∈ Γ, ‖yv γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (hlp : ∀ β ∈ B, ‖lp β‖ ≤ Λd)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ Λd) (hY0 : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * ypb β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * Λd * (e + Γ.card * (ρr * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    yv γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with hQdef
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖yv γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * yv γ := by
    have hG : ∀ β γ l, yv γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * yv γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * yv γ) := by
          rw [hQdef]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * yv γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * yv γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * ypb β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((ypb β - ∑ γ ∈ Γ, φv β γ * yv γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((ypb β - ∑ γ ∈ Γ, φv β γ * yv γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ)‖ ≤
        X * Λd * (e + Γ.card * (ρr * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ‖ ≤
        Γ.card * (ρr * Y) := by
      have h8 : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ‖ ≤
          ∑ _γ ∈ Γ, ρr * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at h8
      exact (norm_sum_le _ _).trans h8
    have h3 := norm_add_le (ypb β - ∑ γ ∈ Γ, φv β γ * yv γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ)
    have h4 : ‖(ypb β - ∑ γ ∈ Γ, φv β γ * yv γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * yv γ‖ ≤
          e + Γ.card * (ρr * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have h6 := hlp β hβ
    have hX0 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * Λd :=
      mul_le_mul h5 h6 (norm_nonneg _) hX0
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg hX0 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * ypb β - Q‖ ≤
      B.card * (X * Λd * (e + Γ.card * (ρr * Y))) := by
    rw [hdiff]
    have h9 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h9
    exact (norm_sum_le _ _).trans h9
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * ypb β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * ypb β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * ypb β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem box_count_lt_vector_count (X bB e : ℕ) (Λd : ℝ) (hΛ : 0 ≤ Λd) (hX1 : 1 ≤ X)
    (hX : 2 * (bB : ℝ) * Λd + 6 ≤ X) (hB : 4 * e ≤ bB) (hB1 : 1 ≤ bB) :
    (2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1) ^ e < (X + 1) ^ bB := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (bB * X * Λd)⌉₊ : ℝ) < (X : ℝ) * (bB * X * Λd) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X : ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ) + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * bB * Λd + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X : ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := one_le_pow₀ hXr
    have hlt : ((2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (bB * X * Λd)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt' (by omega)
      _ = (X + 1) ^ (4 * e) := by rw [← pow_mul]
      _ ≤ (X + 1) ^ bB := Nat.pow_le_pow_right (by omega) hB

theorem intMonomial_eq_prod_mul_scaledMonomial (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hlam : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : intMonomial (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * scaledMonomial x lam u β := by
  unfold intMonomial scaledMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [hlam j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem lp_le (lam : Fin 8 → ℝ) (Λ : ℝ) (hlam : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(hlam j).1])]
  exact pow_le_pow_left₀ (by linarith [(hlam j).1]) (hlam j).2 _

theorem norm_scaledMonomial_le_pow (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hlam : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖scaledMonomial x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold scaledMonomial
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [hlam j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [hlam j])) ?_ _
  exact (div_le_self (abs_nonneg _) (hlam j)).trans (hx j)

theorem num_bound (Tr Xr TD η Λd g b nn A mm : ℝ) (hT : 0 < Tr) (hY : TD * (2 / Xr) = 2 / Tr)
    (hZ : Xr * (TD * η) = 1 / Tr) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (hn0 : 0 ≤ nn) (hΛ : 0 ≤ Λd) (hm : 0 ≤ mm) (hA0 : 0 ≤ A)
    (hC : 2 * nn * A + A * Λd * (1 + 4 * mm) + 2 * A * A * Λd + 2 * A * Λd + 6 < Tr) :
    g * nn * (TD * (2 / Xr)) + b * (Xr * Λd * ((1 + 4 * mm) * η * TD + g * (2 * η * TD))) < 1 := by
  have h0 : g * nn * (TD * (2 / Xr)) + b * (Xr * Λd * ((1 + 4 * mm) * η * TD + g * (2 * η * TD))) =
      g * nn * (2 / Tr) + b * (Λd * ((1 + 4 * mm) + 2 * g) * (Xr * (TD * η))) := by
    rw [hY]; ring
  rw [h0, hZ]
  have h1 : g * nn * (2 / Tr) + b * (Λd * ((1 + 4 * mm) + 2 * g) * (1 / Tr)) =
      (2 * g * nn + b * Λd * (1 + 4 * mm) + 2 * b * g * Λd) / Tr := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * Λd * (1 + 4 * mm) ≤ A * Λd * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * Λd ≤ 2 * A * A * Λd := by gcongr
  have h5 : 0 ≤ 2 * A * Λd := by positivity
  nlinarith


theorem h6_main : H6 := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, ρ5, hΛ, hρ5, H⟩ := H5_holds δ' m hδ
  set D := EightfoldAuxiliaryExponent δ' ε with hDdef
  set n := hH6 ε * (AuxiliaryExponent δ' ε + 1) with hndef
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with hAdef
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with hC0
  have hΛD : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨ρ5 / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 hz8 hm hT0 hxT hrel hcl
  have hTC : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hT0
    push_cast at h2; linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hComplementaryDigitBandSum : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have hC6 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [hC0]; linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT1n : 1 ≤ T := by exact_mod_cast hT1
  set R : ℝ := ρ5 / 2 with hRdef
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
  have hrp0 : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with hηdef
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [hηdef, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hParameterPos : (0 : ℝ) < T := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hRr : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have hRr0 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le hrp0
  obtain ⟨lam, hlam, Hφ⟩ := H z x T U c (ρ5 / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 hz8 hm hxT hrel
    hcl (by rw [← hRdef]; linarith)
  have hlam1 : ∀ j, 1 ≤ lam j := fun j => (hlam j).1
  intro J hJ
  have hJz : J.card = z := by omega
  set B := MonomialExponentsOn J D with hBdef
  set Γ := Red (z - 2) δ' D with hΓdef
  have hBsub : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hΓsub : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hBsub
  have hΓA : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hΓsub
  set n' := (2 * D + 2) * T with hn'
  have hφex : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ5)) ∧
        (∀ w ∈ ball (0 : ℂ) ρ5, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖scaledMonomial x lam u β - ∑ γ ∈ Γ, φ γ (t u) * scaledMonomial x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := Hφ D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using hφex
  have hcoef : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖ZilberPinkModularCurves.aC l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (hBsub hβ)
    refine ZilberPinkModularCurves.A.cauchyEstimate_holds (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [hRdef]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) ρ5 :=
        closedBall_subset_ball (by rw [hRdef]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with hlpdef
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * ZilberPinkModularCurves.aC (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with hccdef
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [hccdef]
    show ‖lp β * ZilberPinkModularCurves.aC (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := lp_le lam Λ hlam D β (hBsub hβ)
    have h2 := hcoef β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖ZilberPinkModularCurves.aC (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖ZilberPinkModularCurves.aC (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) hΛD
      _ = Λ ^ D := mul_one _
  have hcount := count_le H1a_holds H1b_holds δ' ε hδ hε z hz3 hz8 J hJz
  have hB1 : 1 ≤ B.card := by
    have := monomialExponentsOn_nonempty J (by rw [← Finset.card_pos, hJz]; omega) (AuxiliaryExponent δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hXr : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [hXdef]; push_cast; rfl
  have hXT : (T : ℝ) ≤ X := by rw [hXr]; exact le_self_pow₀ hT1 (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine box_count_lt_vector_count X B.card _ (Λ ^ D) hΛD hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have hTC' := hTC
      rw [hC0] at hTC'
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := hcount
  obtain ⟨w, hw0, hwX, hwL⟩ := pigeon B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨integerForm B w, integerForm_ne_zero B w hw0, integerForm_isHomogeneous J D w, integerForm_mem_supported J D w, ?_⟩
  intro u hu
  rw [integerForm_eval]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with hPdef
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * scaledMonomial x lam u β := by
    rw [hPdef]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← intMonomial_eq_prod_mul_scaledMonomial x lam hlam1 u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := hcl.1 u hu
  have htR : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have hεn : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ hH6 ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * hH6 ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [hndef, hDdef]
    unfold EightfoldAuxiliaryExponent
    push_cast
    have h3 : (0 : ℝ) ≤ AuxiliaryExponent δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((AuxiliaryExponent δ' ε : ℝ) + 1) ≤ ε * hH6 ε * ((AuxiliaryExponent δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((hH6 ε : ℝ) * ((AuxiliaryExponent δ' ε : ℝ) + 1)) = ε * hH6 ε * ((AuxiliaryExponent δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) htR _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [hηdef]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hhalf : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have hmain := core B Γ n w lp (fun γ => scaledMonomial x lam u γ) (fun β => scaledMonomial x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => ZilberPinkModularCurves.aC l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (hBsub hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have h14 : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [h14]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (hBsub hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [hRdef]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) ρ5 :=
          closedBall_subset_ball (by rw [hRdef]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have ht2 : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := ZilberPinkModularCurves.A.A0b_holds (φ β γ) 0 R 1 hR hdc hb n (t u) ht2
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => norm_scaledMonomial_le_pow x lam hlam1 u T (hxT u hu) D γ (hΓsub hγ))
    (fun β _ => by
      have := hwX β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => lp_le lam Λ hlam D β (hBsub hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') hΛD (by positivity)
    (fun γ hγ l hl => by
      have := hwL (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [hccdef] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt hmain ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [hXr, pow_succ]; field_simp
    have hZ : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [hXr, hη]; field_simp; ring
    rw [hC0] at hTC
    exact num_bound T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m hParameterPos hY hZ hΓA hBA
      (Nat.cast_nonneg _) hn0 hΛD hm0 hA0 hTC
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end ZilberPinkModularCurves.H.DeterminantStep₂

namespace ZilberPinkModularCurves.H

theorem H6_holds : ZilberPinkModularCurves.H.H6 := DeterminantStep₂.h6_main

end ZilberPinkModularCurves.H
