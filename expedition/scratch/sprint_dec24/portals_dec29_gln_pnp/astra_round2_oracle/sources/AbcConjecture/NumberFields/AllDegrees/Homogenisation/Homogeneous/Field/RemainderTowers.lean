import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree homogenisationEta kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

private theorem radius_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ radius F := by
  unfold radius; positivity

private theorem pow_exponent_le_house_and_house_lt (hH : HouseLaws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ expo q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (expo q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ expo q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (expo q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem logHouse_sub_mul_log_le {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : lh y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [AbcNumberFields.UniformInequality.lh]
  linarith

private theorem mul_sub_le {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem remainderTowerValuesSmall_holds : RemainderTowerValuesSmall := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJ hq hqη _ hQr hz hbal hrem j a ha
  set x := z (u j)
  set i := expo q x
  have hx : x ≠ 0 := (hbal j).1
  have hk : (0 : ℝ) < scH k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold scH; push_cast; positivity
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := radius_nonneg F
  have hB : (1 : ℝ) ≤ 3 + radius F := by linarith
  obtain ⟨hqi, hqi1⟩ := pow_exponent_le_house_and_house_lt hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () 2) : ℝ) = i + 1 := by
      show ((expo q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have htau : homogenisedWeights (s := s) n k τ u (qT j () 2) * (scH k * J) = (1 / 4 + homogenisationEta k) * J := by
      show (1 / 4 + homogenisationEta k) / (scH k : ℝ) * (scH k * J) = _
      field_simp
    rw [hden, htau]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ lh x := by
        rw [← Real.log_pow]
        simp only [AbcNumberFields.UniformInequality.lh]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hqi.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hJ.le
      nlinarith
    · refine mul_sub_le ?_ hQr
      have hnum : homogenisedNumerators (s := s) n k q J z u c (qT j () 2) =
          (q : 𝓞 F) ^ (iQ n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logHouse_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (iQ n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (iQ n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ radius F * w (x : F) := hrem j w
        _ ≤ radius F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ radius F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hqi1.le hr0
        _ ≤ (3 + radius F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () 3) : ℝ) = iQ n k q J + 1 := by
      show ((iQ n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have htau : homogenisedWeights (s := s) n k τ u (qT j () 3) * (scH k * J) = (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) * J := by
      show (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) / (scH k : ℝ) * (scH k * J) = _
      field_simp
    rw [hden, htau]
    constructor
    · have hr : (0 : ℝ) < homogenizationDegree n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold homogenizationDegree; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg hJ.le (mul_pos hr hlogq).le)
      have h1 : (iQ n k q J : ℝ) * Real.log q < J / homogenizationDegree n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc hlogq
        have h3 : J / ((homogenizationDegree n k : ℝ) * Real.log q) * Real.log q = J / homogenizationDegree n k := by
          field_simp
        unfold iQ; nlinarith
      have h4 : J / (homogenizationDegree n k : ℝ) = 1 / homogenizationDegree n k * J := by ring
      nlinarith
    · refine mul_sub_le ?_ hQr
      have hnum : homogenisedNumerators (s := s) n k q J z u c (qT j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((iQ n k q J : ℝ) + 1) = ((iQ n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logHouse_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (hbal j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (iQ n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ radius F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hrem j w
      have hid : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (iQ n k q J + i + 1) - e ((((q : 𝓞 F) ^ (iQ n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hprod : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (iQ n k q J + 1) * (3 * ‖e (x : F)‖) + radius F * ‖e (x : F)‖ := by
        rw [← norm_mul, hid]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (iQ n k q J + i + 1) = (q : ℝ) ^ (iQ n k q J + 1) * (q : ℝ) ^ i := by ring
        have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (iQ n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hqi.trans hbx) hq0
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (iQ n k q J + 1) * 3 + radius F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (iQ n k q J + 1) * 3 + radius F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (iQ n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end AbcNumberFields.DegreeFree.Homog
