module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcNumberFields.UniformInequality

private theorem gap_core {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s) (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h) (ho : 0 ≤ o)
    (hoh : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o) (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have hl24 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have hT0 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hG0 : 0 ≤ G := mul_nonneg hT0 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hT0 hs) (div_nonneg (mul_nonneg hT0 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hG0
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have h6 : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg hT0 (by linarith : (0:ℝ) ≤ q - 3)) (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg hT0 hs]
  have h8 : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h9 : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hG0 ho]
  have h10 : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h11 : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hG0) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have hTh : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith


private theorem size_nonneg_core {K D g q h o A : ℝ} (hg : 0 ≤ g) (hgK : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (hho : 0 ≤ h + o) (hA0 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD hho]

private theorem pointWeight_glueWeight {q r : ℕ} {h o A J : ℝ} (w : Letter r → ℝ) (hq : 2 ≤ q) (hr : 0 < r)
    (hJ : 0 < J) (ho : 0 ≤ o) : pointWeight q r (glueWeight q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : glueWeight q r h o A J w Letter.numer = (h + o) / J := by simp [glueWeight]
  have e2 : glueWeight q r h o A J w Letter.denom = (h + o) / J := by simp [glueWeight]
  have e3 : glueWeight q r h o A J w Letter.beta = (q * h - A + o) / (r * J) := by simp [glueWeight]
  have e4 : glueWeight q r h o A J w Letter.core = (A + o) / J := by simp [glueWeight]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) hJ]
    nlinarith [mul_nonneg ho hJ.le]
  rw [pointWeight, e1, e2, e3, e4, max_eq_left hb, max_self]

theorem gapLead : GapLead := by
  intro d q t s m κ h o A N w hd hq hh ho hoh hA0 hA hN
  have hr0 : 0 < maxOrder q t := by unfold maxOrder; positivity
  have hr2 : 2 ≤ maxOrder q t := by unfold maxOrder; nlinarith
  have hl6 : 6 * (s + 1) ≤ lenParam s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold lenParam; omega
  have hsl : 2 * s + 1 ≤ lenParam s q t := by omega
  have hrl : (s + 1) * maxOrder q t ≤ (maxOrder q t - 1) * lenParam s q t := by
    calc (s + 1) * maxOrder q t ≤ lenParam s q t := by
          unfold maxOrder lenParam
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (maxOrder q t - 1) * lenParam s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ leadPow q m := by unfold leadPow; nlinarith
  have hk : 10 * (2 * leadPow q m + 9 * d * q) ≤ calcSize s m κ d q t := by
    have hdq : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * leadPow q m ≤ calcSize s m κ d q t := by
      unfold calcSize sizeBound
      calc 100 * d * q * leadPow q m = 100 * d * q * 1 * (leadPow q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hdq (show 12 ≤ leadPow q m by omega)]
  set l := lenParam s q t with hl
  set T : ℝ := (TT m : ℝ) with hT
  set K' : ℝ := (leadPow q m : ℝ) with hK'
  have hT8 : 8 ≤ T := by rw [hT, TT]; push_cast; nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (maxOrder q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [maxOrder]; push_cast; ring
  have hlR : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by rw [hl, lenParam]; push_cast; ring
  have hG : (leadExp s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [leadExp, Nat.cast_mul, Nat.cast_sub hsl]; push_cast; ring
  have hg : (betaExp (maxOrder q t) s l m : ℝ) = T * ((maxOrder q t - 1) * l - (s + 1) * maxOrder q t) := by
    rw [betaExp, Nat.cast_mul, Nat.cast_sub hrl, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ maxOrder q t)]
    push_cast; ring
  have hK : (aExp q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [aExp, Nat.cast_mul, hG]
  have hD : (degBound s l m : ℝ) = 2 * T * (l + s) := by rw [degBound]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < maxOrder q t := by exact_mod_cast hr0
  have hJ : 0 < scaleOf d q m h := by unfold scaleOf; positivity
  have hW := pointWeight_glueWeight (h := h) (A := A) w (by omega : 2 ≤ q) hr0 hJ ho
  have hS : stageSize d q (maxOrder q t) s l m κ (glueWeight q (maxOrder q t) h o A (scaleOf d q m h) w) 0 =
      d / scaleOf d q m h * ((aExp q s l m + degBound s l m) * (h + o)
        - betaExp (maxOrder q t) s l m / (maxOrder q t : ℝ) * (q * h - A + o)) := by
    rw [stageSize, hW]; simp only [glueWeight]; simp
    field_simp
  have hl4 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast hl6
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hG0 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg hT0 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (betaExp (maxOrder q t) s l m : ℝ) / maxOrder q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : betaExp (maxOrder q t) s l m ≤ TT m * (l * maxOrder q t) := by
      unfold betaExp
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (betaExp (maxOrder q t) s l m : ℝ) ≤ TT m * (l * maxOrder q t) := by exact_mod_cast this
    rw [hT]; linarith
  have hqho : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((aExp q s l m : ℝ) + degBound s l m) * (h + o)
      - betaExp (maxOrder q t) s l m / (maxOrder q t : ℝ) * (q * h - A + o) := by
    apply size_nonneg_core (by positivity) _ (by positivity) (by positivity) hA0
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl hqho
    have e2 := mul_le_mul_of_nonneg_right hl4 hT0
    have e3 := mul_le_mul_of_nonneg_right hP' (mul_nonneg hG0 hh.le)
    have e4 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hG0 ho)
    have e5 := mul_le_mul_of_nonneg_right e2 hqho
    linarith only [e1, e3, e4, e5]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have hkR : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ calcSize s m κ d q t := by rw [hK']; exact_mod_cast hk
  have h1k : 1 / (calcSize s m κ d q t : ℝ) ≤ d / scaleOf d q m h * h := by
    rw [show (d : ℝ) / scaleOf d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold scaleOf; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) hkR
  have hoh' : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at hoh; linarith only [hoh, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := gap_core (u := (t : ℝ) + 1) hT8 hq' hs0 (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR hlR hP' hh ho hoh' hA hN
  have hdJ : 0 ≤ (d : ℝ) / scaleOf d q m h := by positivity
  have key' := mul_le_mul_of_nonneg_left key hdJ
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / scaleOf d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxOrder q t - 1) * l - (s + 1) * maxOrder q t) / maxOrder q t * (q * h - A + o)) +
          d / scaleOf d q m h * h := by gcongr
    _ = (d : ℝ) / scaleOf d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxOrder q t - 1) * l - (s + 1) * maxOrder q t) / maxOrder q t * (q * h - A + o) + h) := by ring
    _ ≤ _ := key'
    _ = _ := by ring

end AbcNumberFields.BinaryForm
