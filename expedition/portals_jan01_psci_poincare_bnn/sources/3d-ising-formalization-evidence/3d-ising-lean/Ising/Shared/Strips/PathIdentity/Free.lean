import Ising.Shared.Strips.PathIdentity.Words

/-!
# Hop paths, free side: recursions and elementary properties

Consumer-facing lemmas about the labelled free paths of `HopInvDefs.lean`.

* Paths: `hopLabEnd_append`, `hopLabSign_append` (concatenation), `hopLabStep_eq_add`,
  `hopLabEnd_eq_add` (a path adds its displacement to the start configuration).
* Signs: `hopJW_of_not_vert` (horizontal steps have sign `1`), `hopJW_north`, `hopJW_south`
  (the sign of a vertical step as a product over the labels), `hopLabSign_of_not_vert`.
* Sums: `hopFreeWt_zero`, `hopFreeWt_succ` (first step), `hopFreeWt_succ_last` (last step: the
  forward transfer step), `hopFreeGF_zero`, `hopFreeGF_succ`, `hopFreeGF_succ_last`.
* Relations between the three sums: `hopFreeSum_eq_hopFreeWt`, `hopFreeWt_eq_sum_words`,
  `hopFreeGF_eq_sum`.
-/

open Finset

namespace Ising3D

/-! ### The free side -/

section Free

variable {n : ℕ}

/-- The empty labelled path ends where it starts. -/
@[simp]
theorem hopLabEnd_nil (c : Fin n → ℤ × ℤ) : hopLabEnd c [] = c :=
  rfl

/-- The end of a labelled path, first step split off. -/
@[simp]
theorem hopLabEnd_cons (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) (w : List (Fin n × HopDir)) :
    hopLabEnd c (s :: w) = hopLabEnd (hopLabStep c s) w :=
  rfl

/-- The end of a concatenation of labelled paths. -/
theorem hopLabEnd_append (c : Fin n → ℤ × ℤ) (w₁ w₂ : List (Fin n × HopDir)) :
    hopLabEnd c (w₁ ++ w₂) = hopLabEnd (hopLabEnd c w₁) w₂ :=
  List.foldl_append ..

/-- The sign weight of the empty labelled path. -/
@[simp]
theorem hopLabSign_nil (c : Fin n → ℤ × ℤ) : hopLabSign c [] = 1 :=
  rfl

/-- The sign weight of a labelled path, first step split off. -/
@[simp]
theorem hopLabSign_cons (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir)
    (w : List (Fin n × HopDir)) :
    hopLabSign c (s :: w) = hopJW c s * hopLabSign (hopLabStep c s) w :=
  rfl

/-- The sign weight is multiplicative along a concatenation of labelled paths. -/
theorem hopLabSign_append (c : Fin n → ℤ × ℤ) (w₁ w₂ : List (Fin n × HopDir)) :
    hopLabSign c (w₁ ++ w₂) = hopLabSign c w₁ * hopLabSign (hopLabEnd c w₁) w₂ := by
  induction w₁ generalizing c with
  | nil => simp
  | cons s w ih => simp [ih, mul_assoc]

/-- `(-1) ^ #{j : p j}` as a product of signs. -/
theorem hop_neg_one_pow_card (p : Fin n → Prop) [DecidablePred p] :
    (-1 : ℤ) ^ (univ.filter p).card = ∏ j, if p j then -1 else 1 := by
  rw [← Finset.prod_const, Finset.prod_filter]

/-- The product of the signs of two exclusive conditions is the sign of their disjunction. -/
theorem hop_sign_mul_of_not_and {p q : Prop} [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    (if p then (-1 : ℤ) else 1) * (if q then -1 else 1) = if p ∨ q then -1 else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- Horizontal steps have Jordan–Wigner sign `1`. -/
theorem hopJW_of_not_vert (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir)
    (h : hopDirVert s.2 = false) : hopJW c s = 1 := by
  obtain ⟨i, d⟩ := s
  cases d <;> simp_all [hopJW, hopDirVert]

/-- The Jordan–Wigner sign of a step up, as a product over the labels: a factor `-1` for
every label in the same row to the right and every label in the row above to the left. -/
theorem hopJW_north (c : Fin n → ℤ × ℤ) (i : Fin n) :
    hopJW c (i, HopDir.north) = ∏ j, if ((c j).2 = (c i).2 ∧ (c i).1 < (c j).1) ∨
      ((c j).2 = (c i).2 + 1 ∧ (c j).1 < (c i).1) then -1 else 1 := by
  simp only [hopJW, pow_add, hop_neg_one_pow_card, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ hop_sign_mul_of_not_and (by omega)

/-- The Jordan–Wigner sign of a step down, as a product over the labels: a factor `-1` for
every label in the same row to the left and every label in the row below to the right. -/
theorem hopJW_south (c : Fin n → ℤ × ℤ) (i : Fin n) :
    hopJW c (i, HopDir.south) = ∏ j, if ((c j).2 = (c i).2 ∧ (c j).1 < (c i).1) ∨
      ((c j).2 = (c i).2 - 1 ∧ (c i).1 < (c j).1) then -1 else 1 := by
  simp only [hopJW, pow_add, hop_neg_one_pow_card, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ hop_sign_mul_of_not_and (by omega)

/-- A path without vertical steps has sign weight `1`. -/
theorem hopLabSign_of_not_vert (c : Fin n → ℤ × ℤ) (w : List (Fin n × HopDir))
    (h : ∀ s ∈ w, hopDirVert s.2 = false) : hopLabSign c w = 1 := by
  induction w generalizing c with
  | nil => rfl
  | cons s w ih =>
    rw [hopLabSign_cons, hopJW_of_not_vert c s (h s (by simp)), one_mul]
    exact ih _ fun t ht ↦ h t (by simp [ht])

/-- A step adds the unit vector of its direction to the coordinate of its label. -/
theorem hopLabStep_eq_add (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) :
    hopLabStep c s = c + Pi.single s.1 (hopDirVec s.2) := by
  funext j
  unfold hopLabStep
  by_cases hj : j = s.1
  · subst hj
    simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- The end of a labelled path is the start plus the displacement of the path. -/
theorem hopLabEnd_eq_add (c : Fin n → ℤ × ℤ) (w : List (Fin n × HopDir)) :
    hopLabEnd c w = c + hopLabEnd 0 w := by
  induction w generalizing c with
  | nil => simp
  | cons s w ih =>
    rw [hopLabEnd_cons, ih, hopLabEnd_cons, ih (hopLabStep 0 s), hopLabStep_eq_add,
      hopLabStep_eq_add]
    abel

variable {R : Type*} [CommRing R]

/-- The weighted free sum over the paths of length `0`. -/
theorem hopFreeWt_zero (F : List HopDir → R) (c e : Fin n → ℤ × ℤ) :
    hopFreeWt F 0 c e = if c = e then F [] else 0 := by
  simp [hopFreeWt, sum_hopWords_zero]

/-- First-step recursion of the weighted free sum: the first step `s = (i, d)` contributes its
Jordan–Wigner sign and the letter `d` to the direction word. -/
theorem hopFreeWt_succ (F : List HopDir → R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeWt F (L + 1) c e = ∑ s : Fin n × HopDir,
      (hopJW c s : R) * hopFreeWt (fun ds ↦ F (s.2 :: ds)) L (hopLabStep c s) e := by
  unfold hopFreeWt
  rw [sum_hopWords_succ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [hopLabEnd_cons, hopLabSign_cons, List.map_cons, Int.cast_mul]
  split_ifs
  · ring
  · simp

/-- A constant factor of the weight comes out of the weighted free sum. -/
theorem hopFreeWt_const_mul (a : R) (F : List HopDir → R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeWt (fun ds ↦ a * F ds) L c e = a * hopFreeWt F L c e := by
  unfold hopFreeWt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · ring
  · simp

/-- The free generating function at length `0`. -/
theorem hopFreeGF_zero (y z : R) (c e : Fin n → ℤ × ℤ) :
    hopFreeGF y z 0 c e = if c = e then 1 else 0 := by
  simp [hopFreeGF, hopFreeWt_zero, hopHNum, hopVNum]

/-- First-step recursion of the free generating function. -/
theorem hopFreeGF_succ (y z : R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeGF y z (L + 1) c e = ∑ s : Fin n × HopDir,
      hopDirWt y z s.2 * (hopJW c s : R) * hopFreeGF y z L (hopLabStep c s) e := by
  unfold hopFreeGF
  rw [hopFreeWt_succ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [hopDirMono_cons]
  rw [hopFreeWt_const_mul]
  ring

/-- Last-step recursion of the weighted free sum (the forward transfer step): the last step
`s = (i, d)` arrives at `e` from the configuration `e - Pi.single i (hopDirVec d)`, and its
Jordan–Wigner sign is computed in that configuration. -/
theorem hopFreeWt_succ_last (F : List HopDir → R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeWt F (L + 1) c e = ∑ s : Fin n × HopDir,
      (hopJW (e - Pi.single s.1 (hopDirVec s.2)) s : R) *
        hopFreeWt (fun ds ↦ F (ds ++ [s.2])) L c (e - Pi.single s.1 (hopDirVec s.2)) := by
  unfold hopFreeWt
  rw [sum_hopWords_succ_last]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hiff : hopLabStep (hopLabEnd c w) s = e ↔
      hopLabEnd c w = e - Pi.single s.1 (hopDirVec s.2) := by
    rw [hopLabStep_eq_add, eq_sub_iff_add_eq]
  rw [hopLabEnd_append, hopLabSign_append]
  simp only [hopLabEnd_cons, hopLabEnd_nil, hopLabSign_cons, hopLabSign_nil, mul_one,
    List.map_append, List.map_cons, List.map_nil, hiff]
  by_cases h : hopLabEnd c w = e - Pi.single s.1 (hopDirVec s.2)
  · simp only [h, ↓reduceIte, Int.cast_mul]
    ring
  · simp [h]

/-- Last-step recursion of the free generating function. -/
theorem hopFreeGF_succ_last (y z : R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeGF y z (L + 1) c e = ∑ s : Fin n × HopDir,
      hopDirWt y z s.2 * (hopJW (e - Pi.single s.1 (hopDirVec s.2)) s : R) *
        hopFreeGF y z L c (e - Pi.single s.1 (hopDirVec s.2)) := by
  unfold hopFreeGF
  rw [hopFreeWt_succ_last]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [hopDirMono_concat]
  rw [hopFreeWt_const_mul]
  ring

/-- The signed count `hopFreeSum h v` is the weighted free sum for the indicator of the
direction words with `h` horizontal and `v` vertical letters. -/
theorem hopFreeSum_eq_hopFreeWt (h v : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeSum h v c e =
      hopFreeWt (fun ds ↦ if hopHNum ds = h ∧ hopVNum ds = v then (1 : ℤ) else 0) (h + v) c e := by
  unfold hopFreeSum hopFreeWt
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases he : hopLabEnd c w = e
  · by_cases hs : hopHNum (w.map Prod.snd) = h ∧ hopVNum (w.map Prod.snd) = v
    · simp [he, hs.1, hs.2]
    · have hs' : ¬ (hopHNum (w.map Prod.snd) = h ∧ hopVNum (w.map Prod.snd) = v ∧ True) := by
        simpa using hs
      simp only [he, hs, hs', ↓reduceIte, zero_mul]
  · simp [he]

/-- A weighted free sum is the combination of the integer free sums of the single direction
words. -/
theorem hopFreeWt_eq_sum_words (F : List HopDir → R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeWt F L c e = ∑ ds ∈ hopWords HopDir L,
      F ds * ((hopFreeWt (fun ds' ↦ if ds' = ds then (1 : ℤ) else 0) L c e : ℤ) : R) := by
  unfold hopFreeWt
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_eq_single (w.map Prod.snd)]
  · by_cases he : hopLabEnd c w = e <;> simp [he]
  · intro ds _ hne
    have hne' : ¬ w.map Prod.snd = ds := fun h ↦ hne h.symm
    simp [hne']
  · intro hmem
    exact absurd (mem_hopWords.mpr (by simpa using mem_hopWords.mp hw)) hmem

/-- The free generating function is the sum of `y ^ h * z ^ v` times the signed counts. -/
theorem hopFreeGF_eq_sum (y z : R) (L : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopFreeGF y z L c e =
      ∑ p ∈ antidiagonal L, y ^ p.1 * z ^ p.2 * ((hopFreeSum p.1 p.2 c e : ℤ) : R) := by
  have h1 : hopFreeGF y z L c e = ∑ w ∈ hopWords (Fin n × HopDir) L,
      y ^ hopHNum (w.map Prod.snd) * z ^ hopVNum (w.map Prod.snd) *
        (if hopLabEnd c w = e then (hopLabSign c w : R) else 0) := by
    unfold hopFreeGF hopFreeWt
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  rw [h1, hopStat_sum_antidiagonal _ _ L (fun w hw ↦ by simpa using mem_hopWords.mp hw)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨a, b⟩ := p
  obtain rfl : a + b = L := mem_antidiagonal.mp hp
  congr 1
  unfold hopFreeSum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases he : hopLabEnd c w = e
  · by_cases hs : hopHNum (w.map Prod.snd) = a ∧ hopVNum (w.map Prod.snd) = b
    · simp [he, hs.1, hs.2]
    · have hs' : ¬ (hopHNum (w.map Prod.snd) = a ∧ hopVNum (w.map Prod.snd) = b ∧ True) := by
        simpa using hs
      simp only [he, hs, hs', ↓reduceIte, Int.cast_zero]
  · simp [he]

end Free

end Ising3D
