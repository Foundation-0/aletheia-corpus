import Ising.Shared.Strips.PathIdentity.Translate

/-!
# Signed free labelled paths: last-step recursion in the pair `(h, v)` and displacement bounds

Two elementary facts on `hopFreeSum h v c e` (the signed number of labelled free paths from `c`
to `e` with `h` horizontal and `v` vertical steps) used by the constant-term encoding:

* `hopCT_freeSum_rec`: the recursion obtained by removing the last step. A horizontal last step
  of the label `i` contributes `hopFreeSum (h - 1) v c (e ∓ (1, 0)_i)`; a vertical last step
  contributes `hopFreeSum h (v - 1) c (e ∓ (0, 1)_i)` times the Jordan–Wigner sign of that step,
  evaluated in the configuration before the step.
* `hopCT_freeSum_eq_zero_of_fst`, `hopCT_freeSum_eq_zero_of_snd`: a label moves at most `h`
  horizontally and at most `v` vertically.
-/

open Finset

namespace Ising3D

variable {n : ℕ}

/-- A sum over the four hop directions. -/
theorem hopCT_sum_hopDir {M : Type*} [AddCommMonoid M] (f : HopDir → M) :
    ∑ d, f d = f HopDir.east + f HopDir.west + f HopDir.north + f HopDir.south := by
  have hu : (Finset.univ : Finset HopDir) =
      {HopDir.east, HopDir.west, HopDir.north, HopDir.south} := by
    ext d
    cases d <;> simp
  rw [hu]
  simp [Finset.sum_insert, add_assoc]

/-- The numbers of horizontal and vertical letters of a direction word extended by a last
letter. -/
theorem hopCT_num_concat (ds : List HopDir) (d : HopDir) :
    hopHNum (ds ++ [d]) = hopHNum ds + (if hopDirVert d then 0 else 1) ∧
      hopVNum (ds ++ [d]) = hopVNum ds + (if hopDirVert d then 1 else 0) := by
  cases d <;> simp [hopHNum, hopVNum, hopDirVert, List.countP_append]

/-- The weighted free sum for the indicator of the direction words that have `h` horizontal and
`v` vertical letters after the last letter `d` is appended: it is the free sum with one
horizontal step less for a horizontal `d`, with one vertical step less for a vertical `d`. -/
theorem hopCT_freeWt_concat (h v L : ℕ) (hL : h + v = L + 1) (d : HopDir)
    (c e : Fin n → ℤ × ℤ) :
    hopFreeWt (fun ds ↦ if hopHNum (ds ++ [d]) = h ∧ hopVNum (ds ++ [d]) = v then (1 : ℤ)
      else 0) L c e =
      if hopDirVert d then (if v = 0 then 0 else hopFreeSum h (v - 1) c e)
      else (if h = 0 then 0 else hopFreeSum (h - 1) v c e) := by
  simp only [hopCT_num_concat]
  cases hd : hopDirVert d
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rcases h with _ | h'
    · simp [hopFreeWt]
    · obtain rfl : L = h' + v := by omega
      simp [hopFreeSum_eq_hopFreeWt]
  · simp only [↓reduceIte, add_zero]
    rcases v with _ | v'
    · simp [hopFreeWt]
    · obtain rfl : L = h + v' := by omega
      simp [hopFreeSum_eq_hopFreeWt]

/-- A label moves horizontally by at most the number of horizontal steps of the path. -/
theorem hopCT_abs_fst_labEnd_le (w : List (Fin n × HopDir)) (c : Fin n → ℤ × ℤ) (i : Fin n) :
    |(hopLabEnd c w i).1 - (c i).1| ≤ (hopHNum (w.map Prod.snd) : ℤ) := by
  induction w generalizing c with
  | nil => simp [hopHNum]
  | cons s w ih =>
    obtain ⟨j, d⟩ := s
    have h1 := ih (hopLabStep c (j, d))
    have h2 : |(hopLabStep c (j, d) i).1 - (c i).1| ≤ if hopDirVert d then 0 else 1 := by
      unfold hopLabStep
      by_cases hij : i = j
      · subst hij
        cases d <;> simp [hopDirVec, hopDirVert]
      · cases d <;> simp [Function.update_of_ne hij, hopDirVert]
    have h3 : (hopHNum (((j, d) :: w).map Prod.snd) : ℤ) =
        hopHNum (w.map Prod.snd) + if hopDirVert d then 0 else 1 := by
      cases d <;> simp [hopHNum, hopDirVert]
    rw [hopLabEnd_cons, h3]
    calc |(hopLabEnd (hopLabStep c (j, d)) w i).1 - (c i).1|
        = |((hopLabEnd (hopLabStep c (j, d)) w i).1 - (hopLabStep c (j, d) i).1) +
            ((hopLabStep c (j, d) i).1 - (c i).1)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- A label moves vertically by at most the number of vertical steps of the path. -/
theorem hopCT_abs_snd_labEnd_le (w : List (Fin n × HopDir)) (c : Fin n → ℤ × ℤ) (i : Fin n) :
    |(hopLabEnd c w i).2 - (c i).2| ≤ (hopVNum (w.map Prod.snd) : ℤ) := by
  induction w generalizing c with
  | nil => simp [hopVNum]
  | cons s w ih =>
    obtain ⟨j, d⟩ := s
    have h1 := ih (hopLabStep c (j, d))
    have h2 : |(hopLabStep c (j, d) i).2 - (c i).2| ≤ if hopDirVert d then 1 else 0 := by
      unfold hopLabStep
      by_cases hij : i = j
      · subst hij
        cases d <;> simp [hopDirVec, hopDirVert]
      · cases d <;> simp [Function.update_of_ne hij, hopDirVert]
    have h3 : (hopVNum (((j, d) :: w).map Prod.snd) : ℤ) =
        hopVNum (w.map Prod.snd) + if hopDirVert d then 1 else 0 := by
      cases d <;> simp [hopVNum, hopDirVert, List.countP_cons]
    rw [hopLabEnd_cons, h3]
    calc |(hopLabEnd (hopLabStep c (j, d)) w i).2 - (c i).2|
        = |((hopLabEnd (hopLabStep c (j, d)) w i).2 - (hopLabStep c (j, d) i).2) +
            ((hopLabStep c (j, d) i).2 - (c i).2)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The free sum without steps. -/
theorem hopCT_freeSum_zero_zero (c e : Fin n → ℤ × ℤ) :
    hopFreeSum 0 0 c e = if c = e then 1 else 0 := by
  rw [hopFreeSum_eq_hopFreeWt, hopFreeWt_zero]
  simp [hopHNum, hopVNum]

/-- **Last-step recursion of the free sum.** For `h + v ≥ 1`, sorting the paths by their last
step: a step east or west of the label `i` (sign `1`) leaves `h - 1` horizontal steps, a step
north or south of the label `i` leaves `v - 1` vertical steps and carries the Jordan–Wigner
sign of the configuration before the step. -/
theorem hopCT_freeSum_rec (h v : ℕ) (c e : Fin n → ℤ × ℤ) (hL : 0 < h + v) :
    hopFreeSum h v c e =
      (if h = 0 then 0 else ∑ i : Fin n,
        (hopFreeSum (h - 1) v c (e - Pi.single i (1, 0)) +
          hopFreeSum (h - 1) v c (e + Pi.single i (1, 0)))) +
      (if v = 0 then 0 else ∑ i : Fin n,
        (hopJW (e - Pi.single i (0, 1)) (i, HopDir.north) *
            hopFreeSum h (v - 1) c (e - Pi.single i (0, 1)) +
          hopJW (e + Pi.single i (0, 1)) (i, HopDir.south) *
            hopFreeSum h (v - 1) c (e + Pi.single i (0, 1)))) := by
  obtain ⟨L, hL'⟩ : ∃ L, h + v = L + 1 := ⟨h + v - 1, by omega⟩
  have hw : ∀ i : Fin n, e - Pi.single i ((-1, 0) : ℤ × ℤ) = e + Pi.single i (1, 0) := by
    intro i
    rw [show ((-1, 0) : ℤ × ℤ) = -(1, 0) by simp, Pi.single_neg, sub_neg_eq_add]
  have hs : ∀ i : Fin n, e - Pi.single i ((0, -1) : ℤ × ℤ) = e + Pi.single i (0, 1) := by
    intro i
    rw [show ((0, -1) : ℤ × ℤ) = -(0, 1) by simp, Pi.single_neg, sub_neg_eq_add]
  rw [hopFreeSum_eq_hopFreeWt, hL', hopFreeWt_succ_last, Fintype.sum_prod_type]
  simp only [hopCT_sum_hopDir, hopCT_freeWt_concat h v L hL', hopDirVert, hopDirVec, hw, hs,
    Int.cast_id, Bool.false_eq_true, ↓reduceIte]
  have he : ∀ (i : Fin n) (x : Fin n → ℤ × ℤ), hopJW x (i, HopDir.east) = 1 := fun i x ↦ rfl
  have hwe : ∀ (i : Fin n) (x : Fin n → ℤ × ℤ), hopJW x (i, HopDir.west) = 1 := fun i x ↦ rfl
  simp only [he, hwe, one_mul]
  by_cases hh : h = 0 <;> by_cases hv : v = 0
  · omega
  · simp [hh, hv]
  · simp [hh, hv]
  · simp only [hh, hv, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- A label moves horizontally by at most the number of horizontal steps. -/
theorem hopCT_freeSum_eq_zero_of_fst (h v : ℕ) (c e : Fin n → ℤ × ℤ) (i : Fin n)
    (hi : (h : ℤ) < |(e i).1 - (c i).1|) : hopFreeSum h v c e = 0 := by
  unfold hopFreeSum
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hb := hopCT_abs_fst_labEnd_le w c i
  have hne : ¬ (hopHNum (w.map Prod.snd) = h ∧ hopVNum (w.map Prod.snd) = v ∧
      hopLabEnd c w = e) := by
    rintro ⟨h1, -, h3⟩
    rw [h3, h1] at hb
    exact absurd hb (not_le.mpr hi)
  simp only [hne, ↓reduceIte]

/-- A label moves vertically by at most the number of vertical steps. -/
theorem hopCT_freeSum_eq_zero_of_snd (h v : ℕ) (c e : Fin n → ℤ × ℤ) (i : Fin n)
    (hi : (v : ℤ) < |(e i).2 - (c i).2|) : hopFreeSum h v c e = 0 := by
  unfold hopFreeSum
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hb := hopCT_abs_snd_labEnd_le w c i
  have hne : ¬ (hopHNum (w.map Prod.snd) = h ∧ hopVNum (w.map Prod.snd) = v ∧
      hopLabEnd c w = e) := by
    rintro ⟨-, h2, h3⟩
    rw [h3, h2] at hb
    exact absurd hb (not_le.mpr hi)
  simp only [hne, ↓reduceIte]

end Ising3D
