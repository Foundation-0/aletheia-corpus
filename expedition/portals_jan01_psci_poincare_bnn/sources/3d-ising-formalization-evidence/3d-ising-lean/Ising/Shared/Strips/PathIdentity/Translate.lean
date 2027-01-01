import Ising.Shared.Strips.PathIdentity.Main

/-!
# Hop paths: translation invariance

Both sides of the hop identity are invariant under a common translation of the start and of
the end, and the row-major labelling commutes with translations.

* Free side: `hopJW_translate`, `hopLabStep_translate`, `hopLabEnd_translate`,
  `hopLabSign_translate`, `hopFreeWt_translate`, `hopFreeSum_translate`.
* Hard-core side: `hopHardStep_translate`, `hopHardWt_translate`, `hopHardCount_translate`.
* `hopCanon_translate`: the row-major labelling of a translated set.
-/

open Finset

namespace Ising3D

variable {n : ℕ}

/-- The Jordan–Wigner sign is invariant under a common translation of all labels. -/
theorem hopJW_translate (c : Fin n → ℤ × ℤ) (t : ℤ × ℤ) (s : Fin n × HopDir) :
    hopJW (fun j ↦ c j + t) s = hopJW c s := by
  obtain ⟨i, d⟩ := s
  cases d
  · rfl
  · rfl
  · simp only [hopJW, Prod.fst_add, Prod.snd_add]
    congr 2 <;>
      exact congrArg _ (Finset.filter_congr fun j _ ↦ by omega)
  · simp only [hopJW, Prod.fst_add, Prod.snd_add]
    congr 2 <;>
      exact congrArg _ (Finset.filter_congr fun j _ ↦ by omega)

/-- A step commutes with a common translation of all labels. -/
theorem hopLabStep_translate (c : Fin n → ℤ × ℤ) (t : ℤ × ℤ) (s : Fin n × HopDir) :
    hopLabStep (fun j ↦ c j + t) s = fun j ↦ hopLabStep c s j + t := by
  funext j
  unfold hopLabStep
  by_cases hj : j = s.1
  · subst hj
    simp [add_right_comm]
  · simp [Function.update_of_ne hj]

/-- The end of a path commutes with a common translation of all labels. -/
theorem hopLabEnd_translate (c : Fin n → ℤ × ℤ) (t : ℤ × ℤ) (w : List (Fin n × HopDir)) :
    hopLabEnd (fun j ↦ c j + t) w = fun j ↦ hopLabEnd c w j + t := by
  induction w generalizing c with
  | nil => rfl
  | cons s w ih => rw [hopLabEnd_cons, hopLabStep_translate, ih, hopLabEnd_cons]

/-- The sign weight of a path is invariant under a common translation of all labels. -/
theorem hopLabSign_translate (c : Fin n → ℤ × ℤ) (t : ℤ × ℤ) (w : List (Fin n × HopDir)) :
    hopLabSign (fun j ↦ c j + t) w = hopLabSign c w := by
  induction w generalizing c with
  | nil => rfl
  | cons s w ih => rw [hopLabSign_cons, hopJW_translate, hopLabStep_translate, ih, hopLabSign_cons]

/-- The weighted free sum is invariant under a common translation of start and end. -/
theorem hopFreeWt_translate {R : Type*} [CommRing R] (F : List HopDir → R) (L : ℕ)
    (c e : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    hopFreeWt F L (fun j ↦ c j + t) (fun j ↦ e j + t) = hopFreeWt F L c e := by
  unfold hopFreeWt
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hiff : (hopLabEnd (fun j ↦ c j + t) w = fun j ↦ e j + t) ↔ hopLabEnd c w = e := by
    rw [hopLabEnd_translate]
    constructor
    · intro h
      funext j
      exact add_right_cancel (congrFun h j)
    · rintro rfl
      rfl
  simp only [hiff, hopLabSign_translate]

/-- The signed free count is invariant under a common translation of start and end. -/
theorem hopFreeSum_translate (h v : ℕ) (c e : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    hopFreeSum h v (fun j ↦ c j + t) (fun j ↦ e j + t) = hopFreeSum h v c e := by
  rw [hopFreeSum_eq_hopFreeWt, hopFreeSum_eq_hopFreeWt, hopFreeWt_translate]

/-- A hard-core step commutes with translation. -/
theorem hopHardStep_translate (A : Finset (ℤ × ℤ)) (t p : ℤ × ℤ) (d : HopDir) :
    hopHardStep (A.image (· + t)) (p + t, d) = (hopHardStep A (p, d)).image (· + t) := by
  simp only [hopHardStep]
  rw [Finset.image_insert, Finset.image_erase (add_left_injective t), add_right_comm]

/-- The weighted hard-core sum is invariant under a common translation of start and end. -/
theorem hopHardWt_translate {R : Type*} [CommRing R] (t : ℤ × ℤ) (L : ℕ) :
    ∀ (F : List HopDir → R) (A B : Finset (ℤ × ℤ)),
      hopHardWt F L (A.image (· + t)) (B.image (· + t)) = hopHardWt F L A B := by
  have hinj : Function.Injective (· + t : ℤ × ℤ → ℤ × ℤ) := add_left_injective t
  induction L with
  | zero =>
    intro F A B
    simp only [hopHardWt_zero, (Finset.image_injective hinj).eq_iff]
  | succ L ih =>
    intro F A B
    rw [hopHardWt_succ, hopHardWt_succ, Finset.sum_image fun x _ y _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hmem : p + t + hopDirVec d ∈ A.image (· + t) ↔ p + hopDirVec d ∈ A := by
      rw [add_right_comm]
      exact hinj.mem_finset_image
    simp only [hmem, hopHardStep_translate, ih]

/-- The number of hard-core paths is invariant under a common translation of start and end. -/
theorem hopHardCount_translate (h v : ℕ) (A B : Finset (ℤ × ℤ)) (t : ℤ × ℤ) :
    hopHardCount h v (A.image (· + t)) (B.image (· + t)) = hopHardCount h v A B := by
  have h1 := hopHardCount_eq_hopHardWt (R := ℤ) h v (A.image (· + t)) (B.image (· + t))
  rw [hopHardWt_translate, ← hopHardCount_eq_hopHardWt] at h1
  exact_mod_cast h1

/-- The row-major labelling commutes with translation. -/
theorem hopCanon_translate (A : Finset (ℤ × ℤ)) (hA : A.card = n) (t : ℤ × ℤ)
    (hA' : (A.image (· + t)).card = n) :
    hopCanon (A.image (· + t)) hA' = fun i ↦ hopCanon A hA i + t := by
  symm
  refine hopCanon_unique _ hA' _ (fun i j hij ↦ ?_)
    (fun i ↦ Finset.mem_image_of_mem _ (hopCanon_mem A hA i))
  have h := hopCanon_strictMono A hA hij
  simp only [Function.comp_apply, hopKey_lt_iff, Prod.fst_add, Prod.snd_add] at h ⊢
  omega

end Ising3D
