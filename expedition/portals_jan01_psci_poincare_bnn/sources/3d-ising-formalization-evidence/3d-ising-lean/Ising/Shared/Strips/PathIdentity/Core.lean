import Ising.Shared.Strips.PathIdentity.Free
import Ising.Shared.Strips.PathIdentity.Hard
import Ising.Shared.Strips.PathIdentity.Sign

/-!
# The hop identity: core induction

The proof of the identity between hard-core hop paths and signed labelled free paths
(`HopInvMain.lean`), for integer weights.

* `hopJW_eq_keySign`: the Jordan–Wigner sign of a step is `(-1) ^ m`, `m` the number of labels
  whose site lies strictly between the old and the new site of the moving label in the
  row-major order (`hopKey`).
* `hopFreeEps ε F L c`: the free sum from `c` with an arbitrary end weight `ε`.
* `hopFreeEps_comp_perm`: if `ε` is alternating, so is `c ↦ hopFreeEps ε F L c` (relabel the
  whole path); hence `hopFreeEps_eq_zero`: the sum vanishes when two labels of `c` share a site.
  This is the tail swap at the first collision.
* `hopFreeEps_altEnd`: for an injective `c`, the free sum with the alternating end weight
  `hopAltEnd b` is the inversion sign of `c` times the weighted number of hard-core paths
  (induction on the length; a first step into an occupied site contributes `0`, a first step to
  an empty site changes the inversion sign by its Jordan–Wigner sign, `hopInvSign_update`).
* `sum_sign_mul_hopFreeWt_eq`: the same statement written as a signed sum over the
  permutations of the end labelling.
-/

open Finset

namespace Ising3D

variable {n : ℕ}

/-! ### The Jordan–Wigner sign in terms of the row-major key -/

/-- The row-major order: by row, then by the position inside the row. -/
theorem hopKey_lt_iff (p q : ℤ × ℤ) :
    hopKey p < hopKey q ↔ p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1) :=
  Prod.Lex.toLex_lt_toLex

/-- The Jordan–Wigner sign of a step is the sign of the number of labels whose key lies
strictly between the keys of the old and of the new site of the moving label. -/
theorem hopJW_eq_keySign (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) :
    hopJW c s = hopKeySign (hopKey ∘ c) s.1 (hopKey (c s.1 + hopDirVec s.2)) := by
  obtain ⟨i, d⟩ := s
  cases d
  · symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hno : ¬ ((hopKey (c i) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i + hopDirVec .east)) ∨
        (hopKey (c i + hopDirVec .east) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i))) := by
      simp only [hopKey_lt_iff, hopDirVec, Prod.fst_add, Prod.snd_add]
      omega
    simp only [Function.comp_apply, hno, ↓reduceIte]
  · symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hno : ¬ ((hopKey (c i) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i + hopDirVec .west)) ∨
        (hopKey (c i + hopDirVec .west) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i))) := by
      simp only [hopKey_lt_iff, hopDirVec, Prod.fst_add, Prod.snd_add]
      omega
    simp only [Function.comp_apply, hno, ↓reduceIte]
  · rw [hopJW_north]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hiff : ((hopKey (c i) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i + hopDirVec .north)) ∨
        (hopKey (c i + hopDirVec .north) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i))) ↔
        (((c j).2 = (c i).2 ∧ (c i).1 < (c j).1) ∨
          ((c j).2 = (c i).2 + 1 ∧ (c j).1 < (c i).1)) := by
      simp only [hopKey_lt_iff, hopDirVec, Prod.fst_add, Prod.snd_add]
      omega
    simp only [Function.comp_apply, hiff]
  · rw [hopJW_south]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hiff : ((hopKey (c i) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i + hopDirVec .south)) ∨
        (hopKey (c i + hopDirVec .south) < hopKey (c j) ∧ hopKey (c j) < hopKey (c i))) ↔
        (((c j).2 = (c i).2 ∧ (c j).1 < (c i).1) ∨
          ((c j).2 = (c i).2 - 1 ∧ (c i).1 < (c j).1)) := by
      simp only [hopKey_lt_iff, hopDirVec, Prod.fst_add, Prod.snd_add]
      omega
    simp only [Function.comp_apply, hiff]

/-- The Jordan–Wigner sign is a sign: its square is `1`. -/
theorem hopJW_mul_self (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) : hopJW c s * hopJW c s = 1 := by
  rw [hopJW_eq_keySign]
  exact hopKeySign_mul_self _ _ _

/-- A step of the relabelled configuration `c ∘ σ` is the relabelling of a step of `c`. -/
theorem hopLabStep_comp_perm (c : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (d : HopDir) : hopLabStep (c ∘ σ) (i, d) = hopLabStep c (σ i, d) ∘ σ := by
  unfold hopLabStep
  rw [Function.update_comp_equiv]
  simp

/-- The Jordan–Wigner sign of a step of the relabelled configuration `c ∘ σ`. -/
theorem hopJW_comp_perm (c : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (d : HopDir) :
    hopJW (c ∘ σ) (i, d) = hopJW c (σ i, d) := by
  rw [hopJW_eq_keySign, hopJW_eq_keySign, ← Function.comp_assoc, hopKeySign_comp_perm]
  rfl

/-- After a step to a site that carries no label, the labelling is still injective. -/
theorem hopLabStep_injective {c : Fin n → ℤ × ℤ} (hc : Function.Injective c) {i : Fin n}
    {d : HopDir} (h : c i + hopDirVec d ∉ univ.image c) :
    Function.Injective (hopLabStep c (i, d)) := by
  have hfresh : ∀ j, c j ≠ c i + hopDirVec d := fun j hj ↦
    h (hj ▸ Finset.mem_image_of_mem c (Finset.mem_univ j))
  intro a b hab
  unfold hopLabStep at hab
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb] at hab
    exact absurd hab.symm (hfresh b)
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha] at hab
    exact absurd hab (hfresh a)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hc hab

/-- The set of sites of a labelling after a step is the hard-core step of its set of sites. -/
theorem image_hopLabStep {c : Fin n → ℤ × ℤ} (hc : Function.Injective c) (i : Fin n)
    (d : HopDir) : univ.image (hopLabStep c (i, d)) = hopHardStep (univ.image c) (c i, d) := by
  ext x
  simp only [hopLabStep, hopHardStep, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      left
      simp
    · right
      rw [Function.update_of_ne hj]
      exact ⟨fun h ↦ hj (hc h), j, rfl⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, by simp⟩
    · have hj : j ≠ i := fun h ↦ hne (by rw [h])
      exact ⟨j, by rw [Function.update_of_ne hj]⟩

/-! ### The free sum with a general end weight -/

/-- The free sum from `c` over the labelled paths of length `L`, weighted by a function `F` of
the direction word, the sign weight and an end weight `ε` of the final configuration. -/
def hopFreeEps (ε : (Fin n → ℤ × ℤ) → ℤ) (F : List HopDir → ℤ) (L : ℕ)
    (c : Fin n → ℤ × ℤ) : ℤ :=
  ∑ w ∈ hopWords (Fin n × HopDir) L,
    F (w.map Prod.snd) * hopLabSign c w * ε (hopLabEnd c w)

/-- The free sum with end weight over the paths of length `0`. -/
theorem hopFreeEps_zero (ε : (Fin n → ℤ × ℤ) → ℤ) (F : List HopDir → ℤ) (c : Fin n → ℤ × ℤ) :
    hopFreeEps ε F 0 c = F [] * ε c := by
  simp [hopFreeEps, sum_hopWords_zero]

/-- First-step recursion of the free sum with end weight. -/
theorem hopFreeEps_succ (ε : (Fin n → ℤ × ℤ) → ℤ) (F : List HopDir → ℤ) (L : ℕ)
    (c : Fin n → ℤ × ℤ) :
    hopFreeEps ε F (L + 1) c = ∑ s : Fin n × HopDir,
      hopJW c s * hopFreeEps ε (fun ds ↦ F (s.2 :: ds)) L (hopLabStep c s) := by
  unfold hopFreeEps
  rw [sum_hopWords_succ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [hopLabEnd_cons, hopLabSign_cons, List.map_cons]
  ring

/-- If the end weight is alternating, the free sum is alternating in the start labelling:
relabelling the whole path by `σ` is a weight-preserving bijection of the labelled paths. -/
theorem hopFreeEps_comp_perm (ε : (Fin n → ℤ × ℤ) → ℤ)
    (hε : ∀ e (σ : Equiv.Perm (Fin n)), ε (e ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ε e)
    (σ : Equiv.Perm (Fin n)) (L : ℕ) : ∀ (F : List HopDir → ℤ) (c : Fin n → ℤ × ℤ),
      hopFreeEps ε F L (c ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * hopFreeEps ε F L c := by
  induction L with
  | zero =>
    intro F c
    rw [hopFreeEps_zero, hopFreeEps_zero, hε]
    ring
  | succ L ih =>
    intro F c
    rw [hopFreeEps_succ, hopFreeEps_succ, Finset.mul_sum,
      ← Equiv.sum_comp (σ.prodCongr (Equiv.refl HopDir)) fun s ↦
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
          (hopJW c s * hopFreeEps ε (fun ds ↦ F (s.2 :: ds)) L (hopLabStep c s))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨i, d⟩ := s
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    rw [hopLabStep_comp_perm, ih, hopJW_comp_perm]
    ring

/-- With an alternating end weight, the free sum from a labelling in which two labels share a
site vanishes: exchanging the two labels along the whole path reverses the sign. -/
theorem hopFreeEps_eq_zero (ε : (Fin n → ℤ × ℤ) → ℤ)
    (hε : ∀ e (σ : Equiv.Perm (Fin n)), ε (e ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ε e)
    (F : List HopDir → ℤ) (L : ℕ) {c : Fin n → ℤ × ℤ} (hc : ¬ Function.Injective c) :
    hopFreeEps ε F L c = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, c i = c j ∧ i ≠ j := by
    simpa [Function.Injective] using hc
  have hswap : c ∘ Equiv.swap i j = c := by
    funext k
    simp only [Function.comp_apply]
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left, hij]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := hopFreeEps_comp_perm ε hε (Equiv.swap i j) L F c
  rw [hswap, Equiv.Perm.sign_swap hne] at h
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
  omega

/-! ### The core identity -/

/-- **Core identity.** For an injective labelling `c` and a labelling `b` with strictly
increasing row-major keys, the free sum from `c` with the alternating end weight of `b` is the
inversion sign of `c` times the weighted number of hard-core paths between the two sets of
sites. -/
theorem hopFreeEps_altEnd (b : Fin n → ℤ × ℤ) (hb : StrictMono (hopKey ∘ b)) (L : ℕ) :
    ∀ (F : List HopDir → ℤ) (c : Fin n → ℤ × ℤ), Function.Injective c →
      hopFreeEps (hopAltEnd b) F L c =
        hopInvSign (hopKey ∘ c) * hopHardWt F L (univ.image c) (univ.image b) := by
  induction L with
  | zero =>
    intro F c hc
    rw [hopFreeEps_zero, hopHardWt_zero, hopAltEnd_eq hopKey b hb c hc]
    split_ifs <;> ring
  | succ L ih =>
    intro F c hc
    rw [hopFreeEps_succ, hopHardWt_succ, Finset.sum_image fun i _ j _ h ↦ hc h, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hocc : c i + hopDirVec d ∈ univ.image c
    · have hninj : ¬ Function.Injective (hopLabStep c (i, d)) := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hocc
        have hji : j ≠ i := by
          rintro rfl
          have hv : hopDirVec d = 0 := by simpa using hj.symm
          cases d <;> simp [hopDirVec, Prod.ext_iff] at hv
        intro hinj
        refine hji (hinj ?_)
        simp [hopLabStep, Function.update_of_ne hji, hj]
      simp only [hocc, ↓reduceIte, mul_zero]
      rw [hopFreeEps_eq_zero _ (hopAltEnd_comp b) _ _ hninj, mul_zero]
    · have hinj := hopLabStep_injective hc hocc
      have hsign : hopInvSign (hopKey ∘ hopLabStep c (i, d)) =
          hopJW c (i, d) * hopInvSign (hopKey ∘ c) := by
        rw [hopJW_eq_keySign, ← hopInvSign_update]
        · rw [hopLabStep, Function.comp_update]
        · intro j hj
          refine ⟨fun h ↦ hj (hc (hopKey.injective h)), fun h ↦ hocc ?_⟩
          rw [← hopKey.injective h]
          exact Finset.mem_image_of_mem c (Finset.mem_univ j)
      simp only [hocc, ↓reduceIte]
      rw [ih _ _ hinj, image_hopLabStep hc, hsign]
      linear_combination (hopInvSign (hopKey ∘ c) *
        hopHardWt (fun ds ↦ F (d :: ds)) L (hopHardStep (univ.image c) (c i, d))
          (univ.image b)) * hopJW_mul_self c (i, d)

/-- The signed sum over the permutations of the end labelling is the free sum with the
alternating end weight. -/
theorem sum_sign_mul_hopFreeWt (b : Fin n → ℤ × ℤ) (F : List HopDir → ℤ) (L : ℕ)
    (c : Fin n → ℤ × ℤ) :
    ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤˣ) : ℤ) * hopFreeWt F L c (b ∘ π) =
      hopFreeEps (hopAltEnd b) F L c := by
  unfold hopFreeWt hopFreeEps hopAltEnd
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs
  · simp only [Int.cast_id]
    ring
  · simp

/-- **Hop identity, general start labelling, integer weights.** For an injective labelling
`c` and a labelling `b` with strictly increasing row-major keys, the signed sum of the free
sums from `c` to the relabellings `b ∘ π` is the inversion sign of `c` times the weighted
number of hard-core paths from the sites of `c` to the sites of `b`. -/
theorem sum_sign_mul_hopFreeWt_eq (b : Fin n → ℤ × ℤ) (hb : StrictMono (hopKey ∘ b))
    (F : List HopDir → ℤ) (L : ℕ) (c : Fin n → ℤ × ℤ) (hc : Function.Injective c) :
    ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤˣ) : ℤ) * hopFreeWt F L c (b ∘ π) =
      hopInvSign (hopKey ∘ c) * hopHardWt F L (univ.image c) (univ.image b) := by
  rw [sum_sign_mul_hopFreeWt, hopFreeEps_altEnd b hb L F c hc]

end Ising3D
