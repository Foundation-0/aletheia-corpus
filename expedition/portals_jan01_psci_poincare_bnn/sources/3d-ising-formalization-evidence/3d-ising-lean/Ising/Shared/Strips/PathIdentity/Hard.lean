import Ising.Shared.Strips.PathIdentity.Words

/-!
# Hop paths, hard-core side: recursions and elementary properties

Consumer-facing lemmas about the hard-core paths of `HopInvDefs.lean`.

* `mem_hopHardPaths`: the finite set `hopHardPaths L A` is the set of the hard-core move
  sequences of length `L` from `A` (`hopHardOK`).
* `hopHardStep_symmDiff`, `card_hopHardStep`: an allowed move flips the two ends of its bond and
  preserves the number of particles.
* `hopHardStep_injOn`: an allowed move is determined by the state it leads to, so a hard-core
  path is the same thing as its sequence of states.
* `hopHardWt_zero`, `hopHardWt_succ`: first-move recursion, a sum over the occupied sites `p`
  and the directions `d` with an empty target; `hopHardGF_zero`, `hopHardGF_succ` for the
  generating function (this is the hop operator with weight `y` on horizontal and `z` on
  vertical bonds).
* `hopHardWt_eq_zero_of_card_ne`: hard-core paths preserve the number of particles.
* Relations between the three sums: `hopHardCount_eq_hopHardWt`, `hopHardWt_eq_sum_words`,
  `hopHardGF_eq_sum`.
-/

open Finset

namespace Ising3D

/-! ### The hard-core side -/

section Hard

/-- The allowed moves: an occupied site and a direction with an empty target. -/
theorem mem_hopHardMoves {A : Finset (ℤ × ℤ)} {m : (ℤ × ℤ) × HopDir} :
    m ∈ hopHardMoves A ↔ m.1 ∈ A ∧ m.1 + hopDirVec m.2 ∉ A := by
  simp [hopHardMoves]

/-- `hopHardPaths L A` is the set of the hard-core move sequences of length `L` from `A`. -/
theorem mem_hopHardPaths {L : ℕ} {A : Finset (ℤ × ℤ)} {ms : List ((ℤ × ℤ) × HopDir)} :
    ms ∈ hopHardPaths L A ↔ ms.length = L ∧ hopHardOK A ms := by
  induction L generalizing A ms with
  | zero => cases ms <;> simp [hopHardPaths, hopHardOK]
  | succ L ih =>
    cases ms with
    | nil => simp [hopHardPaths]
    | cons m ms =>
      simp only [hopHardPaths, Finset.mem_disjiUnion, Finset.mem_map, mem_hopHardMoves,
        Function.Embedding.coeFn_mk, List.cons.injEq, ih, hopHardOK, List.length_cons,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨m', ⟨h1, h2⟩, ms', ⟨h3, h4⟩, rfl, rfl⟩
        exact ⟨h3, h1, h2, h4⟩
      · rintro ⟨h3, h1, h2, h4⟩
        exact ⟨m, ⟨h1, h2⟩, ms, ⟨h3, h4⟩, rfl, rfl⟩

/-- The final state of the empty move sequence. -/
@[simp]
theorem hopHardEnd_nil (A : Finset (ℤ × ℤ)) : hopHardEnd A [] = A :=
  rfl

/-- The final state of a move sequence, first move split off. -/
@[simp]
theorem hopHardEnd_cons (A : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) × HopDir)
    (ms : List ((ℤ × ℤ) × HopDir)) :
    hopHardEnd A (m :: ms) = hopHardEnd (hopHardStep A m) ms :=
  rfl

/-- The final state of a concatenation of move sequences. -/
theorem hopHardEnd_append (A : Finset (ℤ × ℤ)) (ms₁ ms₂ : List ((ℤ × ℤ) × HopDir)) :
    hopHardEnd A (ms₁ ++ ms₂) = hopHardEnd (hopHardEnd A ms₁) ms₂ :=
  List.foldl_append ..

/-- An allowed move changes the state by the two ends of its bond: the symmetric difference of
the new and the old state is `{p, p + hopDirVec d}`. -/
theorem hopHardStep_symmDiff {A : Finset (ℤ × ℤ)} {p : ℤ × ℤ} {d : HopDir} (hp : p ∈ A)
    (hq : p + hopDirVec d ∉ A) :
    symmDiff (hopHardStep A (p, d)) A = {p, p + hopDirVec d} := by
  have hne : p + hopDirVec d ≠ p := fun h ↦ hq (by rw [h]; exact hp)
  ext x
  simp only [hopHardStep, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton]
  by_cases hx : x = p
  · subst hx
    simp [hp, hne.symm]
  · by_cases hx' : x = p + hopDirVec d
    · subst hx'
      simp [hq]
    · simp [hx, hx']

/-- An allowed move preserves the number of particles. -/
theorem card_hopHardStep {A : Finset (ℤ × ℤ)} {p : ℤ × ℤ} {d : HopDir} (hp : p ∈ A)
    (hq : p + hopDirVec d ∉ A) : (hopHardStep A (p, d)).card = A.card := by
  have hq' : p + hopDirVec d ∉ A.erase p := fun h ↦ hq (Finset.mem_of_mem_erase h)
  rw [hopHardStep, Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem hp]
  have : 0 < A.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- Distinct directions have distinct unit vectors. -/
theorem hopDirVec_injective : Function.Injective hopDirVec := by
  intro a b h
  cases a <;> cases b <;> simp [hopDirVec] at h ⊢

/-- An allowed move is determined by the state it leads to: a hard-core path is the same thing
as its sequence of states. -/
theorem hopHardStep_injOn (A : Finset (ℤ × ℤ)) :
    Set.InjOn (hopHardStep A) (hopHardMoves A : Set ((ℤ × ℤ) × HopDir)) := by
  rintro ⟨p, d⟩ hm ⟨p', d'⟩ hm' h
  obtain ⟨hp, hq⟩ : p ∈ A ∧ p + hopDirVec d ∉ A := mem_hopHardMoves.mp (Finset.mem_coe.mp hm)
  obtain ⟨hp', hq'⟩ : p' ∈ A ∧ p' + hopDirVec d' ∉ A :=
    mem_hopHardMoves.mp (Finset.mem_coe.mp hm')
  have hs : ({p, p + hopDirVec d} : Finset (ℤ × ℤ)) = {p', p' + hopDirVec d'} := by
    rw [← hopHardStep_symmDiff hp hq, ← hopHardStep_symmDiff hp' hq', h]
  have hpp : p = p' := by
    have hmem : p ∈ ({p', p' + hopDirVec d'} : Finset (ℤ × ℤ)) := by
      rw [← hs]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact h1
    · rw [Finset.mem_singleton] at h1
      exact absurd (by rw [← h1]; exact hp) hq'
  subst hpp
  have hqq : p + hopDirVec d = p + hopDirVec d' := by
    have hmem : p + hopDirVec d ∈ ({p, p + hopDirVec d'} : Finset (ℤ × ℤ)) := by
      rw [← hs]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact absurd (by rw [h1]; exact hp) hq
    · exact Finset.mem_singleton.mp h1
  rw [hopDirVec_injective (add_left_cancel hqq)]

/-- A sum over the hard-core paths of length `L + 1`, split by the first move. -/
theorem sum_hopHardPaths_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (A : Finset (ℤ × ℤ))
    (f : List ((ℤ × ℤ) × HopDir) → M) :
    ∑ ms ∈ hopHardPaths (L + 1) A, f ms =
      ∑ p ∈ A, ∑ d, if p + hopDirVec d ∈ A then 0
        else ∑ ms ∈ hopHardPaths L (hopHardStep A (p, d)), f ((p, d) :: ms) := by
  simp only [hopHardPaths, Finset.sum_disjiUnion, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [hopHardMoves, Finset.sum_filter, Finset.sum_product]
  simp [ite_not]

variable {R : Type*} [CommRing R]

/-- The weighted hard-core sum over the paths of length `0`. -/
theorem hopHardWt_zero (F : List HopDir → R) (A B : Finset (ℤ × ℤ)) :
    hopHardWt F 0 A B = if A = B then F [] else 0 := by
  simp [hopHardWt, hopHardPaths]

/-- First-move recursion of the weighted hard-core sum: a sum over the occupied sites `p` and
the directions `d` whose target `p + hopDirVec d` is empty. -/
theorem hopHardWt_succ (F : List HopDir → R) (L : ℕ) (A B : Finset (ℤ × ℤ)) :
    hopHardWt F (L + 1) A B = ∑ p ∈ A, ∑ d, if p + hopDirVec d ∈ A then 0
      else hopHardWt (fun ds ↦ F (d :: ds)) L (hopHardStep A (p, d)) B := by
  unfold hopHardWt
  rw [sum_hopHardPaths_succ]
  rfl

/-- A constant factor of the weight comes out of the weighted hard-core sum. -/
theorem hopHardWt_const_mul (a : R) (F : List HopDir → R) (L : ℕ) (A B : Finset (ℤ × ℤ)) :
    hopHardWt (fun ds ↦ a * F ds) L A B = a * hopHardWt F L A B := by
  unfold hopHardWt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  split_ifs <;> simp

/-- Hard-core paths preserve the number of particles. -/
theorem hopHardWt_eq_zero_of_card_ne (L : ℕ) :
    ∀ (F : List HopDir → R) (A B : Finset (ℤ × ℤ)), A.card ≠ B.card → hopHardWt F L A B = 0 := by
  induction L with
  | zero =>
    intro F A B h
    have hne : ¬ A = B := fun h' ↦ h (by rw [h'])
    simp only [hopHardWt_zero, hne, ↓reduceIte]
  | succ L ih =>
    intro F A B h
    rw [hopHardWt_succ]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hq
    · rfl
    · exact ih _ _ _ (by rw [card_hopHardStep hp hq]; exact h)

/-- The hard-core generating function at length `0`. -/
theorem hopHardGF_zero (y z : R) (A B : Finset (ℤ × ℤ)) :
    hopHardGF y z 0 A B = if A = B then 1 else 0 := by
  simp [hopHardGF, hopHardWt_zero, hopHNum, hopVNum]

/-- First-move recursion of the hard-core generating function (the hop operator with weight
`y` on horizontal and `z` on vertical bonds). -/
theorem hopHardGF_succ (y z : R) (L : ℕ) (A B : Finset (ℤ × ℤ)) :
    hopHardGF y z (L + 1) A B = ∑ p ∈ A, ∑ d, if p + hopDirVec d ∈ A then 0
      else hopDirWt y z d * hopHardGF y z L (hopHardStep A (p, d)) B := by
  unfold hopHardGF
  rw [hopHardWt_succ]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp_rw [hopDirMono_cons]
  rw [hopHardWt_const_mul]

/-- The number `hopHardCount h v` is the weighted hard-core sum for the indicator of the
direction words with `h` horizontal and `v` vertical letters. -/
theorem hopHardCount_eq_hopHardWt (h v : ℕ) (A B : Finset (ℤ × ℤ)) :
    (hopHardCount h v A B : R) =
      hopHardWt (fun ds ↦ if hopHNum ds = h ∧ hopVNum ds = v then (1 : R) else 0) (h + v) A B := by
  unfold hopHardCount hopHardWt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  by_cases he : hopHardEnd A ms = B
  · by_cases hs : hopHNum (ms.map Prod.snd) = h ∧ hopVNum (ms.map Prod.snd) = v
    · simp [he, hs.1, hs.2]
    · have hs' : ¬ (hopHNum (ms.map Prod.snd) = h ∧ hopVNum (ms.map Prod.snd) = v ∧ True) := by
        simpa using hs
      simp only [he, hs, hs', ↓reduceIte, Nat.cast_zero]
  · simp [he]

/-- A weighted hard-core sum is the combination of the integer hard-core sums of the single
direction words. -/
theorem hopHardWt_eq_sum_words (F : List HopDir → R) (L : ℕ) (A B : Finset (ℤ × ℤ)) :
    hopHardWt F L A B = ∑ ds ∈ hopWords HopDir L,
      F ds * ((hopHardWt (fun ds' ↦ if ds' = ds then (1 : ℤ) else 0) L A B : ℤ) : R) := by
  unfold hopHardWt
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ms hms ↦ ?_
  rw [Finset.sum_eq_single (ms.map Prod.snd)]
  · by_cases he : hopHardEnd A ms = B <;> simp [he]
  · intro ds _ hne
    have hne' : ¬ ms.map Prod.snd = ds := fun h ↦ hne h.symm
    simp [hne']
  · intro hmem
    exact absurd (mem_hopWords.mpr (by simpa using (mem_hopHardPaths.mp hms).1)) hmem

/-- The hard-core generating function is the sum of `y ^ h * z ^ v` times the path counts. -/
theorem hopHardGF_eq_sum (y z : R) (L : ℕ) (A B : Finset (ℤ × ℤ)) :
    hopHardGF y z L A B =
      ∑ p ∈ antidiagonal L, y ^ p.1 * z ^ p.2 * (hopHardCount p.1 p.2 A B : R) := by
  have h1 : hopHardGF y z L A B = ∑ ms ∈ hopHardPaths L A,
      y ^ hopHNum (ms.map Prod.snd) * z ^ hopVNum (ms.map Prod.snd) *
        (if hopHardEnd A ms = B then (1 : R) else 0) := by
    unfold hopHardGF hopHardWt
    refine Finset.sum_congr rfl fun ms _ ↦ ?_
    split_ifs <;> simp
  rw [h1, hopStat_sum_antidiagonal _ _ L
    (fun ms hms ↦ by simpa using (mem_hopHardPaths.mp hms).1)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨a, b⟩ := p
  obtain rfl : a + b = L := mem_antidiagonal.mp hp
  congr 1
  unfold hopHardCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  by_cases he : hopHardEnd A ms = B
  · by_cases hs : hopHNum (ms.map Prod.snd) = a ∧ hopVNum (ms.map Prod.snd) = b
    · simp [he, hs.1, hs.2]
    · have hs' : ¬ (hopHNum (ms.map Prod.snd) = a ∧ hopVNum (ms.map Prod.snd) = b ∧ True) := by
        simpa using hs
      simp only [he, hs, hs', ↓reduceIte, Nat.cast_zero]
  · simp [he]

end Hard

end Ising3D
