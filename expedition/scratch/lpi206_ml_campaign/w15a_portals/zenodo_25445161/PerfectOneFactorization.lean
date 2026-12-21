import Mathlib

/-!
A cyclic perfect one-factorization of K₆₄.

Label the vertices by the residues modulo 63 and a point at infinity (vertex 63).
One matching suffices to specify the construction. Develop it by all 63 translations,
each fixing infinity. To verify edge coverage we translate one endpoint to 0 or infinity.
To verify connectivity we translate one of the two factors back to the starter.
-/

namespace Cyclic64

/-- Entry v is the partner of vertex v. In particular, 0 is paired with infinity. -/
private def starter (v : Fin 64) : Fin 64 :=
  let mates : List (Fin 64) :=
    [63, 43, 15, 62, 37, 39, 20, 60, 45, 29, 22, 12, 11, 52, 21,  2,
     31, 25, 53, 55,  6, 14, 10, 54, 41, 17, 48, 50, 46,  9, 32, 16,
     30, 44, 40, 51, 61,  4, 57,  5, 34, 24, 47,  1, 33,  8, 28, 42,
     26, 58, 27, 35, 13, 18, 23, 19, 59, 38, 49, 56,  7, 36,  3,  0]
  -- A missing entry would be a fixed point, excluded by starter_matching below.
  mates.getD v.val v

private def shift (i : Fin 63) (v : Fin 64) : Fin 64 :=
  if h : v.val < 63 then (i + (⟨v.val, h⟩ : Fin 63)).castSucc else v

/-- Conjugating the starter by translation adds i to each finite endpoint. -/
private def mate (i : Fin 63) (v : Fin 64) : Fin 64 :=
  shift i (starter (shift (-i) v))

private theorem starter_matching : ∀ v, starter (starter v) = v ∧ starter v ≠ v := by
  decide +kernel

private theorem add_inverse (i j : Fin 63) :
    -i + (i + j) = j ∧ i + (-i + j) = j := by
  constructor <;> apply Fin.ext <;>
    simp only [Fin.neg_def, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  · rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  · rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt i.isLt),
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private theorem shift_zero (v : Fin 64) : shift 0 v = v := by
  unfold shift
  split
  · rw [Fin.zero_add]
    rfl
  · rfl

private theorem shift_add (i j : Fin 63) (v : Fin 64) :
    shift (i + j) v = shift i (shift j v) := by
  by_cases h : v.val < 63
  · simp only [shift, h, Fin.val_castSucc, Fin.isLt, ↓reduceDIte]
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.add_assoc]
  · simp [shift, h]

private theorem shift_inverse (i : Fin 63) (v : Fin 64) :
    shift (-i) (shift i v) = v ∧ shift i (shift (-i) v) = v := by
  have h := add_inverse i 0
  rw [Fin.add_zero, Fin.add_zero] at h
  rw [← shift_add, ← shift_add, h.1, h.2, shift_zero]
  exact ⟨rfl, rfl⟩

private theorem shift_inj (i : Fin 63) {v w : Fin 64} (h : shift i v = shift i w) : v = w := by
  have e := congrArg (shift (-i)) h
  rw [(shift_inverse i v).1, (shift_inverse i w).1] at e
  exact e

/-- The same translation acts on vertices and factor indices. -/
private theorem mate_shift (k i : Fin 63) (v : Fin 64) :
    mate (k + i) (shift k v) = shift k (mate i v) := by
  have h : shift (-(k + i)) (shift k v) = shift (-i) v := by
    apply shift_inj (k + i)
    rw [(shift_inverse (k + i) _).2, shift_add, (shift_inverse i v).2]
  unfold mate
  rw [h, shift_add]

private theorem factors (i : Fin 63) :
    Function.Involutive (mate i) ∧ ∀ v, mate i v ≠ v := by
  constructor
  · intro v
    unfold mate
    rw [(shift_inverse i _).1, (starter_matching _).1, (shift_inverse i _).2]
  · intro v hv
    have e := congrArg (shift (-i)) hv
    unfold mate at e
    rw [(shift_inverse i _).1] at e
    exact (starter_matching _).2 e

-- Each vertex orbit has a representative at which we check unique edge coverage.
private theorem representatives : ∀ u : Fin 64, ∃ k, shift k u = 0 ∨ shift k u = 63 := by
  decide +kernel

private theorem anchored :
    ∀ u : Fin 64, (u = 0 ∨ u = 63) → ∀ v : Fin 64, u ≠ v →
      ∃ i, mate i u = v ∧ ∀ j, mate j u = v → j = i := by
  decide +kernel

private theorem coverage (u v : Fin 64) (huv : u ≠ v) : ∃! i, mate i u = v := by
  obtain ⟨k, hk⟩ := representatives u
  obtain ⟨i, hi, hu⟩ := anchored (shift k u) hk (shift k v) (fun e => huv (shift_inj k e))
  refine ⟨-k + i, shift_inj k ?_, ?_⟩
  · rw [← mate_shift, (add_inverse k i).2, hi]
  · intro j hj
    have h : k + j = i := hu _ (by rw [mate_shift, hj])
    rw [← h, (add_inverse k j).1]

/-- The set of vertices visited in n alternating pairs of steps, stored as bits.
Each round records x and f x, then continues at g (f x). -/
private def walk (f g : Fin 64 → Fin 64) : Nat → Fin 64 → Nat
  | 0, _ => 0
  | n + 1, x => 2 ^ x.val ||| 2 ^ (f x).val ||| walk f g n (g (f x))

private theorem visits_all :
    ∀ d : Fin 63, d ≠ 0 → walk starter (mate d) 32 63 = 2 ^ 64 - 1 := by
  decide +kernel

/-- Invariance under both matchings propagates the initial color to every set bit. -/
private theorem color_walk (f g : Fin 64 → Fin 64) (c : Fin 64 → Bool)
    (hf : ∀ v, c (f v) = c v) (hg : ∀ v, c (g v) = c v)
    (n : Nat) (x y : Fin 64) (h : (walk f g n x).testBit y.val = true) : c y = c x := by
  induction n generalizing x with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, Fin.val_inj] at h
    rcases h with (rfl | rfl) | h
    · rfl
    · exact hf x
    · exact (ih _ h).trans ((hg _).trans (hf _))

private theorem color_constant (i j : Fin 63) (hij : i ≠ j) (c : Fin 64 → Bool)
    (hi : ∀ v, c (mate i v) = c v) (hj : ∀ v, c (mate j v) = c v)
    (u v : Fin 64) : c u = c v := by
  let d := -i + j
  have hd : i + d = j := (add_inverse i j).2
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, Fin.add_zero] at hd
    exact hij hd
  -- Pulling c back along translation by i gives an invariant coloring for factors 0 and d.
  let b := fun x => c (shift i x)
  have hs (x) : b (starter x) = b x := by
    have h := hi (shift i x)
    unfold mate at h
    rw [(shift_inverse i x).1] at h
    exact h
  have hm (x) : b (mate d x) = b x := by
    unfold b
    rw [← mate_shift, hd, hj]
  have hc (y : Fin 64) : c y = b 63 := by
    rw [← (shift_inverse i y).2]
    apply color_walk starter (mate d) b hs hm 32 63 (shift (-i) y)
    rw [visits_all d hd0, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact Fin.isLt _
  exact (hc u).trans (hc v).symm

end Cyclic64

theorem Conjectures.PerfectFactorsSixtyFour.PerfectOneFactorization : (by
    classical
    exact ∃ m : Fin 63 → Fin 64 → Fin 64,
      (∀ i, Function.Involutive (m i) ∧ ∀ v, m i v ≠ v) ∧
      (∀ u v : Fin 64, u ≠ v → ∃! i, m i u = v) ∧
      (∀ i j : Fin 63, i ≠ j →
        ∀ c : Fin 64 → Bool,
          (∀ v, c (m i v) = c v) →
          (∀ v, c (m j v) = c v) →
          ∀ u v, c u = c v)) := by
  exact ⟨Cyclic64.mate, Cyclic64.factors, Cyclic64.coverage, Cyclic64.color_constant⟩
