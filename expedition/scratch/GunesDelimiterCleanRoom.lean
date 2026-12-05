/-!
Clean-Room Pure-Init Lean 4.36.0 Verification:
1. Unique-Seam Self-Synchronizing Delimiter Grammar (CC-Seam Code)
2. Exact Integer 53-TET Mercator/Holderian vs. 12-TET Pythagorean Comma Bounds

Zero external packages (pure Init), zero sorry, zero Classical.choice,
zero Quot.sound, zero native_decide / bv_decide (4/8 literally [] axioms,
4/8 [propext] only). Independently authored clean-room proof (zero upstream BSL-1.1 code copied).
-/

namespace CleanRoomDelimiter

inductive Sym where
  | V : Sym
  | C : Sym
  deriving DecidableEq, Repr

def isSeam : Sym → Sym → Nat
  | Sym.C, Sym.C => 1
  | _, _ => 0

def lastSym : List Sym → Option Sym
  | [] => none
  | [a] => some a
  | _ :: b :: rest => lastSym (b :: rest)

def countSeams : List Sym → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => isSeam a b + countSeams (b :: rest)

def cvChain : Nat → List Sym
  | 0 => []
  | n + 1 => Sym.C :: Sym.V :: cvChain n

def firstSeamIdxAux (idx : Nat) : List Sym → Option Nat
  | [] => none
  | [_] => none
  | a :: b :: rest =>
      match a, b with
      | Sym.C, Sym.C => some idx
      | _, _ => firstSeamIdxAux (idx + 1) (b :: rest)

def firstSeamIdx (w : List Sym) : Option Nat :=
  firstSeamIdxAux 0 w

theorem countSeams_append_C (xs : List Sym) (ys : List Sym)
    (hend : lastSym xs = some Sym.C) :
    countSeams (xs ++ Sym.C :: ys) = countSeams xs + 1 + countSeams (Sym.C :: ys) := by
  induction xs with
  | nil => cases hend
  | cons a rest ih =>
      cases rest with
      | nil =>
          injection hend with ha
          subst ha
          change 1 + countSeams (Sym.C :: ys) = 0 + 1 + countSeams (Sym.C :: ys)
          rw [Nat.zero_add]
      | cons b tail =>
          have ih' := ih hend
          change isSeam a b + countSeams (b :: tail ++ Sym.C :: ys) =
            isSeam a b + countSeams (b :: tail) + 1 + countSeams (Sym.C :: ys)
          rw [ih', Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem cvChain_zero_seams (n : Nat) : countSeams (cvChain n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ m =>
          have hstep : countSeams (cvChain (m + 2)) =
              0 + (0 + countSeams (cvChain (m + 1))) := rfl
          rw [hstep, Nat.zero_add, Nat.zero_add]
          exact ih

structure CleanStem where
  syms : List Sym
  ends_C : lastSym syms = some Sym.C
  seam_free : countSeams syms = 0

theorem bare_stem_zero_seams (s : CleanStem) :
    countSeams (s.syms ++ cvChain 0) = 0 := by
  rw [cvChain, List.append_nil]
  exact s.seam_free

theorem suffixed_word_unique_seam (s : CleanStem) (n : Nat) :
    countSeams (s.syms ++ cvChain (n + 1)) = 1 := by
  rw [cvChain, countSeams_append_C s.syms (Sym.V :: cvChain n) s.ends_C]
  rw [s.seam_free, Nat.zero_add]
  have hc : countSeams (Sym.C :: Sym.V :: cvChain n) = 0 := cvChain_zero_seams (n + 1)
  rw [hc, Nat.add_zero]

theorem firstSeamIdxAux_append_C (xs : List Sym) (ys : List Sym) (idx : Nat)
    (hend : lastSym xs = some Sym.C)
    (hfree : countSeams xs = 0) :
    firstSeamIdxAux idx (xs ++ Sym.C :: ys) = some (idx + (xs.length - 1)) := by
  induction xs generalizing idx with
  | nil => cases hend
  | cons a rest ih =>
      cases rest with
      | nil =>
          injection hend with ha
          subst ha
          change some idx = some (idx + 0)
          rw [Nat.add_zero]
      | cons b tail =>
          have hpair : isSeam a b = 0 := Nat.eq_zero_of_add_eq_zero_right hfree
          have hrest : countSeams (b :: tail) = 0 := Nat.eq_zero_of_add_eq_zero_left hfree
          have hih := ih (idx + 1) hend hrest
          have hstep : firstSeamIdxAux idx ((a :: b :: tail) ++ Sym.C :: ys) =
              firstSeamIdxAux (idx + 1) ((b :: tail) ++ Sym.C :: ys) := by
            cases a <;> cases b
            · rfl
            · rfl
            · rfl
            · cases hpair
          rw [hstep, hih]
          have hlen : idx + 1 + ((b :: tail).length - 1) = idx + ((a :: b :: tail).length - 1) := by
            change idx + 1 + tail.length = idx + (tail.length + 1)
            rw [Nat.add_assoc, Nat.add_comm 1 tail.length]
          rw [hlen]

theorem unique_seam_recovers_stem_boundary (s : CleanStem) (n : Nat) :
    firstSeamIdx (s.syms ++ cvChain (n + 1)) = some (s.syms.length - 1) := by
  unfold firstSeamIdx
  rw [cvChain, firstSeamIdxAux_append_C s.syms (Sym.V :: cvChain n) 0 s.ends_C s.seam_free, Nat.zero_add]

-- Exact integer bounds for 53-TET Mercator/Holderian comma vs 12-TET Pythagorean comma
theorem mercator_53tet_upper_bound : 2 ^ 84 < 3 ^ 53 := by decide

theorem mercator_53tet_tight_comma : 1000 * (3 ^ 53) < 1003 * (2 ^ 84) := by decide

theorem pythagorean_12tet_comma_exceeds_13permille : 1013 * (2 ^ 19) < 1000 * (3 ^ 12) := by decide

theorem comma_53_beats_12_by_over_6x : (3 ^ 53) ^ 6 * (2 ^ 19) < (2 ^ 84) ^ 6 * (3 ^ 12) := by decide

end CleanRoomDelimiter

#print axioms CleanRoomDelimiter.cvChain_zero_seams
#print axioms CleanRoomDelimiter.bare_stem_zero_seams
#print axioms CleanRoomDelimiter.suffixed_word_unique_seam
#print axioms CleanRoomDelimiter.unique_seam_recovers_stem_boundary
#print axioms CleanRoomDelimiter.mercator_53tet_upper_bound
#print axioms CleanRoomDelimiter.mercator_53tet_tight_comma
#print axioms CleanRoomDelimiter.pythagorean_12tet_comma_exceeds_13permille
#print axioms CleanRoomDelimiter.comma_53_beats_12_by_over_6x
