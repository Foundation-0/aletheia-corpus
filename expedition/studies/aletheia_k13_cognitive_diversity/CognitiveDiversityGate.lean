/-
Aletheia SOP-26 / K-13 Formal Verification (`LPI-55`):
Global Cognitive & Geographic Multi-Lineage Diversity (`Anti-Echo-Chamber`)
and Tiered `gpt-6.3-astra` Effort Calibration (`medium < high < xhigh < ultra`).

Pure-`Init` Lean `4.36.0` formalization with:
  - Zero external packages / zero Mathlib
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `grind`, `simp`, `dsimp`, `omega`
  - Literal `[]` axioms across EVERY public theorem (zero `Classical.choice`,
    zero `propext`, zero `Quot.sound`)

Verified invariants:
  1. Single-Lineage Monoculture Violation (`K-13`): Any single-lineage monoculture
     with `n >= 1` runs has exact Herfindahl `H_lin = 1 > 1/2` (`2 * sumSq > T^2`),
     single-lineage share `> 1/2`, and deterministically triggers `k13Violation = true`.
  2. Balanced Multi-Region Triangulation (`>= 3` Lineages in `[1/6, 1/2]`): Whenever
     every lineage share is `<= 1/2` (`2 * c <= T`), exact Herfindahl satisfies
     `H_lin <= 1/2` (`2 * sumSq <= T^2`). Moreover, whenever `T >= 1` and `>= 3`
     lineages lie in `[1/6, 1/2]` (`T <= 6 * c` and `2 * c <= T`), anti-monoculture
     (`activeLineages >= 3`), strict `H_lin < 1/2` (`2 * sumSq + 1 <= T^2`), and
     `k13Violation = false` hold provably.
  3. Cross-Lineage Independent Review Soundness: Independent verification requires
     `>= 2` distinct geographic/cognitive lineages (`authorLineage` + reviewers);
     empty reviews and homogeneous same-lineage self-reviews are deterministically
     rejected, and any 3-region (`North America`, `Europe`, `East Asia`) panel is
     sound for every author lineage.
  4. 4-Tier Effort Strict Ordering & `ultra` Budget Cap: Proves strict chain
     `medium < high < xhigh < ultra`, transitivity/irreflexivity, `ultra` is NEVER
     default-eligible (`isDefaultAllowed ultra = false`), and exact rational budget
     cap `3 * ultraRuns <= astraRuns` unless explicitly frontier-flagged.
-/

prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic
import Init.NotationExtra

namespace CognitiveDiversityGate

/-! ## Part 1: Constructive `Nat` & `Bool` Arithmetic Helpers (Literal `[]` Axioms) -/

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private def natLtBool (a b : Nat) : Bool :=
  natLeBool (a + 1) b

private theorem nat_le_trans_pure {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_zero_le_pure : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le_pure n)

private theorem nat_succ_le_succ_pure {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ_aux {x y : Nat} (h : x ≤ y) :
    ∀ a b : Nat, x = a + 1 → y = b + 1 → a ≤ b := by
  induction h with
  | refl =>
      intro a b hx hy
      have hab : a = b := congrArg Nat.pred (Eq.trans hx.symm hy)
      rw [hab]
      exact Nat.le.refl
  | @step m h' _ =>
      intro a b hx hy
      have hmb : m = b := congrArg Nat.pred hy
      rw [hx, hmb] at h'
      exact nat_le_trans_pure (Nat.le.step Nat.le.refl) h'

private theorem nat_le_of_succ_le_succ_pure {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  nat_le_of_succ_le_succ_aux h a b rfl rfl

private theorem nat_not_succ_le_zero_aux {x y : Nat} (h : x ≤ y) :
    ∀ a : Nat, x = a + 1 → y = 0 → False := by
  induction h with
  | refl =>
      intro a hx hy
      rw [hx] at hy
      cases hy
  | step _ _ =>
      intro _ _ hy
      cases hy

private theorem nat_not_succ_le_zero_pure {a : Nat} (h : a + 1 ≤ 0) : False :=
  nat_not_succ_le_zero_aux h a rfl rfl

private theorem nat_not_succ_le_self_pure : ∀ n : Nat, ¬ (n + 1 ≤ n)
  | 0, h => nat_not_succ_le_zero_pure h
  | n + 1, h => nat_not_succ_le_self_pure n (nat_le_of_succ_le_succ_pure h)

private theorem nat_zero_add_pure : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add_pure a)

private theorem nat_succ_add_pure (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_succ_add_pure a b)

private theorem nat_add_assoc_pure (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc_pure a b c)

private theorem nat_add_comm_pure (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add_pure a).symm
  | b + 1 =>
      Eq.trans (congrArg Nat.succ (nat_add_comm_pure a b)) (nat_succ_add_pure b a).symm

private theorem nat_add_le_add_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_right_pure {a b : Nat} (h : a ≤ b) (k : Nat) : a + k ≤ b + k := by
  rw [nat_add_comm_pure a k, nat_add_comm_pure b k]
  exact nat_add_le_add_left_pure k h

private theorem nat_add_le_add_pure {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  nat_le_trans_pure (nat_add_le_add_right_pure h1 c) (nat_add_le_add_left_pure b h2)

private theorem nat_le_add_right_pure (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (nat_le_add_right_pure a b)

private theorem nat_le_add_left_pure (a b : Nat) : b ≤ a + b := by
  rw [nat_add_comm_pure a b]
  exact nat_le_add_right_pure b a

private theorem nat_zero_mul_pure : ∀ b : Nat, 0 * b = 0
  | 0 => rfl
  | b + 1 => nat_zero_mul_pure b

private theorem nat_succ_mul_pure (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
      have ih := nat_succ_mul_pure a b
      change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
      rw [ih]
      change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
      rw [nat_add_assoc_pure (a * b) b a, nat_add_comm_pure b a, ← nat_add_assoc_pure (a * b) a b]

private theorem nat_one_mul_pure : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul_pure a)

private theorem nat_mul_comm_pure (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul_pure a).symm
  | b + 1 => by
      change a * b + a = (b + 1) * a
      rw [nat_mul_comm_pure a b, nat_succ_mul_pure b a]

private theorem nat_left_distrib_pure (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
      change a * (b + c) + a = a * b + (a * c + a)
      rw [nat_left_distrib_pure a b c, nat_add_assoc_pure]

private theorem nat_right_distrib_pure (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm_pure (a + b) c, nat_left_distrib_pure c a b,
      nat_mul_comm_pure c a, nat_mul_comm_pure c b]

private theorem nat_mul_assoc_pure (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nat_mul_assoc_pure a b c, nat_left_distrib_pure a (b * c) b]

private theorem nat_mul_le_mul_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact nat_le_trans_pure ih (nat_le_add_right_pure _ k)

private theorem nat_mul_le_mul_right_pure {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [nat_mul_comm_pure a k, nat_mul_comm_pure b k]
  exact nat_mul_le_mul_left_pure k h

private theorem nat_mul_pos_pure {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h1 : 1 * b ≤ a * b := nat_mul_le_mul_right_pure ha b
  rw [nat_one_mul_pure] at h1
  exact nat_le_trans_pure hb h1

private theorem nat_two_mul_pure (x : Nat) : 2 * x = x + x := by
  rw [nat_succ_mul_pure 1 x, nat_one_mul_pure]

private theorem natLeBool_true_iff : ∀ a b : Nat, natLeBool a b = true ↔ a ≤ b
  | 0, b => ⟨fun _ => nat_zero_le_pure b, fun _ => rfl⟩
  | a + 1, 0 => ⟨(fun h => by cases h), fun h => False.elim (nat_not_succ_le_zero_pure h)⟩
  | a + 1, b + 1 => by
      constructor
      · intro h
        exact nat_succ_le_succ_pure ((natLeBool_true_iff a b).mp h)
      · intro h
        exact (natLeBool_true_iff a b).mpr (nat_le_of_succ_le_succ_pure h)

private theorem natLeBool_false_iff : ∀ a b : Nat, natLeBool a b = false ↔ b + 1 ≤ a
  | 0, _ => ⟨(fun h => by cases h), fun h => False.elim (nat_not_succ_le_zero_pure h)⟩
  | a + 1, 0 => ⟨fun _ => nat_succ_le_succ_pure (nat_zero_le_pure a), fun _ => rfl⟩
  | a + 1, b + 1 => by
      constructor
      · intro h
        exact nat_succ_le_succ_pure ((natLeBool_false_iff a b).mp h)
      · intro h
        exact (natLeBool_false_iff a b).mpr (nat_le_of_succ_le_succ_pure h)

private theorem natLtBool_true_iff (a b : Nat) : natLtBool a b = true ↔ a + 1 ≤ b :=
  natLeBool_true_iff (a + 1) b

private theorem natLtBool_false_iff (a b : Nat) : natLtBool a b = false ↔ b ≤ a := by
  constructor
  · intro h
    exact nat_le_of_succ_le_succ_pure ((natLeBool_false_iff (a + 1) b).mp h)
  · intro h
    exact (natLeBool_false_iff (a + 1) b).mpr (nat_succ_le_succ_pure h)

private theorem bool_or_true_iff (x y : Bool) : (x || y) = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> constructor <;> intro h
  · cases h
  · cases h with | inl h1 => cases h1 | inr h2 => cases h2
  · exact Or.inr rfl
  · rfl
  · exact Or.inl rfl
  · rfl
  · exact Or.inl rfl
  · rfl

private theorem bool_or_false_iff (x y : Bool) : (x || y) = false ↔ x = false ∧ y = false := by
  cases x <;> cases y <;> constructor <;> intro h
  · exact ⟨rfl, rfl⟩
  · rfl
  · cases h
  · cases h.2
  · cases h
  · cases h.1
  · cases h
  · cases h.1

private theorem nat_le_antisymm_pure : ∀ a b : Nat, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hba => False.elim (nat_not_succ_le_zero_pure hba)
  | _ + 1, 0, hab, _ => False.elim (nat_not_succ_le_zero_pure hab)
  | a + 1, b + 1, hab, hba =>
      congrArg Nat.succ (nat_le_antisymm_pure a b (nat_le_of_succ_le_succ_pure hab) (nat_le_of_succ_le_succ_pure hba))

private theorem nat_eq_or_lt_of_le_pure {a b : Nat} (h : a ≤ b) : a = b ∨ a + 1 ≤ b := by
  cases hcmp : natLtBool a b with
  | true => exact Or.inr ((natLtBool_true_iff a b).mp hcmp)
  | false => exact Or.inl (nat_le_antisymm_pure a b h ((natLtBool_false_iff a b).mp hcmp))

private theorem nat_pos_of_six_mul_ge_pos {T c : Nat} (hT : 1 ≤ T) (h6 : T ≤ 6 * c) : 1 ≤ c := by
  cases c with
  | zero =>
      have h0 : T ≤ 0 := h6
      exact False.elim (nat_not_succ_le_zero_pure (nat_le_trans_pure hT h0))
  | succ k =>
      exact nat_succ_le_succ_pure (nat_zero_le_pure k)

/-! ## Part 2: Global Cognitive/Geographic Lineages & `K-13` Anti-Echo-Chamber Gate -/

/-- Four canonical cognitive/geographic peer lineages in Aletheia's global bench. -/
inductive Lineage where
  | northAmerica
  | europe
  | eastAsia
  | longContext4M

/-- Constructive decidable equality on `Lineage` (explicit 4x4 match, literal `[]` axioms). -/
def lineageEq : Lineage → Lineage → Bool
  | .northAmerica, .northAmerica => true
  | .northAmerica, .europe => false
  | .northAmerica, .eastAsia => false
  | .northAmerica, .longContext4M => false
  | .europe, .northAmerica => false
  | .europe, .europe => true
  | .europe, .eastAsia => false
  | .europe, .longContext4M => false
  | .eastAsia, .northAmerica => false
  | .eastAsia, .europe => false
  | .eastAsia, .eastAsia => true
  | .eastAsia, .longContext4M => false
  | .longContext4M, .northAmerica => false
  | .longContext4M, .europe => false
  | .longContext4M, .eastAsia => false
  | .longContext4M, .longContext4M => true

theorem lineageEq_true_iff (a b : Lineage) : lineageEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

theorem lineageEq_false_iff (a b : Lineage) : lineageEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> constructor <;> intro h
  · cases h
  · exact False.elim (h rfl)
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · cases h
  · exact False.elim (h rfl)
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · cases h
  · exact False.elim (h rfl)
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · intro heq; cases heq
  · rfl
  · cases h
  · exact False.elim (h rfl)

/-- Structured run counts across the 4 global cognitive/geographic lineages. -/
structure LineageCounts where
  na : Nat
  eu : Nat
  ea : Nat
  lc : Nat

/-- Canonical 4-element count list `[na, eu, ea, lc]`. -/
def LineageCounts.toList (p : LineageCounts) : List Nat :=
  [p.na, p.eu, p.ea, p.lc]

/-- Single-lineage monoculture across the 4 canonical geographic lineages. -/
def singleLineageCounts (lin : Lineage) (n : Nat) : LineageCounts :=
  match lin with
  | .northAmerica => ⟨n, 0, 0, 0⟩
  | .europe => ⟨0, n, 0, 0⟩
  | .eastAsia => ⟨0, 0, n, 0⟩
  | .longContext4M => ⟨0, 0, 0, n⟩

/-- Total peer runs across all tracked lineages. -/
def totalRuns : List Nat → Nat
  | [] => 0
  | c :: cs => c + totalRuns cs

/-- Exact numerator `∑ c_i^2` of the lineage Herfindahl index `H_lin = sumSq / T^2`. -/
def sumSq : List Nat → Nat
  | [] => 0
  | c :: cs => c * c + sumSq cs

/-- Count of lineages with at least `1` active run (`c_i >= 1`). -/
def activeLineages : List Nat → Nat
  | [] => 0
  | 0 :: cs => activeLineages cs
  | (_ + 1) :: cs => activeLineages cs + 1

/-- Exact rational Herfindahl concentration check `H_lin > 1/2` (`2 * sumSq > T^2`). -/
def herfindahlExceedsHalf (cs : List Nat) : Bool :=
  natLtBool (totalRuns cs * totalRuns cs) (2 * sumSq cs)

/-- Exact rational single-lineage dominance check `∃ c ∈ cs, c / T > 1/2` (`2 * c > T`). -/
def singleLineageExceedsHalf (T : Nat) : List Nat → Bool
  | [] => false
  | c :: cs => natLtBool T (2 * c) || singleLineageExceedsHalf T cs

/-- Canonical `K-13` cognitive-diversity violation detector: fires whenever
    `H_lin > 1/2` or any single lineage exceeds `1/2` of total runs. -/
def k13Violation (cs : List Nat) : Bool :=
  herfindahlExceedsHalf cs || singleLineageExceedsHalf (totalRuns cs) cs

/-- Every lineage has share `<= 1/2` (`2 * c <= T`). -/
def allAtMostHalf (T : Nat) : List Nat → Prop
  | [] => True
  | c :: cs => 2 * c ≤ T ∧ allAtMostHalf T cs

/-- Count of lineages whose exact rational share lies in `[1/6, 1/2]`
    (`T <= 6 * c` and `2 * c <= T`). -/
def countInBalancedBand (T : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs =>
      match natLeBool T (6 * c) && natLeBool (2 * c) T with
      | true => countInBalancedBand T cs + 1
      | false => countInBalancedBand T cs

/-- Auxiliary zero-padded list of length `z`. -/
def uniformZeros : Nat → List Nat
  | 0 => []
  | z + 1 => 0 :: uniformZeros z

/-- General `(z + 1)`-lineage monoculture `[n, 0, ..., 0]`. -/
def monoculturePortfolio (zeros n : Nat) : List Nat :=
  n :: uniformZeros zeros

private theorem uniformZeros_total : ∀ z : Nat, totalRuns (uniformZeros z) = 0
  | 0 => rfl
  | z + 1 => by
      change 0 + totalRuns (uniformZeros z) = 0
      rw [nat_zero_add_pure, uniformZeros_total z]

private theorem uniformZeros_sumSq : ∀ z : Nat, sumSq (uniformZeros z) = 0
  | 0 => rfl
  | z + 1 => by
      change 0 * 0 + sumSq (uniformZeros z) = 0
      rw [nat_zero_add_pure, uniformZeros_sumSq z]

private theorem uniformZeros_active : ∀ z : Nat, activeLineages (uniformZeros z) = 0
  | 0 => rfl
  | z + 1 => uniformZeros_active z

/-! ### Theorem Group (a): Single-Lineage Monoculture Guarantees `H_lin = 1 > 1/2` & `K-13` Violation -/

/-- Exact Herfindahl identity for monoculture: `sumSq = T^2` (`H_lin = 1`). -/
theorem k13_monoculture_herfindahl_eq_one (zeros n : Nat) :
    sumSq (monoculturePortfolio zeros n) =
      totalRuns (monoculturePortfolio zeros n) * totalRuns (monoculturePortfolio zeros n) := by
  change n * n + sumSq (uniformZeros zeros) =
    (n + totalRuns (uniformZeros zeros)) * (n + totalRuns (uniformZeros zeros))
  rw [uniformZeros_sumSq zeros, uniformZeros_total zeros]
  rfl

/-- Any non-empty single-lineage monoculture (`n >= 1`) satisfies `2 * sumSq > T^2` (`H_lin = 1 > 1/2`). -/
theorem k13_monoculture_herfindahl_exceeds_half (zeros n : Nat) (hn : 1 ≤ n) :
    herfindahlExceedsHalf (monoculturePortfolio zeros n) = true := by
  unfold herfindahlExceedsHalf
  apply (natLtBool_true_iff _ _).mpr
  rw [k13_monoculture_herfindahl_eq_one zeros n]
  have hT_eq : totalRuns (monoculturePortfolio zeros n) = n := by
    change n + totalRuns (uniformZeros zeros) = n
    rw [uniformZeros_total zeros]
    rfl
  rw [hT_eq]
  have hnn : 1 ≤ n * n := nat_mul_pos_pure hn hn
  rw [nat_two_mul_pure (n * n)]
  exact nat_add_le_add_left_pure (n * n) hnn

/-- Any non-empty single-lineage monoculture deterministically violates `K-13`. -/
theorem k13_monoculture_violates_gate (zeros n : Nat) (hn : 1 ≤ n) :
    k13Violation (monoculturePortfolio zeros n) = true := by
  unfold k13Violation
  rw [k13_monoculture_herfindahl_exceeds_half zeros n hn]
  rfl

/-- Across ALL 4 canonical geographic lineages (`North America`, `Europe`, `East Asia`, `4M`),
    monoculture (`n >= 1`) guarantees `H_lin = 1 > 1/2`, `k13Violation = true`, and `activeLineages = 1`. -/
theorem k13_any_geographic_monoculture_violates_gate (lin : Lineage) (n : Nat) (hn : 1 ≤ n) :
    herfindahlExceedsHalf (singleLineageCounts lin n).toList = true ∧
    k13Violation (singleLineageCounts lin n).toList = true ∧
    activeLineages (singleLineageCounts lin n).toList = 1 := by
  cases n with
  | zero => exact False.elim (nat_not_succ_le_zero_pure hn)
  | succ k =>
      have hpos : 1 ≤ (k + 1) * (k + 1) := nat_mul_pos_pure hn hn
      have hgt : (k + 1) * (k + 1) + 1 ≤ 2 * ((k + 1) * (k + 1)) := by
        rw [nat_two_mul_pure]
        exact nat_add_le_add_left_pure ((k + 1) * (k + 1)) hpos
      cases lin with
      | northAmerica =>
          have h1 : herfindahlExceedsHalf (singleLineageCounts .northAmerica (k + 1)).toList = true := by
            unfold herfindahlExceedsHalf singleLineageCounts LineageCounts.toList totalRuns sumSq
            exact (natLtBool_true_iff _ _).mpr hgt
          refine ⟨h1, ?_, rfl⟩
          unfold k13Violation
          rw [h1]
          rfl
      | europe =>
          have hT : totalRuns (singleLineageCounts .europe (k + 1)).toList = k + 1 := by
            change 0 + ((k + 1) + (0 + (0 + 0))) = k + 1
            rw [nat_zero_add_pure]
          have hS : sumSq (singleLineageCounts .europe (k + 1)).toList = (k + 1) * (k + 1) := by
            change 0 * 0 + ((k + 1) * (k + 1) + (0 * 0 + (0 * 0 + 0))) = (k + 1) * (k + 1)
            rw [nat_zero_add_pure]
            rfl
          have h1 : herfindahlExceedsHalf (singleLineageCounts .europe (k + 1)).toList = true := by
            unfold herfindahlExceedsHalf
            rw [hT, hS]
            exact (natLtBool_true_iff _ _).mpr hgt
          refine ⟨h1, ?_, rfl⟩
          unfold k13Violation
          rw [h1]
          rfl
      | eastAsia =>
          have hT : totalRuns (singleLineageCounts .eastAsia (k + 1)).toList = k + 1 := by
            change 0 + (0 + ((k + 1) + (0 + 0))) = k + 1
            rw [nat_zero_add_pure, nat_zero_add_pure]
          have hS : sumSq (singleLineageCounts .eastAsia (k + 1)).toList = (k + 1) * (k + 1) := by
            change 0 * 0 + (0 * 0 + ((k + 1) * (k + 1) + (0 * 0 + 0))) = (k + 1) * (k + 1)
            rw [nat_zero_add_pure, nat_zero_add_pure]
            rfl
          have h1 : herfindahlExceedsHalf (singleLineageCounts .eastAsia (k + 1)).toList = true := by
            unfold herfindahlExceedsHalf
            rw [hT, hS]
            exact (natLtBool_true_iff _ _).mpr hgt
          refine ⟨h1, ?_, rfl⟩
          unfold k13Violation
          rw [h1]
          rfl
      | longContext4M =>
          have hT : totalRuns (singleLineageCounts .longContext4M (k + 1)).toList = k + 1 := by
            change 0 + (0 + (0 + ((k + 1) + 0))) = k + 1
            rw [nat_zero_add_pure, nat_zero_add_pure, nat_zero_add_pure]
          have hS : sumSq (singleLineageCounts .longContext4M (k + 1)).toList = (k + 1) * (k + 1) := by
            change 0 * 0 + (0 * 0 + (0 * 0 + ((k + 1) * (k + 1) + 0))) = (k + 1) * (k + 1)
            rw [nat_zero_add_pure, nat_zero_add_pure, nat_zero_add_pure]
            rfl
          have h1 : herfindahlExceedsHalf (singleLineageCounts .longContext4M (k + 1)).toList = true := by
            unfold herfindahlExceedsHalf
            rw [hT, hS]
            exact (natLtBool_true_iff _ _).mpr hgt
          refine ⟨h1, ?_, rfl⟩
          unfold k13Violation
          rw [h1]
          rfl

/-- Exact `↔` characterization of the `K-13` violation gate. -/
theorem k13_violation_exact_iff (cs : List Nat) :
    k13Violation cs = true ↔
      totalRuns cs * totalRuns cs + 1 ≤ 2 * sumSq cs ∨
      singleLineageExceedsHalf (totalRuns cs) cs = true := by
  unfold k13Violation herfindahlExceedsHalf
  constructor
  · intro h
    cases (bool_or_true_iff _ _).mp h with
    | inl h1 => exact Or.inl ((natLtBool_true_iff _ _).mp h1)
    | inr h2 => exact Or.inr h2
  · intro h
    apply (bool_or_true_iff _ _).mpr
    cases h with
    | inl h1 => exact Or.inl ((natLtBool_true_iff _ _).mpr h1)
    | inr h2 => exact Or.inr h2

/-! ### Theorem Group (b): Balanced Multi-Region Triangulation (`>= 3` Lineages in `[1/6, 1/2]`) -/

private theorem two_mul_sumSq_le_bound (T : Nat) :
    ∀ cs : List Nat, allAtMostHalf T cs → 2 * sumSq cs ≤ T * totalRuns cs
  | [], _ => Nat.le.refl
  | c :: cs, ⟨hc, hrest⟩ => by
      change 2 * (c * c + sumSq cs) ≤ T * (c + totalRuns cs)
      rw [nat_left_distrib_pure 2 (c * c) (sumSq cs), nat_left_distrib_pure T c (totalRuns cs)]
      have hhead : 2 * (c * c) ≤ T * c := by
        rw [← nat_mul_assoc_pure 2 c c]
        exact nat_mul_le_mul_right_pure hc c
      have htail : 2 * sumSq cs ≤ T * totalRuns cs := two_mul_sumSq_le_bound T cs hrest
      exact nat_add_le_add_pure hhead htail

private theorem singleLineageExceedsHalf_false_of_allAtMostHalf (T : Nat) :
    ∀ cs : List Nat, allAtMostHalf T cs → singleLineageExceedsHalf T cs = false
  | [], _ => rfl
  | c :: cs, ⟨hc, hrest⟩ => by
      unfold singleLineageExceedsHalf
      exact (bool_or_false_iff _ _).mpr
        ⟨(natLtBool_false_iff T (2 * c)).mpr hc, singleLineageExceedsHalf_false_of_allAtMostHalf T cs hrest⟩

private theorem countInBalancedBand_le_activeLineages (T : Nat) (hT : 1 ≤ T) :
    ∀ cs : List Nat, countInBalancedBand T cs ≤ activeLineages cs
  | [] => Nat.le.refl
  | c :: cs => by
      unfold countInBalancedBand
      cases h1 : natLeBool T (6 * c) with
      | false =>
          have ih := countInBalancedBand_le_activeLineages T hT cs
          cases c with
          | zero => exact ih
          | succ _ => exact Nat.le.step ih
      | true =>
          cases h2 : natLeBool (2 * c) T with
          | false =>
              have ih := countInBalancedBand_le_activeLineages T hT cs
              cases c with
              | zero => exact ih
              | succ _ => exact Nat.le.step ih
          | true =>
              have h6 : T ≤ 6 * c := (natLeBool_true_iff T (6 * c)).mp h1
              have hcpos : 1 ≤ c := nat_pos_of_six_mul_ge_pos hT h6
              cases c with
              | zero => exact False.elim (nat_not_succ_le_zero_pure hcpos)
              | succ _ =>
                  exact nat_succ_le_succ_pure (countInBalancedBand_le_activeLineages T hT cs)

private theorem two_mul_sumSq_strict_if_strict_member (T : Nat) :
    ∀ cs : List Nat,
      allAtMostHalf T cs →
      (∃ c : Nat, c ∈ cs ∧ 1 ≤ c ∧ 2 * c + 1 ≤ T) →
      2 * sumSq cs + 1 ≤ T * totalRuns cs
  | [], _, ⟨_, hmem, _, _⟩ => by cases hmem
  | c :: cs, ⟨hc, hrest⟩, ⟨x, hmem, hxpos, hxlt⟩ => by
      change 2 * (c * c + sumSq cs) + 1 ≤ T * (c + totalRuns cs)
      rw [nat_left_distrib_pure 2 (c * c) (sumSq cs), nat_left_distrib_pure T c (totalRuns cs)]
      cases hmem with
      | head =>
          have h1 : (2 * c + 1) * c ≤ T * c := nat_mul_le_mul_right_pure hxlt c
          rw [nat_right_distrib_pure (2 * c) 1 c, nat_one_mul_pure, nat_mul_assoc_pure 2 c c] at h1
          have hhead : 2 * (c * c) + 1 ≤ T * c :=
            nat_le_trans_pure (nat_add_le_add_left_pure (2 * (c * c)) hxpos) h1
          have htail : 2 * sumSq cs ≤ T * totalRuns cs := two_mul_sumSq_le_bound T cs hrest
          have hsum := nat_add_le_add_pure hhead htail
          rw [nat_add_assoc_pure (2 * (c * c)) 1 (2 * sumSq cs),
              nat_add_comm_pure 1 (2 * sumSq cs),
              ← nat_add_assoc_pure (2 * (c * c)) (2 * sumSq cs) 1] at hsum
          exact hsum
      | tail _ hmem' =>
          have hhead : 2 * (c * c) ≤ T * c := by
            rw [← nat_mul_assoc_pure 2 c c]
            exact nat_mul_le_mul_right_pure hc c
          have htail : 2 * sumSq cs + 1 ≤ T * totalRuns cs :=
            two_mul_sumSq_strict_if_strict_member T cs hrest ⟨x, hmem', hxpos, hxlt⟩
          have hsum := nat_add_le_add_pure hhead htail
          rw [← nat_add_assoc_pure (2 * (c * c)) (2 * sumSq cs) 1] at hsum
          exact hsum

private theorem band_sum_lower_if_no_strict (T : Nat) (hT : 1 ≤ T) :
    ∀ cs : List Nat,
      allAtMostHalf T cs →
      (∀ c : Nat, c ∈ cs → 1 ≤ c → 2 * c = T) →
      countInBalancedBand T cs * T ≤ 2 * totalRuns cs
  | [], _, _ => by
      change 0 * T ≤ 2 * 0
      rw [nat_zero_mul_pure]
      exact Nat.le.refl
  | c :: cs, ⟨hc, hrest⟩, hall => by
      have hall_tail : ∀ x : Nat, x ∈ cs → 1 ≤ x → 2 * x = T :=
        fun x hx hxp => hall x (List.Mem.tail c hx) hxp
      have ih := band_sum_lower_if_no_strict T hT cs hrest hall_tail
      unfold countInBalancedBand
      cases h1 : natLeBool T (6 * c) with
      | false =>
          change countInBalancedBand T cs * T ≤ 2 * (c + totalRuns cs)
          rw [nat_left_distrib_pure 2 c (totalRuns cs)]
          exact nat_le_trans_pure ih (nat_le_add_left_pure (2 * c) (2 * totalRuns cs))
      | true =>
          cases h2 : natLeBool (2 * c) T with
          | false =>
              change countInBalancedBand T cs * T ≤ 2 * (c + totalRuns cs)
              rw [nat_left_distrib_pure 2 c (totalRuns cs)]
              exact nat_le_trans_pure ih (nat_le_add_left_pure (2 * c) (2 * totalRuns cs))
          | true =>
              have h6 : T ≤ 6 * c := (natLeBool_true_iff T (6 * c)).mp h1
              have hcpos : 1 ≤ c := nat_pos_of_six_mul_ge_pos hT h6
              have h2c : 2 * c = T := hall c (List.Mem.head cs) hcpos
              change (countInBalancedBand T cs + 1) * T ≤ 2 * (c + totalRuns cs)
              rw [nat_succ_mul_pure, nat_left_distrib_pure 2 c (totalRuns cs), h2c,
                  nat_add_comm_pure (countInBalancedBand T cs * T) T]
              exact nat_add_le_add_left_pure T ih

private theorem exists_strict_or_all_half (T : Nat) :
    ∀ cs : List Nat,
      allAtMostHalf T cs →
      (∃ c : Nat, c ∈ cs ∧ 1 ≤ c ∧ 2 * c + 1 ≤ T) ∨ (∀ c : Nat, c ∈ cs → 1 ≤ c → 2 * c = T)
  | [], _ => Or.inr (fun _ hmem _ => by cases hmem)
  | c :: cs, ⟨hc, hrest⟩ => by
      cases c with
      | zero =>
          cases exists_strict_or_all_half T cs hrest with
          | inl hex =>
              cases hex with
              | intro x hx =>
                  cases hx with
                  | intro hmem hx2 =>
                      cases hx2 with
                      | intro hxp hxlt =>
                          exact Or.inl ⟨x, List.Mem.tail 0 hmem, hxp, hxlt⟩
          | inr hall =>
              refine Or.inr (fun x hmem hxp => ?_)
              cases hmem with
              | head => exact False.elim (nat_not_succ_le_zero_pure hxp)
              | tail _ hmem' => exact hall x hmem' hxp
      | succ k =>
          have hpos : 1 ≤ k + 1 := nat_succ_le_succ_pure (nat_zero_le_pure k)
          cases nat_eq_or_lt_of_le_pure hc with
          | inr hlt => exact Or.inl ⟨k + 1, List.Mem.head cs, hpos, hlt⟩
          | inl heq =>
              cases exists_strict_or_all_half T cs hrest with
              | inl hex =>
                  cases hex with
                  | intro x hx =>
                      cases hx with
                      | intro hmem hx2 =>
                          cases hx2 with
                          | intro hxp hxlt =>
                              exact Or.inl ⟨x, List.Mem.tail (k + 1) hmem, hxp, hxlt⟩
              | inr hall =>
                  refine Or.inr (fun x hmem hxp => ?_)
                  cases hmem with
                  | head => exact heq
                  | tail _ hmem' => exact hall x hmem' hxp

/-- Whenever every lineage carries share `<= 1/2`, exact Herfindahl satisfies `H_lin <= 1/2`. -/
theorem k13_all_at_most_half_implies_herfindahl_le_half (cs : List Nat)
    (hHalf : allAtMostHalf (totalRuns cs) cs) :
    2 * sumSq cs ≤ totalRuns cs * totalRuns cs ∧
    herfindahlExceedsHalf cs = false := by
  have hle : 2 * sumSq cs ≤ totalRuns cs * totalRuns cs := two_mul_sumSq_le_bound (totalRuns cs) cs hHalf
  exact ⟨hle, (natLtBool_false_iff (totalRuns cs * totalRuns cs) (2 * sumSq cs)).mpr hle⟩

/-- Balanced multi-region triangulation (`>= 3` lineages in `[1/6, 1/2]`) guarantees
    anti-monoculture (`activeLineages >= 3`). -/
theorem k13_balanced_triangulation_anti_monoculture (cs : List Nat)
    (hT : 1 ≤ totalRuns cs)
    (hBand : 3 ≤ countInBalancedBand (totalRuns cs) cs) :
    3 ≤ activeLineages cs :=
  nat_le_trans_pure hBand (countInBalancedBand_le_activeLineages (totalRuns cs) hT cs)

/-- Balanced multi-region triangulation (`>= 3` lineages each with share in `[1/6, 1/2]`
    and all shares `<= 1/2`) strictly guarantees `H_lin < 1/2` (`2 * sumSq < T^2`). -/
theorem k13_balanced_triangulation_strict_herfindahl_lt_half (cs : List Nat)
    (hT : 1 ≤ totalRuns cs)
    (hHalf : allAtMostHalf (totalRuns cs) cs)
    (hBand : 3 ≤ countInBalancedBand (totalRuns cs) cs) :
    2 * sumSq cs + 1 ≤ totalRuns cs * totalRuns cs := by
  cases exists_strict_or_all_half (totalRuns cs) cs hHalf with
  | inl hex => exact two_mul_sumSq_strict_if_strict_member (totalRuns cs) cs hHalf hex
  | inr hall =>
      have hlow : countInBalancedBand (totalRuns cs) cs * totalRuns cs ≤ 2 * totalRuns cs :=
        band_sum_lower_if_no_strict (totalRuns cs) hT cs hHalf hall
      have h3 : 3 * totalRuns cs ≤ 2 * totalRuns cs :=
        nat_le_trans_pure (nat_mul_le_mul_right_pure hBand (totalRuns cs)) hlow
      rw [nat_succ_mul_pure 2 (totalRuns cs)] at h3
      have hbad : 2 * totalRuns cs + 1 ≤ 2 * totalRuns cs :=
        nat_le_trans_pure (nat_add_le_add_left_pure (2 * totalRuns cs) hT) h3
      exact False.elim (nat_not_succ_le_self_pure (2 * totalRuns cs) hbad)

/-- Master Balanced Multi-Region Triangulation Theorem: `>= 3` lineages in `[1/6, 1/2]`
    (with all shares `<= 1/2`) guarantees `H_lin <= 1/2` (and strict `< 1/2`),
    anti-monoculture (`>= 3` active lineages), and `k13Violation = false`. -/
theorem k13_balanced_triangulation_passes_gate (cs : List Nat)
    (hT : 1 ≤ totalRuns cs)
    (hHalf : allAtMostHalf (totalRuns cs) cs)
    (hBand : 3 ≤ countInBalancedBand (totalRuns cs) cs) :
    2 * sumSq cs ≤ totalRuns cs * totalRuns cs ∧
    k13Violation cs = false ∧
    3 ≤ activeLineages cs := by
  have hH := k13_all_at_most_half_implies_herfindahl_le_half cs hHalf
  have hS : singleLineageExceedsHalf (totalRuns cs) cs = false :=
    singleLineageExceedsHalf_false_of_allAtMostHalf (totalRuns cs) cs hHalf
  have hK : k13Violation cs = false := by
    unfold k13Violation
    exact (bool_or_false_iff _ _).mpr ⟨hH.2, hS⟩
  exact ⟨hH.1, hK, k13_balanced_triangulation_anti_monoculture cs hT hBand⟩

/-! ### Theorem Group (c): Cross-Lineage Independent Review Soundness (`>= 2` Distinct Lineages) -/

/-- An independent verification panel pairing an author lineage with external reviewer lineages. -/
structure ReviewPanel where
  authorLineage : Lineage
  reviewers : List Lineage

/-- Membership test for a lineage in a list (constructive, zero axioms). -/
def memLineage (x : Lineage) : List Lineage → Bool
  | [] => false
  | y :: ys => lineageEq x y || memLineage x ys

/-- Exact count of distinct cognitive/geographic lineages represented in `ls`. -/
def countDistinctLineages (ls : List Lineage) : Nat :=
  (if memLineage .northAmerica ls then 1 else 0) +
  (if memLineage .europe ls then 1 else 0) +
  (if memLineage .eastAsia ls then 1 else 0) +
  (if memLineage .longContext4M ls then 1 else 0)

/-- True iff at least one reviewer comes from a strictly different geographic lineage than the author. -/
def hasDistinctGeographicLineage (author : Lineage) : List Lineage → Bool
  | [] => false
  | r :: rs => (!(lineageEq author r)) || hasDistinctGeographicLineage author rs

/-- Canonical cross-lineage review soundness gate. -/
def independentReviewSound (panel : ReviewPanel) : Bool :=
  hasDistinctGeographicLineage panel.authorLineage panel.reviewers

/-- Predicate asserting every reviewer has the exact same lineage as `lin`. -/
def allSameLineage (lin : Lineage) : List Lineage → Prop
  | [] => True
  | r :: rs => r = lin ∧ allSameLineage lin rs

private theorem memLineage_self_cons (a : Lineage) (rs : List Lineage) :
    memLineage a (a :: rs) = true := by
  unfold memLineage
  cases a <;> rfl

private theorem memLineage_distinct_tail {a b : Lineage} (hne : a ≠ b) (rs : List Lineage) :
    memLineage b (a :: rs) = memLineage b rs := by
  change (lineageEq b a || memLineage b rs) = memLineage b rs
  have hne' : b ≠ a := fun h => hne h.symm
  rw [(lineageEq_false_iff b a).mpr hne']
  cases memLineage b rs <;> rfl

private theorem memLineage_all_same_false {a b : Lineage} (hne : b ≠ a) :
    ∀ rs : List Lineage, allSameLineage a rs → memLineage b rs = false
  | [], _ => rfl
  | r :: rs, ⟨hr, hrest⟩ => by
      unfold memLineage
      rw [hr, (lineageEq_false_iff b a).mpr hne]
      exact memLineage_all_same_false hne rs hrest

private theorem hasDistinct_true_iff_exists_other (a : Lineage) :
    ∀ rs : List Lineage,
      hasDistinctGeographicLineage a rs = true ↔ ∃ b : Lineage, b ≠ a ∧ memLineage b rs = true
  | [] =>
      ⟨(fun h => by cases h), (fun ⟨_, _, hm⟩ => by cases hm)⟩
  | r :: rs => by
      unfold hasDistinctGeographicLineage
      constructor
      · intro hor
        cases (bool_or_true_iff _ _).mp hor with
        | inl hneq =>
            cases heq : lineageEq a r with
            | true =>
                rw [heq] at hneq
                cases hneq
            | false =>
                have hne : a ≠ r := (lineageEq_false_iff a r).mp heq
                exact ⟨r, fun h => hne h.symm, memLineage_self_cons r rs⟩
        | inr htail =>
            cases (hasDistinct_true_iff_exists_other a rs).mp htail with
            | intro b hb =>
                cases hb with
                | intro hba hmb =>
                    refine ⟨b, hba, ?_⟩
                    unfold memLineage
                    rw [hmb]
                    cases lineageEq b r <;> rfl
      · intro ⟨b, hba, hmb⟩
        unfold memLineage at hmb
        apply (bool_or_true_iff _ _).mpr
        cases (bool_or_true_iff _ _).mp hmb with
        | inl hbr =>
            have heq : b = r := (lineageEq_true_iff b r).mp hbr
            rw [← heq]
            have hab : a ≠ b := fun h => hba h.symm
            rw [(lineageEq_false_iff a b).mpr hab]
            exact Or.inl rfl
        | inr htail =>
            exact Or.inr ((hasDistinct_true_iff_exists_other a rs).mpr ⟨b, hba, htail⟩)

private theorem countDistinct_ge_two_of_two_mem {a b : Lineage} (hne : a ≠ b) (ls : List Lineage)
    (ha : memLineage a ls = true) (hb : memLineage b ls = true) :
    2 ≤ countDistinctLineages ls := by
  unfold countDistinctLineages
  cases a <;> cases b <;> first | exact False.elim (hne rfl) | (
    rw [ha, hb]
    cases memLineage .northAmerica ls <;>
    cases memLineage .europe ls <;>
    cases memLineage .eastAsia ls <;>
    cases memLineage .longContext4M ls <;>
    exact nat_succ_le_succ_pure (nat_succ_le_succ_pure (nat_zero_le_pure _))
  )

private theorem exists_other_of_countDistinct_ge_two (a : Lineage) (rs : List Lineage)
    (hge : 2 ≤ countDistinctLineages (a :: rs)) :
    ∃ b : Lineage, b ≠ a ∧ memLineage b rs = true := by
  unfold countDistinctLineages at hge
  cases a with
  | northAmerica =>
      rw [memLineage_self_cons .northAmerica rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs] at hge
      cases h1 : memLineage .europe rs with
      | true => exact ⟨.europe, (fun h => by cases h), h1⟩
      | false =>
          cases h2 : memLineage .eastAsia rs with
          | true => exact ⟨.eastAsia, (fun h => by cases h), h2⟩
          | false =>
              cases h3 : memLineage .longContext4M rs with
              | true => exact ⟨.longContext4M, (fun h => by cases h), h3⟩
              | false =>
                  rw [h1, h2, h3] at hge
                  exact False.elim (nat_not_succ_le_zero_pure (nat_le_of_succ_le_succ_pure hge))
  | europe =>
      rw [memLineage_self_cons .europe rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs] at hge
      cases h1 : memLineage .northAmerica rs with
      | true => exact ⟨.northAmerica, (fun h => by cases h), h1⟩
      | false =>
          cases h2 : memLineage .eastAsia rs with
          | true => exact ⟨.eastAsia, (fun h => by cases h), h2⟩
          | false =>
              cases h3 : memLineage .longContext4M rs with
              | true => exact ⟨.longContext4M, (fun h => by cases h), h3⟩
              | false =>
                  rw [h1, h2, h3] at hge
                  exact False.elim (nat_not_succ_le_zero_pure (nat_le_of_succ_le_succ_pure hge))
  | eastAsia =>
      rw [memLineage_self_cons .eastAsia rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs] at hge
      cases h1 : memLineage .northAmerica rs with
      | true => exact ⟨.northAmerica, (fun h => by cases h), h1⟩
      | false =>
          cases h2 : memLineage .europe rs with
          | true => exact ⟨.europe, (fun h => by cases h), h2⟩
          | false =>
              cases h3 : memLineage .longContext4M rs with
              | true => exact ⟨.longContext4M, (fun h => by cases h), h3⟩
              | false =>
                  rw [h1, h2, h3] at hge
                  exact False.elim (nat_not_succ_le_zero_pure (nat_le_of_succ_le_succ_pure hge))
  | longContext4M =>
      rw [memLineage_self_cons .longContext4M rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs,
          memLineage_distinct_tail (by intro h; cases h) rs] at hge
      cases h1 : memLineage .northAmerica rs with
      | true => exact ⟨.northAmerica, (fun h => by cases h), h1⟩
      | false =>
          cases h2 : memLineage .europe rs with
          | true => exact ⟨.europe, (fun h => by cases h), h2⟩
          | false =>
              cases h3 : memLineage .eastAsia rs with
              | true => exact ⟨.eastAsia, (fun h => by cases h), h3⟩
              | false =>
                  rw [h1, h2, h3] at hge
                  exact False.elim (nat_not_succ_le_zero_pure (nat_le_of_succ_le_succ_pure hge))

/-- Empty review panels are deterministically rejected. -/
theorem k13_empty_review_rejected (author : Lineage) :
    independentReviewSound ⟨author, []⟩ = false := rfl

/-- Homogeneous same-lineage self-reviews (echo-chamber verification) are deterministically rejected. -/
theorem k13_same_lineage_review_rejected (author : Lineage) :
    ∀ rs : List Lineage, allSameLineage author rs → independentReviewSound ⟨author, rs⟩ = false
  | [], _ => rfl
  | r :: rs, ⟨hr, hrest⟩ => by
      unfold independentReviewSound hasDistinctGeographicLineage
      rw [hr]
      have hself : lineageEq author author = true := (lineageEq_true_iff author author).mpr rfl
      rw [hself]
      exact k13_same_lineage_review_rejected author rs hrest

/-- Master Cross-Lineage Review Soundness Theorem: independent verification passes
    if and only if the combined `(author :: reviewers)` panel spans `>= 2` distinct lineages. -/
theorem k13_cross_lineage_review_iff_ge_two_distinct (panel : ReviewPanel) :
    independentReviewSound panel = true ↔
      2 ≤ countDistinctLineages (panel.authorLineage :: panel.reviewers) := by
  unfold independentReviewSound
  constructor
  · intro h
    cases (hasDistinct_true_iff_exists_other panel.authorLineage panel.reviewers).mp h with
    | intro b hb =>
        cases hb with
        | intro hba hmb =>
            have ha : memLineage panel.authorLineage (panel.authorLineage :: panel.reviewers) = true :=
              memLineage_self_cons panel.authorLineage panel.reviewers
            have hb' : memLineage b (panel.authorLineage :: panel.reviewers) = true := by
              unfold memLineage
              rw [hmb]
              cases lineageEq b panel.authorLineage <;> rfl
            exact countDistinct_ge_two_of_two_mem (fun heq => hba heq.symm)
              (panel.authorLineage :: panel.reviewers) ha hb'
  · intro hge
    exact (hasDistinct_true_iff_exists_other panel.authorLineage panel.reviewers).mpr
      (exists_other_of_countDistinct_ge_two panel.authorLineage panel.reviewers hge)

/-- Any distinct-lineage reviewer yields a sound 2-lineage verification panel. -/
theorem k13_distinct_reviewer_sound (author reviewer : Lineage) (hne : author ≠ reviewer) :
    independentReviewSound ⟨author, [reviewer]⟩ = true ∧
    2 ≤ countDistinctLineages [author, reviewer] := by
  have hs : independentReviewSound ⟨author, [reviewer]⟩ = true := by
    unfold independentReviewSound hasDistinctGeographicLineage
    rw [(lineageEq_false_iff author reviewer).mpr hne]
    rfl
  exact ⟨hs, (k13_cross_lineage_review_iff_ge_two_distinct ⟨author, [reviewer]⟩).mp hs⟩

/-- A 3-region (`North America`, `Europe`, `East Asia`) reviewer bench guarantees
    independent review soundness for EVERY author lineage (`>= 3` distinct lineages). -/
theorem k13_three_region_bench_always_sound (author : Lineage) :
    independentReviewSound ⟨author, [.northAmerica, .europe, .eastAsia]⟩ = true ∧
    3 ≤ countDistinctLineages (author :: [.northAmerica, .europe, .eastAsia]) := by
  cases author <;> exact ⟨rfl, nat_succ_le_succ_pure (nat_succ_le_succ_pure (nat_succ_le_succ_pure (nat_zero_le_pure _)))⟩

/-! ### Theorem Group (d): 4-Tier `gpt-6.3-astra` Effort Strict Ordering & `ultra` Budget Cap -/

/-- Canonical 4-tier reasoning effort scale for `codex/gpt-6.3-astra`. -/
inductive EffortTier where
  | medium
  | high
  | xhigh
  | ultra

/-- Strictly increasing integer rank for the 4 Astra effort tiers. -/
def effortRank : EffortTier → Nat
  | .medium => 0
  | .high => 1
  | .xhigh => 2
  | .ultra => 3

/-- Strict effort order `a < b`. -/
def effortLt (a b : EffortTier) : Prop :=
  effortRank a + 1 ≤ effortRank b

/-- Whether an effort tier is eligible as an automatic default (strictly `false` for `ultra`). -/
def isDefaultAllowed : EffortTier → Bool
  | .medium => true
  | .high => true
  | .xhigh => true
  | .ultra => false

/-- Strict 4-tier effort chain `medium < high < xhigh < ultra`. -/
theorem k13_effort_tier_strict_ordering :
    effortLt .medium .high ∧ effortLt .high .xhigh ∧ effortLt .xhigh .ultra :=
  ⟨Nat.le.refl, Nat.le.refl, Nat.le.refl⟩

/-- Effort order is strictly transitive. -/
theorem k13_effort_tier_lt_trans {a b c : EffortTier}
    (h1 : effortLt a b) (h2 : effortLt b c) : effortLt a c :=
  nat_le_trans_pure h1 (nat_le_trans_pure (Nat.le.step Nat.le.refl) h2)

/-- Effort order is strictly irreflexive (`¬ (a < a)`). -/
theorem k13_effort_tier_lt_irrefl (a : EffortTier) : ¬ effortLt a a :=
  nat_not_succ_le_self_pure (effortRank a)

/-- `ultra` is strictly greater than every default-eligible tier (`medium`, `high`, `xhigh`)
    and is NEVER default-eligible (`isDefaultAllowed ultra = false`). -/
theorem k13_default_effort_never_ultra (t : EffortTier) :
    (isDefaultAllowed t = true → t ≠ .ultra ∧ effortLt t .ultra) ∧
    isDefaultAllowed .ultra = false := by
  refine ⟨?_, rfl⟩
  cases t with
  | medium => intro _; exact ⟨(fun h => by cases h), Nat.le.step (Nat.le.step Nat.le.refl)⟩
  | high => intro _; exact ⟨(fun h => by cases h), Nat.le.step Nat.le.refl⟩
  | xhigh => intro _; exact ⟨(fun h => by cases h), Nat.le.refl⟩
  | ultra => intro h; cases h

/-- Accounting record for `gpt-6.3-astra` total vs. `ultra`-tier invocations. -/
structure AstraBudget where
  astraRuns : Nat
  ultraRuns : Nat
  explicitFrontierFlagged : Bool

/-- Canonical `K-13` `ultra`-budget cap: `3 * ultraRuns <= astraRuns` unless explicitly frontier-flagged. -/
def ultraBudgetCapOk (b : AstraBudget) : Bool :=
  b.explicitFrontierFlagged || natLeBool (3 * b.ultraRuns) b.astraRuns

/-- Exact `↔` characterization of the `ultra`-budget cap invariant. -/
theorem k13_ultra_budget_cap_exact_iff (b : AstraBudget) :
    ultraBudgetCapOk b = true ↔
      b.explicitFrontierFlagged = true ∨ 3 * b.ultraRuns ≤ b.astraRuns := by
  unfold ultraBudgetCapOk
  constructor
  · intro h
    cases (bool_or_true_iff _ _).mp h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr ((natLeBool_true_iff _ _).mp h2)
  · intro h
    apply (bool_or_true_iff _ _).mpr
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr ((natLeBool_true_iff _ _).mpr h2)

/-- Unflagged `ultra` overuse (`3 * ultraRuns > astraRuns`) deterministically fails the budget cap. -/
theorem k13_ultra_budget_cap_rejects_overuse (astraRuns ultraRuns : Nat)
    (hover : astraRuns + 1 ≤ 3 * ultraRuns) :
    ultraBudgetCapOk ⟨astraRuns, ultraRuns, false⟩ = false := by
  unfold ultraBudgetCapOk
  exact (natLeBool_false_iff (3 * ultraRuns) astraRuns).mpr hover

/-- Zero `ultra` runs always satisfies the budget cap for any Astra count and flag. -/
theorem k13_ultra_budget_cap_zero_ultra_ok (astraRuns : Nat) (flag : Bool) :
    ultraBudgetCapOk ⟨astraRuns, 0, flag⟩ = true := by
  unfold ultraBudgetCapOk
  exact (bool_or_true_iff _ _).mpr (Or.inr ((natLeBool_true_iff 0 astraRuns).mpr (nat_zero_le_pure astraRuns)))

/-- Running a non-`ultra` (`medium`/`high`/`xhigh`) Astra job preserves the unflagged budget cap. -/
theorem k13_ultra_budget_cap_preserved_by_standard_run (a u : Nat)
    (hok : ultraBudgetCapOk ⟨a, u, false⟩ = true) :
    ultraBudgetCapOk ⟨a + 1, u, false⟩ = true := by
  unfold ultraBudgetCapOk at hok ⊢
  exact (natLeBool_true_iff (3 * u) (a + 1)).mpr (Nat.le.step ((natLeBool_true_iff (3 * u) a).mp hok))

/-- Adding `3` total Astra runs per `1` new `ultra` run preserves the unflagged budget cap inductively. -/
theorem k13_ultra_budget_cap_preserved_by_three_to_one_batch (a u : Nat)
    (hok : ultraBudgetCapOk ⟨a, u, false⟩ = true) :
    ultraBudgetCapOk ⟨a + 3, u + 1, false⟩ = true := by
  unfold ultraBudgetCapOk at hok ⊢
  have hle : 3 * u ≤ a := (natLeBool_true_iff (3 * u) a).mp hok
  exact (natLeBool_true_iff (3 * (u + 1)) (a + 3)).mpr (nat_add_le_add_right_pure hle 3)

/-- Explicit frontier-flagged challenges are deterministically allowed by the budget cap. -/
theorem k13_ultra_budget_cap_explicit_frontier_allows (a u : Nat) :
    ultraBudgetCapOk ⟨a, u, true⟩ = true := rfl

/-! ### Theorem Group (e): Concrete Non-Vacuity Witness (`LPI-55`) -/

/-- Non-vacuity witness instantiating monoculture violation, live Codex-heavy violation,
    balanced 4-lineage triangulation passing (`H_lin = 13/49 < 1/2`), cross-lineage vs.
    same-lineage review outcomes, and tiered Astra `ultra` cap boundary (`6 vs 5` for `u=2`). -/
theorem k13_lpi55_global_diversity_witness :
    k13Violation (singleLineageCounts .northAmerica 27).toList = true ∧
    k13Violation [29, 1, 1, 1] = true ∧
    k13Violation [2, 2, 2, 1] = false ∧
    2 * sumSq [2, 2, 2, 1] + 1 ≤ totalRuns [2, 2, 2, 1] * totalRuns [2, 2, 2, 1] ∧
    3 ≤ activeLineages [2, 2, 2, 1] ∧
    independentReviewSound ⟨.northAmerica, [.northAmerica]⟩ = false ∧
    independentReviewSound ⟨.northAmerica, [.europe, .eastAsia]⟩ = true ∧
    isDefaultAllowed .ultra = false ∧
    ultraBudgetCapOk ⟨6, 2, false⟩ = true ∧
    ultraBudgetCapOk ⟨5, 2, false⟩ = false := by
  have h27 : k13Violation (singleLineageCounts .northAmerica 27).toList = true :=
    (k13_any_geographic_monoculture_violates_gate .northAmerica 27
      (nat_succ_le_succ_pure (nat_zero_le_pure 26))).2.1
  have h29 : k13Violation [29, 1, 1, 1] = true :=
    (k13_violation_exact_iff [29, 1, 1, 1]).mpr (Or.inr rfl)
  refine ⟨h27, h29, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact (natLeBool_true_iff (2 * sumSq [2, 2, 2, 1] + 1) (totalRuns [2, 2, 2, 1] * totalRuns [2, 2, 2, 1])).mp rfl
  · exact (natLeBool_true_iff 3 (activeLineages [2, 2, 2, 1])).mp rfl

end CognitiveDiversityGate
