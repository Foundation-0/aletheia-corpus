module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite return of the score reflection

A conditional alternative to coordinate-integrality in `Reflection.Return`.
In width n, reverse k coordinates and then apply the score reflection.
On vectors constant on the reversed and unreversed blocks the composition
has determinant one and trace 4k/n - 2. A finite orbit of the block indicator
forces n to divide 4k. In particular, above width four, paired reversal
selects eight and individual reversal cannot have finite return.

The finite-orbit hypothesis is additional, not a consequence of inference.
The proof uses the algebraic-integer argument underlying Niven's theorem.
-/

namespace Return.FiniteOrbit
open Function
open scoped BigOperators

/-- The two block values after sign reversal followed by reflection, with c = 2k/n - 1. -/
def step (c : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  (c * x.1 - (1-c) * x.2, (1+c) * x.1 + c * x.2)

def FiniteReturn (c : ℚ) : Prop :=
  (Set.range fun m : ℕ => (step c)^[m] (1, 0)).Finite

private theorem step_injective (c : ℚ) : Injective (step c) := by
  intro x y h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change c*x.1-(1-c)*x.2 = c*y.1-(1-c)*y.2 at a
  change (1+c)*x.1+c*x.2 = (1+c)*y.1+c*y.2 at b
  apply Prod.ext
  · linear_combination c*a+(1-c)*b
  · linear_combination -(1+c)*a+c*b

/-- A finite orbit is equivalent to positive return time because the step is injective. -/
theorem return_iff (c : ℚ) : FiniteReturn c ↔
    ∃ m : ℕ, 0 < m ∧ (step c)^[m] (1, 0) = (1, 0) := by
  constructor
  · intro h
    have ne : ¬ Injective (fun m : ℕ => (step c)^[m] (1, 0)) :=
      fun hi => Set.infinite_range_of_injective hi h
    simp only [Injective, not_forall] at ne
    obtain ⟨a,b,e,ab⟩ := ne
    rcases lt_or_gt_of_ne ab with hab | hba
    · exact ⟨b-a, Nat.sub_pos_of_lt hab, iterate_cancel (step_injective c) e.symm⟩
    · exact ⟨a-b, Nat.sub_pos_of_lt hba, iterate_cancel (step_injective c) e⟩
  · rintro ⟨m,hm,h⟩
    have hp : IsPeriodicPt (step c) m (1,0) := h
    refine (Set.finite_range (fun i : Fin m => (step c)^[i.val] (1,0))).subset ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j % m, Nat.mod_lt j hm⟩, hp.iterate_mod_apply j⟩

/-- A rational trace must be an integer if the nonzero block indicator returns.
This is the same algebraic-integer obstruction as in Niven's theorem. -/
theorem integral_trace {c : ℚ} (hc : 1+c ≠ 0) (h : FiniteReturn c) :
    ∃ a : ℤ, (a : ℚ) = 2*c := by
  obtain ⟨m,hm,ret⟩ := (return_iff c).mp h
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ)^2-1) (n := 2) (by decide)
  let z : ℂ := (c : ℂ)+w
  let zi : ℂ := (c : ℂ)-w
  let read : ℚ × ℚ → ℂ := fun x => (1+(c : ℂ))*(x.1 : ℂ)+w*(x.2 : ℂ)
  have product : z*zi = 1 := by
    dsimp [z,zi]
    linear_combination -hw
  have intertwines (x : ℚ × ℚ) : read (step c x) = z * read x := by
    dsimp [read,step,z]
    push_cast
    linear_combination -(x.2 : ℂ)*hw
  have iterates (j : ℕ) : read ((step c)^[j] (1,0)) = z^j * read (1,0) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [iterate_succ_apply',intertwines,ih,pow_succ]
        ring
  have e := iterates m
  rw [ret] at e
  have live : read (1,0) ≠ 0 := by
    have eq : read (1,0) = (↑(1+c) : ℂ) := by simp [read]
    rw [eq]
    exact_mod_cast hc
  have zp : z^m = 1 := mul_right_cancel₀ live (by simpa using e.symm)
  have zip : zi^m = 1 := by
    have p : z^m * zi^m = 1 := by rw [← mul_pow,product,one_pow]
    simpa [zp] using p
  have hz : IsIntegral ℤ z := IsIntegral.of_pow hm (zp ▸ isIntegral_one)
  have hi : IsIntegral ℤ zi := IsIntegral.of_pow hm (zip ▸ isIntegral_one)
  have ht : IsIntegral ℤ (↑(2*c) : ℂ) := by
    convert hz.add hi using 1
    push_cast
    dsimp [z,zi]
    ring
  obtain ⟨a,ha⟩ := ht.mem_range_ratCast_iff.mp ⟨2*c,rfl⟩
  exact ⟨a, by exact_mod_cast ha⟩

/-- The arithmetic consequence does not prescribe an integral lattice. -/
theorem width_dvd {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : FiniteReturn (2*(k : ℚ)/(n : ℚ)-1)) : n ∣ 4*k := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : 1 + (2*(k : ℚ)/(n : ℚ)-1) ≠ 0 := by
    rw [show 1 + (2*(k : ℚ)/(n : ℚ)-1) = 2*(k : ℚ)/(n : ℚ) by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne')) hnq
  obtain ⟨a,ha⟩ := integral_trace hc h
  have eq : (n : ℚ)*((a : ℚ)+2) = 4*(k : ℚ) := by
    rw [ha]
    field_simp [hnq]
    ring
  have d : (n : ℤ) ∣ 4*(k : ℤ) := ⟨a+2,by exact_mod_cast eq.symm⟩
  exact_mod_cast d

/-- At width eight the pair indicator returns after three applications. -/
theorem pair_returns : FiniteReturn (2*(2 : ℚ)/8-1) := by
  apply (return_iff _).mpr
  refine ⟨3,by decide,?_⟩
  norm_num [Function.iterate_succ_apply', step, Prod.mk.injEq]

/-- Above width four, finite paired return selects exactly eight. -/
theorem pair_iff {n : ℕ} (large : 4 < n) :
    FiniteReturn (2*(2 : ℚ)/(n : ℚ)-1) ↔ n = 8 := by
  constructor
  · intro h
    have d : n ∣ 8 := width_dvd (by omega) (k := 2) (by decide) h
    have le := Nat.le_of_dvd (by decide : 0 < 8) d
    interval_cases n <;> norm_num at *
  · rintro rfl
    exact pair_returns

/-- Above width four, an individual reversal cannot have finite return. -/
theorem single_fails {n : ℕ} (large : 4 < n) :
    ¬ FiniteReturn (2*(1 : ℚ)/(n : ℚ)-1) := by
  intro h
  have d : n ∣ 4 := width_dvd (by omega) (k := 1) (by decide) h
  have le := Nat.le_of_dvd (by decide : 0 < 4) d
  omega

/-! Realize the calculation on the full coordinate space. The two blocks
are disjoint. Exchanging two reversed coordinates has no effect on a vector
constant on that block, so k = 2 also covers the signed exchange. -/
abbrev Word (k l : ℕ) := Fin k ⊕ Fin l → ℚ

def block {k l : ℕ} (x : ℚ × ℚ) : Word k l :=
  Sum.elim (fun _ => x.1) (fun _ => x.2)

def flip {k l : ℕ} (x : Word k l) : Word k l
  | .inl i => -x (.inl i)
  | .inr j => x (.inr j)

def reflect {k l : ℕ} (x : Word k l) : Word k l :=
  fun i => x i - 2*(∑ j, x j)/((k : ℚ)+(l : ℚ))

def move {k l : ℕ} (x : Word k l) : Word k l := reflect (flip x)

def parameter (k l : ℕ) : ℚ := 2*(k : ℚ)/((k : ℚ)+(l : ℚ))-1

theorem block_step {k l : ℕ} (hk : 0 < k) (x : ℚ × ℚ) :
    move (block (k := k) (l := l) x) = block (step (parameter k l) x) := by
  have hn : (k : ℚ)+(l : ℚ) ≠ 0 := by positivity
  funext i
  cases i <;> simp [move,reflect,flip,block,step,parameter] <;>
    field_simp [hn] <;> ring

private theorem block_injective {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Injective (block (k := k) (l := l)) := by
  intro x y h
  exact Prod.ext (congrFun h (.inl ⟨0,hk⟩)) (congrFun h (.inr ⟨0,hl⟩))

private theorem block_iterates {k l : ℕ} (hk : 0 < k) (j : ℕ) :
    (move (k := k) (l := l))^[j] (block (1,0)) =
      block ((step (parameter k l))^[j] (1,0)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,block_step hk,iterate_succ_apply']

/-- The finite return question on the whole word is exactly the
two-block calculation. -/
theorem word_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (Set.range fun j : ℕ => (move (k := k) (l := l))^[j] (block (1,0))).Finite ↔
      FiniteReturn (parameter k l) := by
  simp only [block_iterates hk, Set.range_comp', FiniteReturn]
  exact Set.finite_image_iff (block_injective hk hl).injOn

/-- On the full coordinate space, width eight is exactly the finite-return
case for two reversed coordinates when the total width is above four. -/
theorem word_pair_iff {l : ℕ} (large : 4 < 2+l) :
    (Set.range fun j : ℕ => (move (k := 2) (l := l))^[j] (block (1,0))).Finite ↔
      2+l = 8 := by
  rw [word_iff (by decide) (by omega)]
  simpa [parameter,Nat.cast_add] using (pair_iff (n := 2+l) large)

/-- The analogous orbit cannot be finite for one reversed coordinate. -/
theorem word_single_fails {l : ℕ} (large : 4 < 1+l) :
    ¬ (Set.range fun j : ℕ => (move (k := 1) (l := l))^[j] (block (1,0))).Finite := by
  rw [word_iff (by decide) (by omega)]
  simpa [parameter,Nat.cast_add] using (single_fails (n := 1+l) large)

#print axioms word_pair_iff
#print axioms word_single_fails
#print axioms word_iff
#print axioms pair_iff
#print axioms single_fails

end Return.FiniteOrbit
