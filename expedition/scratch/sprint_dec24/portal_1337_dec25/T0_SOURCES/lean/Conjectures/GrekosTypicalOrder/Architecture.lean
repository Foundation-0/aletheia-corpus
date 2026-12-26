import Conjectures.GrekosTypicalOrder.FiniteStages
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Stage assembly (architecture of `lower.md`, "Passing to the limit")

The lower-bound construction runs in stages.  A *stage state* records a cutoff `M`, the fixed
finite segment `E`, the marks `mk 0, …, mk (cnt - 1)` and the tail window `tail`.  An abstract
invariant `Inv` (to be instantiated by the quantitative invariant of the construction) is assumed to
be preserved by two operations:

* `AddMarkStatement` (`lower.md`, "Adding a mark"),
* `GapStatement` (`gap.md`, together with the change of modulus of `pairs.md`).

`S_three_eq_five_of_steps` shows that these two statements, an initial state, and the trivial
bookkeeping condition `hmk` imply `S 3 = 5` (and the existence of the basis of order three with
typical order five).  No axioms are used: the two operations are hypotheses of the theorem.
-/

open Pointwise

namespace GrekosTypicalOrder

namespace Architecture

structure StageData where
  M : ℕ
  E : Finset ℕ
  cnt : ℕ
  mark : ℕ → ℕ
  tail : Set ℕ

/-- Adding a mark. -/
def AddMarkStatement (I1 I2 : StageData → Prop) : Prop :=
  ∀ s, I1 s → ∃ s' : StageData, I2 s' ∧ s'.cnt = s.cnt + 1 ∧
    (∀ k < s.cnt, s'.mark k = s.mark k) ∧ s.M ≤ s'.M ∧
    (∀ x ≤ s.M, x ∈ s'.E ↔ x ∈ s.E) ∧ s.M < s'.mark s.cnt ∧ s'.mark s.cnt ∈ s'.E

/-- Making a gap after the deletion of the mark `s.mark i` (including the change of modulus):
`B` is the finite set `F ∪ T'`, which agrees with `s.E` up to `s.M`, covers `[N, s'.M]` by three
terms and omits `n` from the fourfold sums avoiding the mark; the next state is its segment
below `s'.M`. -/
def GapStatement (N : ℕ) (I1 I2 : StageData → Prop) : Prop :=
  ∀ s, I2 s → ∀ i < s.cnt, ∀ Λ : ℕ, ∃ (s' : StageData) (B : Finset ℕ) (n : ℕ),
    I1 s' ∧ s'.cnt = s.cnt ∧ s'.mark = s.mark ∧ s.M ≤ s'.M ∧ Λ ≤ n ∧ n ≤ s'.M ∧
    (∀ x ≤ s.M, x ∈ B ↔ x ∈ s.E) ∧ (∀ x, x ∈ s'.E ↔ x ∈ B ∧ x ≤ s'.M) ∧
    s.mark i ∈ B ∧ (∀ g, N ≤ g → g ≤ s'.M → g ∈ 3 • (B : Set ℕ)) ∧
    n ∉ 4 • ((B : Set ℕ) \ {s.mark i})

theorem padicValNat_two_mul_odd (k t : ℕ) : padicValNat 2 (2 ^ k * (2 * t + 1)) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem padicValNat_two_lt (j : ℕ) : padicValNat 2 (j + 1) < j + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ^ padicValNat 2 (j + 1) ∣ j + 1 := pow_padicValNat_dvd
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : padicValNat 2 (j + 1) < 2 ^ padicValNat 2 (j + 1) := Nat.lt_two_pow_self
  omega

structure StepRel (N : ℕ) (I1 I2 : StageData → Prop) (j : ℕ) (s s1 s2 : StageData)
    (B : Finset ℕ) (n : ℕ) : Prop where
  inv1 : I2 s1
  cnt1 : s1.cnt = j + 1
  mark1 : ∀ k < j, s1.mark k = s.mark k
  M1 : s.M ≤ s1.M
  E1 : ∀ x ≤ s.M, x ∈ s1.E ↔ x ∈ s.E
  new : s.M < s1.mark j
  inE : s1.mark j ∈ s1.E
  inv2 : I1 s2
  cnt2 : s2.cnt = j + 1
  mark2 : s2.mark = s1.mark
  M2 : s1.M ≤ s2.M
  hn : j ≤ n
  hnM : n ≤ s2.M
  agree : ∀ x ≤ s1.M, x ∈ B ↔ x ∈ s1.E
  seg : ∀ x, x ∈ s2.E ↔ x ∈ B ∧ x ≤ s2.M
  bB : s1.mark (padicValNat 2 (j + 1)) ∈ B
  cov : ∀ g, N ≤ g → g ≤ s2.M → g ∈ 3 • (B : Set ℕ)
  gap : n ∉ 4 • ((B : Set ℕ) \ {s1.mark (padicValNat 2 (j + 1))})

theorem stepRel_exists (N : ℕ) (I1 I2 : StageData → Prop) (hadd : AddMarkStatement I1 I2)
    (hgap : GapStatement N I1 I2) :
    ∀ (j : ℕ) (s : StageData), I1 s ∧ s.cnt = j →
      ∃ (s1 s2 : StageData) (B : Finset ℕ) (n : ℕ), StepRel N I1 I2 j s s1 s2 B n := by
  rintro j s ⟨hs, hc⟩
  obtain ⟨s1, h1, c1, m1, M1, E1, new, inE⟩ := hadd s hs
  have hi : padicValNat 2 (j + 1) < s1.cnt := by rw [c1, hc]; exact padicValNat_two_lt j
  obtain ⟨s2, B, n, h2, c2, m2, M2, hn, hnM, hag, hseg, hbB, hcov, hgp⟩ :=
    hgap s1 h1 _ hi j
  exact ⟨s1, s2, B, n, ⟨h1, by rw [c1, hc], fun k hk => m1 k (by omega), M1, E1,
    by rw [← hc]; exact new, by rw [← hc]; exact inE, h2, by rw [c2, c1, hc], m2, M2, hn, hnM,
    hag, hseg, hbB, hcov, hgp⟩⟩

theorem S_three_eq_five_of_steps (N : ℕ) (I1 I2 : StageData → Prop)
    (hadd : AddMarkStatement I1 I2) (hgap : GapStatement N I1 I2)
    (hmk1 : ∀ s, I1 s → ∀ k < s.cnt, s.mark k ≤ s.M)
    (hmk2 : ∀ s, I2 s → ∀ k < s.cnt, s.mark k ≤ s.M)
    (hinit : ∃ s, I1 s ∧ s.cnt = 0) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 := by
  obtain ⟨s0, hs0, hc0⟩ := hinit
  have hstep := stepRel_exists N I1 I2 hadd hgap
  choose! S1 S2 Bf nf hP using hstep
  let seq : ℕ → StageData := fun j => Nat.rec s0 (fun j s => S2 j s) j
  have hseq0 : seq 0 = s0 := rfl
  have hseqS : ∀ j, seq (j + 1) = S2 j (seq j) := fun j => rfl
  have hinv : ∀ j, I1 (seq j) ∧ (seq j).cnt = j := by
    intro j
    induction j with
    | zero => exact ⟨hs0, hc0⟩
    | succ j ih =>
      have := hP j (seq j) ih
      rw [hseqS]
      exact ⟨this.inv2, this.cnt2⟩
  have hR : ∀ j, StepRel N I1 I2 j (seq j) (S1 j (seq j)) (seq (j + 1)) (Bf j (seq j))
      (nf j (seq j)) := fun j => by rw [hseqS]; exact hP j (seq j) (hinv j)
  set b : ℕ → ℕ := fun k => (S1 k (seq k)).mark k with hb
  -- marks are stable
  have hQ : ∀ j, ∀ i < j, (seq j).mark i = b i := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      have hr := hR j
      rw [hr.mark2]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [hr.mark1 i h, ih i h]
      · rfl
  have hS1 : ∀ j, ∀ i ≤ j, (S1 j (seq j)).mark i = b i := by
    intro j i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · rw [(hR j).mark1 i h, hQ j i h]
    · rfl
  have hMmono : Monotone (fun j => (seq (j + 1)).M) := by
    apply monotone_nat_of_le_succ
    intro j
    have h1 := hR (j + 1)
    have h2 := hR j
    show (seq (j + 1)).M ≤ (seq (j + 1 + 1)).M
    exact h1.M1.trans h1.M2
  refine Limit.S_three_eq_five_of_finite_stages (B := fun j => ((Bf j (seq j) : Finset ℕ) : Set ℕ))
    (M := fun j => (seq (j + 1)).M) hMmono ?_ ?_ N ?_ b ?_ (fun j => padicValNat 2 (j + 1))
    (fun j => nf j (seq j)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro L
    refine ⟨L, ?_⟩
    have := hR L
    exact this.hn.trans this.hnM
  · intro j x hx
    have h1 := hR (j + 1)
    have h2 := hR j
    have hxs : x ≤ (S1 (j + 1) (seq (j + 1))).M := hx.trans h1.M1
    simp only [Finset.mem_coe]
    rw [h1.agree x hxs, h1.E1 x hx, h2.seg x]
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · intro j g hg hgM
    exact (hR j).cov g hg hgM
  · have hlt : ∀ i k, i < k → b i < b k := by
      intro i k hik
      have hr := hR k
      have h1 : b i = (seq k).mark i := (hQ k i hik).symm
      have h2 : (seq k).mark i ≤ (seq k).M :=
        hmk1 (seq k) (hinv k).1 i (by rw [(hinv k).2]; exact hik)
      have h3 : (seq k).M < b k := hr.new
      omega
    intro i k hik
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hlt i k h; omega
    · have := hlt k i h; omega
  · intro k
    have hinj : Function.Injective (fun t : ℕ => 2 ^ k * (2 * t + 1) - 1) := by
      intro t t' h
      have hp : 0 < 2 ^ k := by positivity
      have h1 : 2 ^ k * (2 * t + 1) = 2 ^ k * (2 * t' + 1) := by
        have : 1 ≤ 2 ^ k * (2 * t + 1) := Nat.mul_pos hp (by omega)
        have : 1 ≤ 2 ^ k * (2 * t' + 1) := Nat.mul_pos hp (by omega)
        simp only at h
        omega
      have := Nat.eq_of_mul_eq_mul_left hp h1
      omega
    refine Set.infinite_of_injective_forall_mem hinj (fun t => ?_)
    show padicValNat 2 (2 ^ k * (2 * t + 1) - 1 + 1) = k
    have : 1 ≤ 2 ^ k * (2 * t + 1) := Nat.mul_pos (by positivity) (by omega)
    rw [Nat.sub_add_cancel this]
    exact padicValNat_two_mul_odd k t
  · intro j
    have hr := hR j
    show b (padicValNat 2 (j + 1)) ∈ (Bf j (seq j) : Set ℕ)
    rw [← hS1 j _ (by have := padicValNat_two_lt j; omega)]
    exact hr.bB
  · intro j
    have hr := hR j
    show b (padicValNat 2 (j + 1)) ≤ (seq (j + 1)).M
    have hlt := padicValNat_two_lt j
    rw [← hS1 j _ (by omega)]
    have := hmk2 (S1 j (seq j)) hr.inv1 _ (by rw [hr.cnt1]; exact hlt)
    exact this.trans hr.M2
  · intro j; exact (hR j).hnM
  · intro j; exact (hR j).hn
  · intro j
    have hr := hR j
    have hlt := padicValNat_two_lt j
    have := hr.gap
    rw [hS1 j _ (by omega)] at this
    exact this

end Architecture

end GrekosTypicalOrder
