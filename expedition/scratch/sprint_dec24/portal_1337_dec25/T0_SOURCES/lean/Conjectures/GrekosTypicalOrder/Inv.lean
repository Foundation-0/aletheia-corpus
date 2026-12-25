import Conjectures.GrekosTypicalOrder.Architecture
import Conjectures.GrekosTypicalOrder.RichInf
import Conjectures.GrekosTypicalOrder.RichAl
import Conjectures.GrekosTypicalOrder.Superlog
import Conjectures.GrekosTypicalOrder.Modular

/-!
# The stage invariant

`Inv N sl s` is the invariant of the lower-bound construction between two operations: `sl = 2`
before a mark is added, `sl = 1` between adding the mark and making the gap.

The set `Al` of allowed classes modulo `p` contains every class of the tail; the classes of the
marks are outside `Al` and each mark is alone in its class modulo `p` within `E`.  Before a
mark is added one further class `r ∉ Al` is reserved (absent from `E`) for the next mark.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

namespace Architecture

/-- The stage invariant. -/
def Inv (N sl : ℕ) (s : StageData) : Prop :=
  ∃ (m d lo p : ℕ) (f : ℕ → ℕ) (Ex Al : Finset ℕ),
    0 < m ∧ 8 * (s.cnt + sl) < m ∧
    (∀ e ∈ s.E, e ≤ s.M) ∧ (∀ k < s.cnt, s.mark k ∈ s.E) ∧
    (∀ r, ∃ e ∈ s.E, e ≡ r [MOD m]) ∧ (∀ k < s.cnt, ¬ s.mark k ≡ d [MOD m]) ∧
    (∀ v ∈ s.tail, s.M < v ∧ v ≡ d [MOD m]) ∧
    (∀ k < s.cnt, UniqueAt ((s.E : Set ℕ) ∪ s.tail) (s.mark k)) ∧
    (∀ g, N ≤ g → g ∈ 3 • ((s.E : Set ℕ) ∪ s.tail)) ∧
    (∀ z ∈ Ex, ∃ a ∈ s.E, ∃ b ∈ s.E, z = a + b) ∧
    8 * (s.cnt + sl + 2) < p ∧ Nat.Coprime m p ∧
    RichI s.tail (okR {1, p} p Al m d) lo Ex (fun _ s => f s) ∧ Superlog f ∧
    (∀ a ∈ Al, a < p) ∧ p < 2 * Al.card ∧ (∀ v ∈ s.tail, v % p ∈ Al) ∧
    (∀ k < s.cnt, s.mark k % p ∉ Al) ∧
    (∀ k < s.cnt, ∀ e ∈ s.E, e ≡ s.mark k [MOD p] → e = s.mark k) ∧
    (sl = 2 → ∃ r, r % p ∉ Al ∧ (∀ e ∈ s.E, ¬ e ≡ r [MOD p]) ∧
      ∀ x < p, x ∉ Al → x = r % p ∨ ∃ k < s.cnt, s.mark k % p = x) ∧
    (sl = 1 → ∀ x < p, x ∉ Al → ∃ k < s.cnt, s.mark k % p = x)

theorem Inv.mark_le {N sl : ℕ} {s : StageData} (h : Inv N sl s) :
    ∀ k < s.cnt, s.mark k ≤ s.M := by
  obtain ⟨m, d, lo, p, f, Ex, Al, _, _, hEM, hmE, _⟩ := h
  exact fun k hk => hEM _ (hmE k hk)

/-- The initial stage: `E = {0, …, 18}`, no marks, tail the multiples of `19` above `18` outside
the class `36` modulo `37`. -/
def initState : StageData :=
  ⟨18, Finset.range 19, 0, fun _ => 0,
    {x | 19 ≤ x ∧ x ≡ 0 [MOD 19] ∧ x % 37 ∈ Finset.range 36}⟩

theorem Inv_init (N : ℕ) (hN : 76 ≤ N) : Inv N 2 initState := by
  refine ⟨19, 0, 2 * 19, 37, fun s => ((s + 1) / 2 - 19) / (19 * 37), ∅, Finset.range 36,
    by norm_num, by simp [initState], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [initState],
    by norm_num, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [initState] at he ⊢; omega
  · intro k hk; simp [initState] at hk
  · intro r
    exact ⟨r % 19, by simp [initState]; exact Nat.mod_lt _ (by norm_num), Nat.mod_modEq r 19⟩
  · intro k hk; simp [initState] at hk
  · intro v hv
    simp only [initState, Set.mem_ofPred_eq] at hv ⊢
    exact ⟨by omega, hv.2.1⟩
  · intro k hk; simp [initState] at hk
  · intro g hg
    refine mem_three.2 ?_
    set q := g / 19 with hq
    have hq4 : 4 ≤ q := by omega
    have key : ∃ a, 1 ≤ a ∧ a ≤ 3 ∧ (19 * a) % 37 ≠ 36 ∧ (19 * (q - a)) % 37 ≠ 36 := by
      by_cases h1 : (19 * 1) % 37 ≠ 36 ∧ (19 * (q - 1)) % 37 ≠ 36
      · exact ⟨1, le_rfl, by norm_num, h1⟩
      · by_cases h2 : (19 * 2) % 37 ≠ 36 ∧ (19 * (q - 2)) % 37 ≠ 36
        · exact ⟨2, by norm_num, by norm_num, h2⟩
        · refine ⟨3, by norm_num, le_rfl, ?_, ?_⟩ <;> omega
    obtain ⟨a, ha1, ha3, hc1, hc2⟩ := key
    refine ⟨g % 19, Or.inl (by simp [initState]; exact Nat.mod_lt _ (by norm_num)),
      19 * a, Or.inr ?_, 19 * (q - a), Or.inr ?_, by omega⟩
    · simp only [initState, Set.mem_ofPred_eq, Finset.mem_range]
      exact ⟨by omega, by simp [Nat.ModEq], by omega⟩
    · simp only [initState, Set.mem_ofPred_eq, Finset.mem_range]
      exact ⟨by omega, by simp [Nat.ModEq], by omega⟩
  · intro z hz; simp at hz
  · have := rich_window_tag_inf (m := 37) (q := 19) (by norm_num) (by norm_num) (Finset.range 36) 0 19
      {1} (19 * 37) (by
        intro k hk
        simp only [Finset.mem_singleton] at hk
        subst hk
        norm_num)
    exact richI_okR_of_tag (by norm_num) (fun a ha => by simp at ha; omega)
      (by simp) this
  · exact superlog_window 19 (19 * 37) (by norm_num)
  · intro a ha; simp at ha; omega
  · intro v hv
    simp only [initState, Set.mem_ofPred_eq] at hv
    exact hv.2.2
  · intro k hk; simp [initState] at hk
  · intro k hk; simp [initState] at hk
  · intro _
    refine ⟨36, by simp, ?_, ?_⟩
    · intro e he
      simp only [initState, Finset.mem_range] at he
      intro h
      unfold Nat.ModEq at h
      omega
    · intro x hx hxA
      left
      simp only [Finset.mem_range, not_lt] at hxA
      omega
  · intro h; exact absurd h (by norm_num)

end Architecture

end GrekosTypicalOrder
