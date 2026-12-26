import Conjectures.GrekosTypicalOrder.Architecture
import Conjectures.GrekosTypicalOrder.RichInf
import Conjectures.GrekosTypicalOrder.Superlog
import Conjectures.GrekosTypicalOrder.ThinRichInfK
import Conjectures.GrekosTypicalOrder.Modular

/-!
# The stage invariant

`Inv N sl s` is the invariant of the lower-bound construction between two operations: `sl = 2`
before a mark is added, `sl = 1` between adding the mark and making the gap.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

namespace Architecture

/-- Admissibility: modulus `k` coprime to `m`, sum in class `2d`, threshold `4k^4+2`. -/
def okK (D m d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k _ _ s => 0 < k ∧ Nat.Coprime k D ∧ s ≡ 2 * d [MOD m] ∧ 4 * k ^ 4 + 2 ≤ s

/-- The stage invariant (richness for all moduli coprime to `m`). -/
def InvK (N sl : ℕ) (s : StageData) : Prop :=
  ∃ (D m d lo : ℕ) (f : ℕ → ℕ → ℕ) (Ex : Finset ℕ),
    0 < m ∧ 0 < D ∧ m ∣ D ∧ 8 * (s.cnt + sl) < m ∧
    (∀ e ∈ s.E, e ≤ s.M) ∧ (∀ k < s.cnt, s.mark k ∈ s.E) ∧
    (∀ r, ∃ e ∈ s.E, e ≡ r [MOD m]) ∧ (∀ k < s.cnt, ¬ s.mark k ≡ d [MOD m]) ∧
    (∀ v ∈ s.tail, s.M < v ∧ v ≡ d [MOD m]) ∧
    (∀ k < s.cnt, UniqueAt ((s.E : Set ℕ) ∪ s.tail) (s.mark k)) ∧
    (∀ g, N ≤ g → g ∈ 3 • ((s.E : Set ℕ) ∪ s.tail)) ∧
    RichI s.tail (okK D m d) lo Ex f ∧ (∀ k, 0 < k → Superlog (f k))

theorem InvK.mark_le {N sl : ℕ} {s : StageData} (h : InvK N sl s) :
    ∀ k < s.cnt, s.mark k ≤ s.M := by
  obtain ⟨D, m, d, lo, f, Ex, _, _, _, _, hEM, hmE, _⟩ := h
  exact fun k hk => hEM _ (hmE k hk)

/-- The initial stage: `E = {0, …, 18}`, no marks, tail the multiples of `19` above `18`. -/
def initStateK : StageData :=
  ⟨18, Finset.range 19, 0, fun _ => 0, {x | 19 ≤ x ∧ x ≡ 0 [MOD 19]}⟩

theorem InvK_init (N : ℕ) : InvK N 2 initStateK := by
  refine ⟨19, 19, 0, 2 * 19, fun k s => ((s + 1) / 2 - 19) / (19 * k), ∅, by norm_num, by norm_num, dvd_rfl,
    by simp [initStateK], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [initStateK] at he ⊢; omega
  · intro k hk; simp [initStateK] at hk
  · intro r
    exact ⟨r % 19, by simp [initStateK]; exact Nat.mod_lt _ (by norm_num), Nat.mod_modEq r 19⟩
  · intro k hk; simp [initStateK] at hk
  · intro v hv
    simp only [initStateK, Set.mem_ofPred_eq] at hv ⊢
    exact ⟨by omega, hv.2⟩
  · intro k hk; simp [initStateK] at hk
  · intro g hg
    refine mem_three.2 ?_
    by_cases h : g < 19
    · exact ⟨g, Or.inl (by simp [initStateK]; omega), 0, Or.inl (by simp [initStateK]),
        0, Or.inl (by simp [initStateK]), by omega⟩
    · refine ⟨g % 19, Or.inl (by simp [initStateK]; exact Nat.mod_lt _ (by norm_num)),
        19 * (g / 19), Or.inr ?_, 0, Or.inl (by simp [initStateK]), by omega⟩
      simp only [initStateK, Set.mem_ofPred_eq]
      exact ⟨by omega, by simp [Nat.ModEq]⟩
  · intro k i hi j hj s hs hnE hok hmod
    obtain ⟨hk0, hkc, hs2, _⟩ := hok
    have := rich_window_inf (m := 19) (by norm_num) 0 19 {k} (19 * k) (by
      intro k' hk'
      simp only [Finset.mem_singleton] at hk'
      subst hk'
      exact ⟨hk0, hkc.symm, le_rfl⟩)
    exact this k i hi j hj s hs hnE ⟨Finset.mem_singleton_self _, hs2⟩ hmod
  · intro k hk
    exact superlog_window 19 (19 * k) (by omega)

end Architecture

end GrekosTypicalOrder
