import Erdos1183.WorldLedger
import Erdos1183.WorldJump

/-! One cutoff suffices throughout an entire active batch. Even an
empty batch can use the latest cutoff. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}

structure ReadyAt (P : World) (L : Finset ℕ) (e n : ℕ) : Prop where
  before : e ≤ n
  active : ∀ i ∈ L, P.B < i
  revealed : ∀ i ∈ L, e ≤ reveal P.B i
  early : P.day (n+1) ≤ horizon (assign (P.day e))+1

namespace Batch
variable (v : P.Batch (P.day n) S L)
include v

theorem readyAt (h : ∀ i ∈ L, P.B < i) : ∃ e, P.ReadyAt L e n := by
  rcases L.eq_empty_or_nonempty with rfl|hh
  · exact ⟨n,le_rfl,h,by simp,((P.begin_day (n+1)).trans
      (horizon_ge (assign (P.day n)))).trans (Nat.le_succ _)⟩
  let i := L.min' hh
  have hi : i ∈ L := min'_mem _ _
  have hl := signs_later (n := n) (h _ hi) (v.opened _ hi)
  exact ⟨reveal P.B i,(P.day_mono.le_iff_le).mp hl,h,fun j hj =>
      reveal_mono _ (min'_le _ _ hj),
    (v.live i hi).trans (Nat.succ_le_succ (Remote.horizon_increasing (assigned_here _ _).le))⟩

theorem coverage (h : P.ReadyAt L e n) (hv : P.day n ≤ V) :
    Pins.Covers P L (P.beginSign e) (P.day e) (P.beginSign (n+1)) (P.day n) V := by
  have ho (i : ℕ) (hi : i ∈ L) := active_day (n := n) (h.active _ hi) (v.opened _ hi)
  exact ⟨h.active,fun i hi => (starts (h.active _ hi)).mpr (h.revealed _ hi),
    fun i hi => before_sign (h.active _ hi) (v.opened _ hi),
    fun i hi => (P.day_mono.monotone (h.revealed _ hi)).trans (P.ahead _ (h.active _ hi)),
    fun i hi => assign_mono (ho i hi),ho,hv⟩

theorem initial_coverage (h : P.ReadyAt L e n) :
    Pins.Covers P (Lid.newBands L (P.day n)) (P.beginSign e) (P.day e)
      (P.beginSign (n+1)) (P.day n) (P.day n) := by
  have g := v.coverage h le_rfl
  have hsub : Lid.newBands L (P.day n) ⊆ L := filter_subset _ _
  exact ⟨fun i hi => g.high i (hsub hi),fun i hi => g.lower i (hsub hi),
    fun i hi => g.upper i (hsub hi),fun i hi => g.first i (hsub hi),
    fun i hi => g.signs i (hsub hi),fun i hi => g.edits i (hsub hi),le_rfl⟩

theorem pass_day (h : ∀ i ∈ L, P.B < i) (hs : Solvent P.B)
    (hf : ∀ i > P.B, P.FeesAt i)
    (hl : ∀ x, 0 < μ.mass x → (R x).Legal P S)
    (ha : (P.task (P.day n) S L R).admitted μ)
    (hm : P.Ledger S (n+1) (P.beginSign (n+1)) (P.day n) (P.day (n+1)) R μ) :
    ∃ η, (P.task (P.day n) S L R).done μ η := by
  obtain ⟨e,he⟩ := v.readyAt h
  obtain ⟨m⟩ := hm e (Nat.lt_succ_iff.mpr he.before)
  exact v.pass hf hl ha (m.prior (v.coverage he (P.day_mono (Nat.lt_succ_self n)).le)
    (Fees.total_nn ..) ((hs _ (P.day_pos e)).2.light he.early))

end Batch
end World
end
end Erdos1183
