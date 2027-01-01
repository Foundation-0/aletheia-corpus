import Erdos1183.TerminalSetup

/-! Bounds on all bins that do not require an angular payment.
A single saved count pays even after indexing by a boundary item. -/

namespace Erdos1183.Terminal.Run.Setup
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {σ : Scope} {R : Plan} {S D : Finset ℕ}
variable {v : RunRow} {F B Y : Finset α} {E : Finset (Finset α)}
variable {a b d : ℕ}
variable (h : Setup R σ wt S E F B Y D v)

include h

theorem budget (hg : R.Good σ U) :
    Budget U v.gaps R.height R.rare R.event R.margin := by
  have hh := h.main.2.2
  exact ⟨hg.budget.pos,hg.budget.nonzero,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.succ_le_succ hh) (Nat.succ_le_succ hh)))).trans hg.budget.reserve,
    hg.budget.error,hg.budget.gain⟩

theorem crude : E.card ≤ R.base*max (weight wt Y) σ.L*2^(R.extra σ) := by
  have hc := h.data.crude
  rw [Nat.add_assoc, Nat.pow_add,← Nat.mul_assoc] at hc
  exact hc.trans (Nat.mul_le_mul_right _ h.count)

theorem small (hg : R.Good σ U) (hn : weight wt Y ≤ σ.L) : E.card ≤ R.err := by
  have hh := h.crude
  rw [max_eq_right hn] at hh
  exact hh.trans hg.small

theorem large (hn : σ.L ≤ weight wt Y) :
    (Tree.traces Y).card*2^v.gaps ≤ R.base*weight wt Y := by
  have hh := h.count
  rwa [max_eq_left hn] at hh

theorem charge (hn : σ.L ≤ weight wt Y) {Z : Finset ℕ}
    (hz : weight wt Y+1 ≤ R.event*Z.card) :
    E.card ≤ R.charge σ*Z.card := by
  have hh := h.crude
  rw [max_eq_left hn] at hh
  calc
    _ ≤ _ := hh
    _ ≤ R.base*(R.event*Z.card)*2^(R.extra σ) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_succ_le hz))
    _ = _ := by unfold Plan.charge; ring

theorem saved (hg : R.Good σ U) (hn : σ.L ≤ weight wt Y)
    (hk : (Tree.traces Y).card ≤ R.wins (weight wt Y) v.gaps*R.rank) :
    E.card ≤ R.err := by
  have hh := h.data.crude
  rw [Nat.add_assoc] at hh
  have h1 := hk.trans (Nat.le_mul_of_pos_left _ (show 0 < 2^σ.g by positivity))
  exact hh.trans ((Nat.mul_le_mul_right _ h1).trans
    ((hg.fit _ h.main.2).saved _ hn h.span))

theorem joint (ht : R.Tests σ S key) (hn : σ.L ≤ weight wt Y) :
    Jointed S key v (stepSet D R.Q) (weight wt Y) v.gaps (R.r v.gaps) (R.m v.gaps)
      (R.wins (weight wt Y) v.gaps) R.rare R.deficit (R.threshold v.gaps) :=
  fun p q hp hq => ht.joint v h.main _ hn h.span p q (h.allowed _ hp) (h.allowed _ hq)

theorem overlap (hg : R.Good σ U) (ht : R.Tests σ S key) (hn : σ.L ≤ weight wt Y)
    (hd : R.ratio*R.d ≤ d) (hs : AllStarts S wt Y ⟨b,d,2*R.b⟩) : E.card ≤ R.err := by
  have ha := h.main.2
  have hc := ha.1.trans ha.2
  have hu : ∀ e ≤ R.cap, (e:ℤ) ≤ M :=
    fun e he => (show (e:ℤ) ≤ (R.cap:ℤ) by exact_mod_cast he).trans hg.room
  have hr := ht.overlap v h.main _ hn h.span b d hd
  have hm : v.gaps*v.step < (R.overlap+1)*d :=
    (Nat.mul_le_mul_right _ ha.2).trans_lt (hg.compare _ _ h.main.1 hd)
  have hh := hg.budget.overlap (c := R.overlap) ha.2 hc (hu _ ha.2) (hu _ hc)
    hm (hg.fit _ ha).meet ((hg.tall _ h.main.1).trans (Nat.mul_le_mul_left _ hn)) hr
  exact h.saved hg hn (h.rank.joint (by simpa using And.intro h.starts hs) hh)

theorem ordinary (hg : R.Good σ U) (ht : R.Tests σ S key) (hi : R.Inputs σ wt S)
    (hn : σ.L ≤ weight wt Y)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hno : ¬Separated (inducedWeight wt F) (stepSet D R.Q) (R.r v.gaps)) :
    E.card ≤ R.err + 3*R.base*weight wt Y := by
  have hh := h.joint ht hn
  have hf := hg.fit _ h.main.2
  have hd : R.d ≤ R.height*weight wt Y := hg.reach.trans (Nat.mul_le_mul_left _ hn)
  have hdbl : DoubleTest wt B Y (stepSet D R.Q) S (R.r v.gaps)
      (R.wins (weight wt Y) v.gaps*R.rank) := by
    apply DoubleTest.of_joint h.rank h.starts
    intro e he x hx b
    have hu := h.frame.tiny _ hx
    have ht := h.allowed _ he
    have hm := hf.union
    exact hh.switch (h.budget hg) he (hi.pos _) (hu.trans_lt (hg.tiny ht)) hf.long hd
      (by omega) (hg.ordinary ht h.main.2 hu) b
  have hcount := ordinary_run h.data hi.pos (fun _ h => h.pos) h.cap
    hf.upper hf.tight hf.spare hno h.frame.free h.frame.apart hs hdbl
  rw [Nat.add_assoc] at hcount
  apply hcount.trans
  rw [Nat.add_comm R.err]
  refine Nat.add_le_add ?_ ?_
  · have h₁ := Nat.mul_le_mul_left 3 (h.large hn)
    exact (le_of_eq (by ring)).trans (h₁.trans (le_of_eq (by ring)))
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.data.size)).trans
      (hf.saved _ hn h.span)

end
end Erdos1183.Terminal.Run.Setup
