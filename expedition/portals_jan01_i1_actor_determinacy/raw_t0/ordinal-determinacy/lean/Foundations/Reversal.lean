import Foundations.Delay
import UniversalDet.CompanionGames

/-! Neeman 6.10 from 6.7, with the exact internal quantifiers in both
universes. No upward absoluteness of a winning strategy is used. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Descriptive Search.Code Search.Code.Small
variable {W X U E : Z} {δ : Ord}

theorem follow_first {x : Play (Letter X)} {s : Strategy (Letter X)}
    (h : Follows .second (afterMove (s []) s) x) :
    Follows .first s (prepend (s []) x) := by
  intro n hn
  cases n with
  | zero => simp [prepend,prefixAt]
  | succ n =>
    rw [prefix_succ]
    exact h n (by simp [turn] at hn ⊢; omega)

theorem follow_second {x : Play (Letter X)} {s : Strategy (Letter X)}
    {a : Letter X} (h : Follows .first (afterMove a s) x) :
    Follows .second s (prepend a x) := by
  intro n hn
  cases n with
  | zero => simp [turn] at hn
  | succ n =>
    rw [prefix_succ]
    exact h n (by simp [turn] at hn ⊢; omega)

theorem reverse_hit (m : ModelsZF W) (hx : X ∈ W) (hu : U ∈ W) (a : Letter X)
    {T : tree (Letter X × Letter U)}
    (k : (worldGames W X).Can .second (Projects (delay T) (Tracks W _))) :
    (worldGames W X).Can .first (Projects T (Tracks W _)) := by
  obtain ⟨s,hs,win⟩ := k
  refine ⟨afterMove a s,afterMove_mem m hx a hs,?_⟩
  intro x h fx
  exact (project_delay m hu a x).mp (win _ (prepend_mem m hx a x h) (follow_second fx))

theorem reverse_avoid (m : ModelsZF E) (hx : X ∈ E) (hu : U ∈ E)
    {T : tree (Letter X × Letter U)}
    (k : (worldGames E X).Can .first (fun x => ¬Projects (delay T) (Tracks E _) x)) :
    (worldGames E X).Can .second (fun x => ¬Projects T (Tracks E _) x) := by
  obtain ⟨s,hs,win⟩ := k
  refine ⟨afterMove (s []) s,afterMove_mem m hx (s []) hs,?_⟩
  intro x h fx proj
  exact win _ (prepend_mem m hx (s []) x h) (follow_first fx)
    ((project_delay m hu (s []) x).mpr proj)

/-- Only the orientation of Corollary 6.7. The height need not be
extendible to prove that this implies both orientations. -/
def OneSide (W : Z) (δ : Ord) :=
  ∀ X ∈ rankIn W δ, X.Nonempty →
  ∀ γ : Ord, γ.toZFSet ∈ W → ∀ T : tree (Letter X × Letter γ.toZFSet), treeZ T ∈ W →
  ∀ E : Z, Collapsed W δ E →
    (worldGames W X).Can .second (Projects T (Tracks W _)) ∨
    (worldGames E X).Can .first (fun x => ¬ Projects T (Tracks E _) x)

theorem reversal (m : ModelsZF W) (h : OneSide W δ) : Companion.NeemanAt W δ := by
  intro X hx ne γ hγ T ht E he
  have xw := (rankIn_iff.mp hx).1
  refine ⟨h X hx ne γ hγ T ht E he,?_⟩
  rcases h X hx ne γ hγ (delay T) (delay_mem m xw hγ ht) E he with k|k
  · obtain ⟨a,ha⟩ := ne
    exact .inl (reverse_hit m xw hγ ⟨a,ha⟩ k)
  · exact .inr (reverse_avoid he.1.1 (he.2.1 xw) (he.2.1 hγ) k)

theorem neeman_iff (m : ModelsZF W) : Companion.NeemanAt W δ ↔ OneSide W δ :=
  ⟨fun h X hx ne γ hγ T ht E he => (h X hx ne γ hγ T ht E he).1,reversal m⟩

theorem neeman_of_one_side
    (h : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    NeemanAtExtendibles :=
  fun M m κ k => reversal m.1 (h M m κ k)

theorem disjunctions_of_one_side (m : ModelsZF W)
    (h : ∀ α : Ord, α.toZFSet ∈ W → ∃ δ > α, δ.toZFSet ∈ W ∧ OneSide W δ) :
    Companion.Disjunctions W := by
  intro α hα
  obtain ⟨δ,lt,hd,k⟩ := h α hα
  exact ⟨δ,lt,hd,reversal m k⟩

end
end UniversalDet.Foundations
