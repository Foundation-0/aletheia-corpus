import Erdos1183.TerminalSharedQuote

/-! Reassemble disjoint tests before using a probability bound.
No conditional independence of successful tests is assumed. -/
namespace Erdos1183.World.Barrier
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Tree.Compare.Clock Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {α β γ : Type*} {K : ℕ → β} {F : ℕ → γ} {Y Z : Finset ℕ}
  {L : List α} {a : α} {s f g : α → Finset ℕ}

def allSites (f : α → Finset ℕ) : List α → Finset ℕ
  | [] => ∅
  | a :: L => f a ∪ allSites f L

theorem all_subset (h : ∀ a ∈ L, f a ⊆ Y) : allSites f L ⊆ Y := by
  induction L with
  | nil => exact empty_subset _
  | cons a L ih =>
    rw [allSites]
    exact union_subset (h _ (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem all_mono (h : ∀ a, f a ⊆ g a) : allSites f L ⊆ allSites g L := by
  induction L with
  | nil => exact empty_subset _
  | cons a L ih => exact union_subset_union (h a) ih

theorem apart_next (h : ∀ b ∈ L, Apart K (s a) (s b))
    (hs : ∀ a, f a ⊆ s a) : Apart K (f a) (allSites f L) := by
  induction L with
  | nil => intro x _ y hy;exact False.elim (notMem_empty _ hy)
  | cons b L ih =>
    intro x hx y hy
    rcases mem_union.mp hy with hb|hl
    · exact h _ (List.mem_cons_self ..) _ (hs _ hx) _ (hs _ hb)
    exact ih (fun c hc => h _ (List.mem_cons_of_mem _ hc)) _ hx _ hl

theorem join_unique (h : Apart K Y Z) (hk : ∀ x y, F x = F y → K x = K y)
    (hy : Set.InjOn F ↑Y) (hz : Set.InjOn F ↑Z) : Set.InjOn F ↑(Y ∪ Z) := by
  intro x hx y hu he
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hu with hu|hu
  · exact hy hx hu he
  · exact False.elim (h _ hx _ hu (hk _ _ he))
  · exact False.elim (h _ hu _ hx (hk _ _ he).symm)
  exact hz hx hu he

theorem apart_disjoint (h : Apart K Y Z) : Disjoint Y Z :=
  disjoint_left.mpr fun x hx hz => h _ hx _ hz rfl

theorem all_unique (h : L.Pairwise (fun a b => Apart K (s a) (s b)))
    (hs : ∀ a, f a ⊆ s a) (hk : ∀ x y, F x = F y → K x = K y)
    (hu : ∀ a, Set.InjOn F ↑(f a)) : Set.InjOn F ↑(allSites f L) := by
  induction L with
  | nil => simp [allSites]
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    exact join_unique (apart_next ha hs) hk (hu a) (ih hl)

end
end Erdos1183.World.Barrier
