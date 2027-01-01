import Erdos1183.TerminalIncompatible

/-! Expose the entire family of horizontal subset sums in an ideal
support, and connect horizontal tests to the finite LOCAL theorem. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [DecidableEq α] {wt : α → ℕ}
variable {S : Finset ℕ} {a d s r K M C A m L Q h p g T : ℕ}
variable {H X Y : Finset α}

def starts (wt : α → ℕ) (a : ℕ) (Y : Finset α) : Finset ℕ :=
  Y.powerset.image fun X => a + weight wt X

omit [DecidableEq α] in
@[simp] theorem mem_starts {z : ℕ} :
    z ∈ starts wt a Y ↔ ∃ X ⊆ Y, a+weight wt X = z := by
  simp [starts]

variable [PartialOrder α] [Fintype α]

theorem expose_rows (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (hf : Flat wt d H) (hh : s ≤ H.card) (ha : Anti Y) (hp : Apart H Y) :
    ∃ a, ∀ z ∈ starts wt a Y, row z d s ⊆ S := by
  let P := H ∪ Y
  have hv : Valid (∅ : Finset α) univ := by
    refine ⟨?_,fun _ _ _ _ => mem_univ _,empty_subset _⟩
    intro x y _ hy
    exact (notMem_empty y hy).elim
  have hanti : Anti P := hp.anti hf.anti ha
  have hsub : P ⊆ univ \ ∅ := by simp
  let B := floorBox ∅ P
  have hlo := (hv.free hanti hsub).lower
  have hd : Disjoint B P := free_disj hlo
  refine ⟨weight wt B,?_⟩
  intro z hz y hy
  obtain ⟨X,hx,rfl⟩ := mem_starts.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hy
  obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq (hi.trans hh)
  have hsu : X ∪ Z ⊆ P := union_subset (hx.trans subset_union_right) (hz.trans subset_union_left)
  have hm := (mem_box.mp (free_add hsub hlo hsu)).1
  have he : weight wt (B ∪ (X ∪ Z)) = weight wt B + weight wt X + i*d := by
    rw [weight_union _ (hd.mono_right hsu),weight_union _ (hp.disj.symm.mono hx hz),
      (hf.sub hz).weight_eq,hz',Nat.add_assoc]
  exact he ▸ hs _ hm

/-- The two geometric consequences needed for every exposed antichain.
K and M*K count horizontal gaps. The supplied B may be enlarged when
the geometric hypotheses hold on a larger common set of starts. -/
def HorizontalTests (wt : α → ℕ) (S : Finset ℕ) (d s r K M C A m L : ℕ) : Prop :=
  ∀ Y, Anti Y → ∀ a, (∀ z ∈ starts wt a Y, row z d s ⊆ S) →
    ∃ B, starts wt a Y ⊆ B ∧ Strip S B d s r K M C A ∧
      Bundles wt Y B K m ∧ Bundles wt Y B (M*K) L

theorem HorizontalTests.bound (ht : HorizontalTests wt S d s r K M C A m L)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (hm : 0 < m) (hC : 0 < C) (hM : M = 2*(m*(C+1)))
    (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q) (hh : Q*Q*r ≤ M*h) :
    AntichainBound wt d Q h s (incCost M m L) := by
  intro H hf hh' Y hy ha hp
  obtain ⟨a,hrows⟩ := expose_rows hs hf hh' ha hp
  obtain ⟨B,hb,hstrip,hk,hl⟩ := ht Y ha a hrows
  exact hstrip.incompatible_count hm hC hM hQ hh hk hl
    (fun X hx => hb (mem_starts.mpr ⟨X,hx,rfl⟩)) hy

/-- Exact local estimate from a blocked-rectangle test and two lengths
of the signed-bundle direction principle. A and A' are separate
progression caps, permitting a rough cap for horizontal geometry. -/
theorem horizontal_estimate {F : Finset (Finset α)} {A' : ℕ}
    (hr : Rules wt S d Q h g A T) (hheight : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*s)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (ht : HorizontalTests wt S d s r K M C A' m L)
    (hm : 0 < m) (hC : 0 < C) (hM : M = 2*(m*(C+1)))
    (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q) (hh : Q*Q*r ≤ M*h)
    (hf : ∀ I ∈ F, Rich wt d (2*s) I) :
    Estimate wt d Q A (totalCost Q g T (incCost M m L)) F :=
  local_estimate hr hheight hneed hs (ht.bound hs hm hC hM hQ hh) hf

end Erdos1183.Terminal
