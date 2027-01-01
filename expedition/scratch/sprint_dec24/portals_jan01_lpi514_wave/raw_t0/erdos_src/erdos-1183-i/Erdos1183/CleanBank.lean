import Erdos1183.CleanSlice
import Erdos1183.CleanDraw

/-!
A finite bank of independent Bernoulli entries. Slots may belong to
different epochs, prefixes or independent copies of a current gate.
Projection to a coarser key is used only to separate different classes.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {K : Type*} {ι : Type*}

abbrev Bank (ι : Type*) := ι → Set.Icc (0:ℝ) 1

theorem ask_reads (k : ι) (b : Bool) :
    Reads (κ := fun _ : ι => Bool) {k} (fun x => x ∈ ask k b) := by
  intro x y h
  change (x k = b) = (y k = b)
  rw [h k (mem_singleton_self _)]

namespace Bank

variable [Fintype ι] [DecidableEq ι] (p : Bank ι)

def trial (k : ι) := coin (p k).1 (p k).2

def law := product p.trial

theorem asks (k : ι) (b : Bool) :
    p.law.P (ask k b) = if b then (p k).1 else 1-(p k).1 := by
  let f := fun x : Bool => if x = b then (1 : ℝ) else 0
  have h : ind (ask k b) = fun x => f (x k) := by
    funext x
    by_cases he : x k = b <;> simp [ind,cut,ask,f,he]
  rw [law,P,h,E_eval,trial,coin_E]
  cases b <;> simp [f]

theorem asks_min {r : ℝ} {k : ι} (hr : r ≤ (p k).1) (hp : (p k).1 ≤ 1/2) (b : Bool) :
    r ≤ p.law.P (ask k b) := by
  rw [p.asks]
  split <;> linarith only [hr,hp]

end Bank

/-- The slots assigned to distinct coarse keys are disjoint. -/
def Projects (key : Fin s → K) (slots : Fin s → Finset ι) :=
  ∀ i j, key i ≠ key j → Disjoint (slots i) (slots j)

theorem projects_of_maps (key : Fin s → K) (slots : Fin s → Finset ι)
    (π : ι → K) (h : ∀ i, ∀ k ∈ slots i, π k = key i) : Projects key slots := by
  intro i j he
  exact disjoint_left.mpr fun k hi hj => he ((h i k hi).symm.trans (h j k hj))

variable [DecidableEq K] [DecidableEq ι]

def grouped (key : Fin s → K) (slots : Fin s → Finset ι) (k : K) :=
  (bucket univ key k).biUnion slots

theorem in_group (key : Fin s → K) (slots : Fin s → Finset ι) (i : Fin s) :
    slots i ⊆ grouped key slots (key i) :=
  fun _ hi => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hi⟩

theorem Projects.groups {key : Fin s → K} {slots : Fin s → Finset ι}
    (h : Projects key slots) (I : Finset K) : Separate I (grouped key slots) := by
  intro u _ v _ huv
  apply disjoint_left.mpr
  intro k hu hv
  obtain ⟨i,hi,hki⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp hv
  have hne : key i ≠ key j := by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2]; exact huv
  exact disjoint_left.mp (h i j hne) hki hkj

/-- The stale list can be enlarged at will. It charges sites, not classes. -/
def openSlots (slots : Fin s → Finset ι) (stale : Sites s) :=
  (univ \ stale).biUnion slots

def Avoids (slots : Fin s → Finset ι) (stale : Sites s) (old : Finset ι) :=
  ∀ i ∉ stale, Disjoint old (slots i)

theorem Avoids.fresh {slots : Fin s → Finset ι} {stale : Sites s} {old : Finset ι}
    (h : Avoids slots stale old) : Disjoint old (openSlots slots stale) := by
  apply disjoint_left.mpr
  intro k hk hnew
  obtain ⟨i,hi,hki⟩ := mem_biUnion.mp hnew
  exact disjoint_left.mp (h i (mem_sdiff.mp hi).2) hk hki

theorem openSlots.mem {slots : Fin s → Finset ι} {stale : Sites s} {i : Fin s}
    (hi : i ∉ stale) : slots i ⊆ openSlots slots stale :=
  fun _ hk => mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,hk⟩

end
end Erdos1183.Near
