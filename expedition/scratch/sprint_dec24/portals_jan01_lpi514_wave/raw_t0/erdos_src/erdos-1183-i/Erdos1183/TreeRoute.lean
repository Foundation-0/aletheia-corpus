import Erdos1183.TreeFrame

/-! Finiteness of the entire reachable set. Histories do not require
a separate combinatorial charge or a separate union bound. -/

namespace Erdos1183.Tree
open Finset Address
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]

namespace Stage

def nodes (α : Type) [DecidableEq α] [Fintype α] (N : ℕ) :=
  ((range (N+1)) ×ˢ (univ : Finset (Finset α)) ×ˢ (univ : Finset (Finset α))).image
    fun z => Node.mk z.1 z.2.1 z.2.2

def candidates (α : Type) [DecidableEq α] [Fintype α] (N : ℕ) :=
  ((nodes α N) ×ˢ (range (N+1)).powerset ×ˢ (nodes α N).powerset ×ˢ range (N+2)).image
    fun z => Stage.mk z.1 z.2.1 z.2.2.1 z.2.2.2

variable {N : ℕ} {P : Node α} {v : Stage α}

omit [PartialOrder α] in
theorem listed (h : P.base ≤ N) : P ∈ nodes α N :=
  mem_image.mpr ⟨(P.base,P.carry,P.active),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h),mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,rfl⟩

omit [PartialOrder α] in
theorem finite (hp : v.P ∈ nodes α N) (ho : v.old ⊆ range (N+1))
    (hh : v.history ⊆ nodes α N) (hd : v.fuel ≤ N+1) : v ∈ candidates α N :=
  mem_image.mpr ⟨(v.P,v.old,v.history,v.fuel),mem_product.mpr
    ⟨hp,mem_product.mpr ⟨mem_powerset.mpr ho,mem_product.mpr
      ⟨mem_powerset.mpr hh,mem_range.mpr (Nat.lt_succ_of_le hd)⟩⟩⟩,rfl⟩

end Stage

namespace Board
variable {R : Board α β κ Ω ι} {v : Stage α}

namespace Reached
variable (hv : R.Reached v)
include hv

theorem base : v.P.base ≤ R.N := by have := hv.feasible.fits;omega

theorem shifts : v.P.shifts R.wt ⊆ range (R.N+1) := by
  intro s hs
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hs
  have := (hv.feasible V hV ∅ (trace_empty _)).1
  unfold Node.start at this
  exact mem_range.mpr (by omega)

theorem inherited : v.old ⊆ range (R.N+1) := by
  cases hv with
  | start => exact empty_subset _
  | down h _ _ _ _ => exact h.shifts

theorem budget : v.fuel ≤ R.N+1 := by
  induction hv with
  | start => exact le_rfl
  | down _ _ _ _ _ ih => exact (Nat.sub_le _ _).trans ih

theorem past {P : Node α} (hp : P ∈ v.history) :
    ∃ u, R.Reached u ∧ ¬R.Closed u ∧ u.P = P ∧ v.P.length R.wt < P.length R.wt := by
  induction hv with
  | start => exact False.elim (notMem_empty _ hp)
  | @down u hu hc s _ _ T ht _ ih =>
    have h₁ : (u.child R.wt T).P.length R.wt < u.P.length R.wt :=
      (mem_sizes.mp (Address.size s ht u.old)).1
    rcases mem_insert.mp hp with he|he
    · exact ⟨u,hu,hc,he.symm,he.symm ▸ h₁⟩
    obtain ⟨y,hy,hc',hy',h₂⟩ := ih he
    exact ⟨y,hy,hc',hy',h₁.trans h₂⟩

theorem history : v.history ⊆ Stage.nodes α R.N := by
  intro P hp
  obtain ⟨u,hu,_,rfl,_⟩ := hv.past hp
  exact Stage.listed hu.base

theorem finite : v ∈ Stage.candidates α R.N :=
  Stage.finite (Stage.listed hv.base) hv.inherited hv.history hv.budget

end Reached

variable (R)

abbrev Vertex := {v : Stage α // R.Reached v}

noncomputable instance vertices : Fintype R.Vertex :=
  Fintype.ofInjective (fun v : R.Vertex => (⟨v.val,v.property.finite⟩ : ↥(Stage.candidates α R.N)))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(Stage.candidates α R.N) => z.val) h))

def root : R.Vertex := ⟨R.origin,Reached.start⟩

end Board
end Erdos1183.Tree


