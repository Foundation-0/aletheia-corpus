import Goldberg.SectionTruth

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}


theorem TableHome.finite (h : TableHome U) {f : Fin n → Z}
    (a : InModel U f) : ZFSet.range f ∈ U := by
  induction n with
  | zero =>
    have e : ZFSet.range f = ∅ := by ext; simp [mem_range]
    exact e.symm ▸ h.empty
  | succ n ih =>
    have e : ZFSet.range f = insert (f 0) (ZFSet.range (Fin.tail f)) := by
      ext x
      rw [mem_insert_iff,mem_range,mem_range]
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact .inl rfl
        exact .inr ⟨j,rfl⟩
      rintro (rfl|⟨j,rfl⟩)
      · exact ⟨0,rfl⟩
      exact ⟨j.succ,rfl⟩
    rw [e]
    exact h.extend _ (a 0) _ (ih (f := Fin.tail f) (fun i => a i.succ))

theorem TableHome.functions (h : TableHome U) (t : U.IsTransitive) (a : X ∈ U)
    (u : IsFunc (natZ n) X p) : p ∈ U := by
  obtain ⟨l,_,rfl⟩ := posZ_onto u
  unfold posZ listZ
  apply h.finite
  intro i
  apply h.pairing (h.numbers _)
  apply t _ a
  have q := List.get_mem (l.map Subtype.val) i
  obtain ⟨z,_,e⟩ := List.mem_map.mp q
  exact e ▸ z.property

theorem TableHome.ascend (h : TableHome U) (t : U.IsTransitive) (s : U ⊆ D)
    (a : X ∈ U) : Carry U D X :=
  fun _ _ b _ q => ⟨s b,fun _ _ =>
    ⟨fun j => (q _ (t _ b j)).mp j, fun v => (q _ (h.functions t a v.1)).mpr v⟩⟩

def hasHome (U : Z) :=
  ∀ x ∈ U, ∀ y ∈ U, (∃ z ∈ U, ∀ u ∈ U, u ∈ z ↔ u = x ∨ u = y) ∧
    ∃ z ∈ U, ∀ u ∈ U, u ∈ z ↔ u ∈ x ∨ u ∈ y

theorem hasHome_code : Expressible (fun U (_ : α → Z) => hasHome U) := by
  unfold hasHome
  firstOrder

theorem hasHome_zf (m : ModelsZF D) : hasHome D :=
  fun _ x _ y => ⟨⟨_,m.pair _ x _ y,fun _ _ => mem_pair⟩, ⟨_,m.un x y,fun _ _ => mem_union⟩⟩

theorem hasHome.home (h : hasHome U) (t : U.IsTransitive) (w : omegaZ ∈ U) :
    TableHome U := by
  have p (x) (a : x ∈ U) (y) (b : y ∈ U) : ({x,y} : Z) ∈ U := by
    obtain ⟨z,c,e⟩ := (h _ a _ b).1
    suffices z = ({x,y} : Z) from this ▸ c
    ext u
    rw [mem_pair]
    exact ⟨fun i => (e _ (t _ c i)).mp i,
      fun r => (e _ (r.elim (fun j => j.symm ▸ a) (fun j => j.symm ▸ b))).mpr r⟩
  have j (x) (a : x ∈ U) (y) (b : y ∈ U) : x ∪ y ∈ U := by
    obtain ⟨z,c,e⟩ := (h _ a _ b).2
    suffices z = x ∪ y from this ▸ c
    ext u
    rw [mem_union]
    exact ⟨fun i => (e _ (t _ c i)).mp i,
      fun r => (e _ (r.elim (fun i => t _ a i) (fun i => t _ b i))).mpr r⟩
  have i (n) := t _ w (natZ_in_omega n)
  refine ⟨?_,i,p,j,?_⟩
  · simpa [natZ] using i 0
  intro x a y b
  have q : insert x y = ({x,x} : Z) ∪ y := by
    ext; rw [mem_insert_iff,mem_union,mem_pair,or_self]
  exact q.symm ▸ j _ (p _ a _ a) _ b

end
end VerificationMaster.Goldberg
