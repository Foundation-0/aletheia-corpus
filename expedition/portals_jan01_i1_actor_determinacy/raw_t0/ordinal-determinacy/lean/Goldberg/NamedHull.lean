import Goldberg.LeastExtra

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem named_mono (h : Named M R₀ x) (t : ∀ y, R₀ y → R₁ y) : Named M R₁ x := by
  obtain ⟨a,n,ψ,v,w,q,g⟩ := h
  exact ⟨a,n,ψ,v,w,fun i => t _ (q i),g⟩

def namable (M : Z) (R : Z → Prop) := M.sep (Named M R)

theorem namable_iff : x ∈ namable M R₀ ↔ Named M R₀ x :=
  mem_sep.trans ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem named_hull (r : M.IsTransitive) (e : b ∈ M) (z : R₀ b)
    (h : ∀ x ∈ M, Named M (fun y => R₀ y ∨ y.IsOrdinal) x) :
    Hull (namable M R₀) M := by
  refine ⟨r,sep_subset,?_⟩
  intro n ψ v a d
  let P := fun x => Holds M ψ (bindVar x v)
  have t (j) := namable_iff.mp (a j)
  have l (S : Finset Z) (u : ∀ x ∈ S, x ∈ M ∧ x.IsOrdinal)
      (w : ∃ x, Named M (fun y => R₀ y ∨ y ∈ S) x ∧ P x) :
      ∃ x ∈ namable M R₀, P x := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨_,b,h⟩ := w
      exact ⟨_,namable_iff.mpr (named_mono b fun _ j =>
        j.resolve_right (Finset.notMem_empty _)),h⟩
    | @insert y S _ ih =>
      apply ih (fun _ j => u _ (Finset.mem_insert_of_mem j))
      obtain ⟨i,o⟩ := u _ (Finset.mem_insert_self _ _)
      obtain ⟨x,b',l⟩ := w
      have p : Named M (Extra (fun x => R₀ x ∨ x ∈ S) y) x := by
        apply named_mono b'
        intro k g
        rcases g with g|g
        · exact .inl (.inl g)
        exact (Finset.mem_insert.mp g).elim Or.inr (fun q => .inl (.inr q))
      exact remove_extra (P := P) r i o e (.inl z)
        (fun _ j => named_instance ψ (fun i => named_mono (t i) (fun _ h => .inl h)) j) p l
  obtain ⟨x,j,y⟩ := d
  obtain ⟨_,k,χ,f,g,p,q⟩ := h _ j
  let S := (Finset.univ.image f).filter ZFSet.IsOrdinal
  apply l S
  · intro w i
    obtain ⟨b,c⟩ := Finset.mem_filter.mp i
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp b
    exact ⟨g _,c⟩
  refine ⟨x,⟨j,k,χ,f,g,?_,q⟩,y⟩
  intro i
  exact (p i).imp_right fun o => Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩,o⟩

end
end VerificationMaster.Goldberg
