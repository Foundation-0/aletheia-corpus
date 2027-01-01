import Goldberg.RootFix

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem Origin.condense {f : Z → Z} (o : Origin φ M X z T I H) (s : X.IsTransitive)
    (ps : Passage N M f) (r : OntoPart N A f) (a : X ⊆ A) (b : X ∈ A)
    (e : T ∈ A) (i : I ∈ A) (k : H ∈ A) :
    N = M ∧ ∀ x, anchors X z T I H x → f x = x := by
  obtain ⟨x,l⟩ := ps.down_same_seed r s a b
  have u := ps.fills r s a o.input
  obtain ⟨t,t',t''⟩ := (r _).mp e
  obtain ⟨j,j',j''⟩ := (r _).mp i
  obtain ⟨g,g',g''⟩ := (r _).mp k
  have w : Origin φ N X z t j g := ps.origin_down x u.1 t' j' g'
    (by rw [l,u.2,t'',j'',g'']; exact o)
  obtain ⟨rfl,rfl,rfl,y⟩ := w.identical o
  refine ⟨y,?_⟩
  intro q d
  rcases d with d|rfl|rfl|rfl|rfl|rfl
  · exact (ps.fills r s a d).2
  · exact l
  · exact u.2
  · exact t''
  · exact j''
  exact g''

theorem Passage.fix_named {f : Z → Z} (ps : Passage M M f)
    (h : ∀ x, R₀ x → f x = x) (u : Named M R₀ y) : f y = y := by
  obtain ⟨i,n,ψ,v,g,r,w⟩ := u
  have l := (ps.truth ψ (Limit.in_bind i g)).mp ((w _ i).mpr rfl)
  rw [←bind_apply,show f ∘ v = v from funext fun j => h _ (r j)] at l
  exact (w _ (ps.elem.maps i)).mp l

theorem Origin.named_old (o : Origin φ M X z T I H) (m : ModelsZF D) (w : M ∈ D) :
    namable M (anchors X z T I H) ∈ D := by
  have a := m.trans _ w o.seed
  have b := m.trans _ a o.input
  have i := m.trans _ w o.time
  have c := m.trans _ w o.book
  have t := m.trans _ i o.top
  apply namable_old m w (m.adjoin c (m.adjoin i (m.adjoin t (m.adjoin b (m.adjoin a a)))))
  intro x
  simp only [anchors,mem_insert_iff]
  tauto

theorem Origin.all_named (o : Origin φ M X z T I H) (m : ModelsZF D) (w : M ∈ D)
    (s : X.IsTransitive) (a : x ∈ M) : Named M (anchors X z T I H) x := by
  let A := namable M (anchors X z T I H)
  obtain ⟨N,_,F,_,p,r⟩ := subcollapse m (o.named_old m w) (o.name_hull s)
  have e (y) (i : y ∈ M) (k : anchors X z T I H y) : y ∈ A :=
    namable_iff.mpr (Support.Names.atom i k)
  obtain ⟨rfl,h⟩ := o.condense s p r (fun _ j => e _ (o.trans _ o.seed j) (.inl j))
    (e _ o.seed (.inr (.inl rfl))) (e _ (o.display o.top) (.inr (.inr (.inr (.inl rfl)))))
    (e _ o.time (.inr (.inr (.inr (.inr (.inl rfl))))))
    (e _ o.book (.inr (.inr (.inr (.inr (.inr rfl))))))
  have k := (r _).mpr ⟨_,a,rfl⟩
  have v := p.fix_named h (namable_iff.mp k)
  have d := p.inject (namable_iff.mp k).1 a v
  exact d ▸ namable_iff.mp k

end
end VerificationMaster.Goldberg
