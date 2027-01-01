import Continuum.CollapseBridge
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

def Says (M : Z) (φ : Form (Fin 0)) :=
  φ.sat (Berkeley.N M).carrier (Berkeley.N M).predicate Fin.elim0

theorem says_iff (m : ModelsZF M) (φ : Form (Fin 0)) :
    Says M φ ↔ Holds M (Berkeley.language.restrict φ) Fin.elim0 :=
  (Language.holds_restrict (Berkeley.describes m) φ Fin.elim0 (fun i => Fin.elim0 i)).symm

theorem via_tower (m : ModelsZFC M) (c : (M : Set Z).Countable)
    (l : UnboundedExtendibles M) (d : ExtendibleIn M κ) :
    ∃ V, FullCollapse M κ V ∧ ∀ φ, Says M φ ↔ Says V φ := by
  have u := unbounded_supercompacts m.1 l
  have sc := supercompact_of_extendible m.1 d
  obtain ⟨s,w⟩ := Concrete.tower_theorem M m c u κ sc
  have a := Berkeley.at_tower m c u Concrete.tower_theorem sc w
  obtain ⟨i⟩ := s.system.some_index c
  obtain ⟨V,k,_,e⟩ := a.common i
  have f := expanded_map (i := s.images i) (N := Berkeley.N) (Berkeley.describes m.1) (a.target i)
  refine ⟨V,k,?_⟩
  intro φ
  have h := f.2 0 φ Fin.elim0 (fun i => Fin.elim0 i)
  have z : (s.images i).map ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Z) :=
    funext fun i => Fin.elim0 i
  rw [z,a.same i,e] at h
  exact h

theorem any_collapse (m : ModelsZFC M) (c : (M : Set Z).Countable)
    (l : UnboundedExtendibles M) (d : ExtendibleIn M κ)
    (h : FullCollapse M κ V) (φ : Form (Fin 0)) : Says M φ ↔ Says V φ := by
  obtain ⟨W,w,e⟩ := via_tower m c l d
  have a := d.2.1.1
  have t (U) (u : FullCollapse M κ U) :
      Forcing.top M (levy κ) (reverse (levy κ)) ∅ (Berkeley.language.restrict φ) Fin.elim0 ↔
        Says U φ :=
    (Extender.top_test m.1 a u _ _ (fun i => Fin.elim0 i)).trans
      (says_iff (full_collapse_zf m.1 a u) φ).symm
  exact (e φ).trans ((t _ w).symm.trans (t _ h))

end
end CanonicalContinuum.Invariance
