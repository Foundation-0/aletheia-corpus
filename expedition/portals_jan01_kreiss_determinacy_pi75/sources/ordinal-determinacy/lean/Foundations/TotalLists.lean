import Foundations.ClubMasters

/-! A single total master meets the image of every member of a
ground countable list. Elementarity gives the dense set of such
conditions in the ground. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open Persist
variable {p q a L n : Z}

def row (P R L n : Z) := P.sep (fun t => ∃ y ∈ P, relates R t y ∧ pair n y ∈ L)

theorem row_open (b : Forcing.Base D P R) (hl : L ∈ D) (dense : ListDense P R L)
    (hn : n ∈ omegaZ) : row P R L n ∈ openSets D P R := by
  apply openSets_iff.mpr
  have c : Expressible (fun _ (w : Option (Fin 4) → Z) =>
    ∃ y ∈ w (some 0), pair (w none) y ∈ w (some 1) ∧ pair (w (some 2)) y ∈ w (some 3)) := by
    firstOrder
  refine ⟨c.sep b.model b.order.conditions ![P,R,n,L] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order
    exact b.model.trans _ b.model.omega_mem hn; exact hl),fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,l,g⟩ := dense _ hn _ hx
    exact ⟨_,mem_sep.mpr ⟨hy,_,hy,b.reflexive hy,g⟩,l⟩
  · intro x hx y hy r
    obtain ⟨_,z,hz,k,t⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨hy,z,hz,b.chain r k,t⟩

theorem master_decides (b : Forcing.Base D P R) (j : Image D) (hl : L ∈ D) (dense : ListDense P R L)
    (m : Master D P R j q) : MeetsList (j.map P) (j.map R) (j.map L) q := by
  intro n hn
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  obtain ⟨r,hr,u⟩ := m.2 _ (row_open b hl dense (natZ_in_omega i))
  obtain ⟨_,y,hy,k,t⟩ := mem_sep.mp hr
  have l := j.elem.entry b.model.trans j.trans b.order.order k
  have e := j.elem.entry b.model.trans j.trans hl t
  rw [j.nat] at e
  have w : Expressible (fun _ (v : Fin 2 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ z ∈ v 0, pair x y ∈ v 1 → pair y z ∈ v 1 → pair x z ∈ v 1) := by
    firstOrder
  have h := (w.transfer j.elem b.model.trans j.trans ![P,R] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order)).mp
    (fun _ _ _ _ _ _ => b.chain)
  have v := (j.elem.mem (b.point hy) b.order.conditions).mp hy
  exact ⟨_,v,h _ m.1 _ ((j.elem.mem (b.point (b.left k)) b.order.conditions).mp (b.left k)) _ v u l,e⟩

theorem Proper.distributes (a : Proper D P R) (d : ModelsZFC D) (b : Forcing.Base D P R)
    (lim : IsSuccLimit δ) (small : P.rank < δ) (s : OrdinaryTower D δ) (k : s.Index)
    (hl : L ∈ D) (dense : ListDense P R L) (hp : p ∈ P) :
    ∃ q ∈ P, relates R q p ∧ MeetsList P R L q := by
  let j := s.images k
  obtain ⟨q,hq,r⟩ := a.master d b lim small s k hp
  have u := master_decides b j hl dense hq
  have c : Expressible (fun _ (v : Fin 5 → Z) =>
      ∃ z ∈ v 0, pair z (v 1) ∈ v 2 ∧
        ∀ n ∈ v 3, ∃ y ∈ v 0, pair z y ∈ v 2 ∧ pair n y ∈ v 4) := by firstOrder
  apply (c.transfer j.elem d.1.trans j.trans ![P,p,R,omegaZ,L] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.point hp; exact b.order.order
    exact d.1.omega_mem; exact hl)).mpr
  refine ⟨q,hq.1,r,?_⟩
  change ∀ n ∈ j.map omegaZ, ∃ y ∈ j.map P, pair q y ∈ j.map R ∧ pair n y ∈ j.map L
  rwa [j.omega]

end
end UniversalDet.Foundations.Sealing
