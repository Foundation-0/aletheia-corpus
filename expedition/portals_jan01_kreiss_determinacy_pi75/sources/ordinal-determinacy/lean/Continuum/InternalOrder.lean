import Continuum.Positions
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet
local notation "P₀" => poset M I R K₀ I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G
local notation "A₀" => space V₀ K₀
local notation "L₀" => lattice M I R
local notation "F₀" => space M (prod I K₀)

local notation "T₀" => membershipIndex M I R K₀ G
local notation "Φ" => fiber A₀ L₀ T₀
local notation "Flt" => AllFilters V₀ I R
local notation "Deg" => Degree M V₀ K₀
local notation "Rev" => RevOrder M V₀

local notation "φ₀" => display M I R K₀ G
def copyOrder (M V X : Z) := filterPairs (prod X X) (Precedes M V)

namespace Data
variable (d : Setting M I R κ) (g : Generic M (poset M I R κ.toZFSet I)
  (inclusion (poset M I R κ.toZFSet I)) G)
include d g

theorem precedes_iff (u : Deg p) (v : Deg q) :
    Precedes M V₀ p q ↔
      ∀ x ∈ p, ∀ y ∈ q, ∀ j ∈ L₀, pair y j ∈ T₀ → pair x j ∈ T₀ := by
  obtain ⟨i,_,rfl⟩ := u
  obtain ⟨k,_,rfl⟩ := v
  constructor
  · intro l x hx y hy j hj h
    have a := (mem_sep.mp hx).1
    have b := (mem_sep.mp hy).1
    have r := d.lattice_iff.mp hj
    have c := d.degree_test g (in_space.mp a).1 (in_space.mp a).2 (in_space.mp b).1 (in_space.mp b).2
    exact (index_iff d g a r).mpr (c.mp (l _ hy _ hx) _ r ((index_iff d g b r).mp h))
  intro l y hy x hx
  have a := (mem_sep.mp hx).1
  have b := (mem_sep.mp hy).1
  apply (d.degree_test g (in_space.mp a).1 (in_space.mp a).2 (in_space.mp b).1 (in_space.mp b).2).mpr
  intro J j h
  exact (index_iff d g a j).mp (l _ hx _ hy _ (d.lattice_iff.mpr j) ((index_iff d g b j).mpr h))

theorem order_inside (a : X ∈ V₀) (s : ∀ p ∈ X, Deg p) : copyOrder M V₀ X ∈ V₀ := by
  have o := d.forcing d.toBoard.all.1
  have m := o.zf g
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      ∀ x ∈ v (some none), ∀ y ∈ v none, ∀ j ∈ v (some (some (some 0))),
        pair y j ∈ v (some (some (some 1))) → pair x j ∈ v (some (some (some 1)))) := by
    firstOrder
  have w : InModel V₀ ![L₀,T₀] := by
    intro i; fin_cases i; exact o.ground g d.lattice_mem; exact index_mem d g
  have t := m.product a a
  let test := fun (p q : Z) => ∀ x ∈ p, ∀ y ∈ q, ∀ j ∈ L₀, pair y j ∈ T₀ → pair x j ∈ T₀
  have eq : copyOrder M V₀ X = filterPairs (prod X X) test := by
    ext z
    by_cases k : z ∈ prod X X
    · obtain ⟨p,x,q,y,rfl⟩ := mem_prod.mp k
      rw [copyOrder,pair_filterPairs,pair_filterPairs]
      exact and_congr_right (fun _ => precedes_iff d g (s _ x) (s _ y))
    unfold copyOrder filterPairs
    exact iff_of_false (fun i => k (mem_sep.mp i).1) (fun i => k (mem_sep.mp i).1)
  rw [eq]
  obtain ⟨φ,h⟩ := e
  apply m.filter t test _ w φ
  intro p hp q hq z hz
  exact h _ m.trans (fun _ => False) _ (((w.cons (m.trans _ t hz)).cons hp).cons hq)

theorem reconstruct :
    ∃ X ∈ V₀, (∀ p, p ∈ X ↔ Position M V₀ K₀ p) ∧ copyOrder M V₀ X ∈ V₀ ∧
      ∃ e : Z → Z, graphOn I e ∈ V₀ ∧ (∀ i ∈ I, e i ∈ X) ∧
        (∀ p ∈ X, ∃! i, i ∈ I ∧ p = e i) ∧
        ∀ i ∈ I, ∀ j ∈ I, relates R i j ↔ relates (copyOrder M V₀ X) (e i) (e j) := by
  obtain ⟨X,a,h⟩ := positions_mem d g
  have img : ∀ i ∈ I, φ₀ i ∈ X := fun _ i => (h _).mpr ((display_iff d g).mpr ⟨_,i,rfl⟩)
  refine ⟨X,a,h,order_inside d g a (fun _ k => ((h _).mp k).1.1),φ₀,display_mem d g,img,?_,?_⟩
  · intro p hp
    obtain ⟨i,b,rfl⟩ := (display_iff d g).mp ((h _).mp hp)
    exact ⟨i,⟨b,rfl⟩,fun _ v => display_inj d g v.1 b v.2.symm⟩
  intro i hi j hj
  unfold relates
  rw [copyOrder,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨img _ hi,img _ hj⟩)]
  exact (display_le d g hi hj).symm

end Data
end
end CanonicalContinuum.Rebuild
