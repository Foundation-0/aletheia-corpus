import Continuum.Families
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

def degree (M V K x : Z) :=
  (space V K).sep fun y => Below M V x y ∧ Below M V y x

def Degree (M V K p : Z) := ∃ x ∈ space V K, p = degree M V K x

def RevOrder (M V p q : Z) := ∀ x ∈ p, ∀ y ∈ q, Below M V y x

theorem degree_self (a : x ∈ space V K) : x ∈ degree M V K x :=
  mem_sep.mpr ⟨a,(Generates.refl M x).below V,(Generates.refl M x).below V⟩

theorem rev_iff (a : x ∈ space V K) (b : y ∈ space V K) :
    RevOrder M V (degree M V K x) (degree M V K y) ↔ Below M V y x := by
  refine ⟨fun w => w _ (degree_self a) _ (degree_self b),?_⟩
  intro w i hi j hj
  exact (mem_sep.mp hj).2.2.trans (w.trans (mem_sep.mp hi).2.1)

def Corresponds (M I R K G W x : Z) :=
  x ∈ space (extension M G) K ∧
    ∀ J, Region M I R J → (x ∈ intermediateModel M I R K J G ↔ J ∈ W)


local notation "T₀" => membershipIndex M I R K₀ G
local notation "Φ" => fiber A₀ L₀ T₀
local notation "Flt" => AllFilters V₀ I R
local notation "Deg" => Degree M V₀ K₀
local notation "Rev" => RevOrder M V₀

namespace Data
variable (d : Setting M I R κ) (g : Generic M (poset M I R κ.toZFSet I)
  (inclusion (poset M I R κ.toZFSet I)) G)
include d g

theorem fiber_iff : x ∈ Φ W ↔ Corresponds M I R K₀ G W x := by
  rw [fiber,mem_sep,Corresponds]
  apply and_congr_right
  intro h
  constructor
  · intro p j u
    exact (index_iff d g h u).symm.trans (p _ (d.lattice_iff.mpr u))
  intro p j u
  have l := d.lattice_iff.mp u
  exact (index_iff d g h l).trans (p j l)

theorem degree_eq (a : Corresponds M I R K₀ G W x) : degree M V₀ K₀ x = Φ W := by
  ext y
  rw [degree,mem_sep,fiber_iff d g,Corresponds]
  apply and_congr_right
  intro b
  obtain ⟨sx,hx⟩ := in_space.mp a.1
  obtain ⟨sy,hy⟩ := in_space.mp b
  rw [d.degree_test g sx hx sy hy,d.degree_test g sy hy sx hx]
  constructor
  · rintro ⟨p,q⟩ J j
    exact ⟨fun w => (a.2 _ j).mp (p _ j w),fun w => q _ j ((a.2 _ j).mpr w)⟩
  intro f
  exact ⟨fun _ j w => (a.2 _ j).mpr ((f _ j).mp w),fun _ j w => (f _ j).mpr ((a.2 _ j).mp w)⟩

theorem realize (w : Flt W) : ∃ x, Corresponds M I R K₀ G W x := by
  obtain ⟨_,_,_,a,_⟩ := d.degrees g
  obtain ⟨v,s,k⟩ := a _ w
  exact ⟨_,in_space.mpr ⟨s,v⟩,fun _ j => k _ ((d.same_regions g).mpr j)⟩

theorem on_fibers (w : Flt W) (u : Flt U) : Rev (Φ W) (Φ U) ↔ W ⊆ U := by
  obtain ⟨x,h⟩ := realize d g w
  obtain ⟨y,k⟩ := realize d g u
  obtain ⟨a,b⟩ := in_space.mp h.1
  obtain ⟨s,t⟩ := in_space.mp k.1
  rw [← degree_eq d g h,← degree_eq d g k,rev_iff h.1 k.1,d.degree_test g s t a b]
  constructor
  · intro z J j
    have c := d.lattice_iff.mp (((d.same_filters g).mp w).2.1 j)
    exact (k.2 _ c).mp (z _ c ((h.2 _ c).mpr j))
  exact fun l _ j v => (k.2 _ j).mpr (l ((h.2 _ j).mp v))

theorem transport : Transport V₀ Flt Deg inclusionLE Rev Φ := by
  have o := d.forcing d.toBoard.all.1
  have m := o.zf g
  have s := o.ground g
  have a : A₀ ∈ V₀ := m.power _ (s d.levels)
  have t := index_mem d g
  have n := order_data d g
  refine ⟨?_,?_,fun _ w _ u => on_fibers d g w u,?_,?_⟩
  · intro W w
    obtain ⟨x,h⟩ := realize d g w
    exact ⟨x,h.1,(degree_eq d g h).symm⟩
  · rintro p ⟨x,c,rfl⟩
    obtain ⟨b,k⟩ := in_space.mp c
    obtain ⟨W,h,f,l⟩ := d.support_ground g d.levels b k
    exact ⟨W,(d.same_filters g).mpr ⟨h,f⟩,degree_eq d g ⟨c,l⟩⟩
  · exact fun _ v _ => fiber_image m a (s d.lattice_mem) t v
  intro Y v _
  obtain ⟨X,w,l⟩ := fiber_inverse m a (s d.lattice_mem) t n.filters_mem v
  exact ⟨X,w,fun _ => (l _).trans (and_congr_left (fun _ => n.filters_iff))⟩

theorem degree_set : ∃ X ∈ V₀, ∀ p, p ∈ X ↔ Deg p := by
  have e := transport d g
  have n := order_data d g
  obtain ⟨X,w,h⟩ := e.images _ n.filters_mem (fun _ v => n.filters_iff.mp v)
  refine ⟨X,w,?_⟩
  intro p
  rw [h]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact e.points _ (n.filters_iff.mp h)
  intro v
  obtain ⟨x,a,b⟩ := e.onto _ v
  exact ⟨x,n.filters_iff.mpr a,b⟩

end Data
end
end CanonicalContinuum.Rebuild
