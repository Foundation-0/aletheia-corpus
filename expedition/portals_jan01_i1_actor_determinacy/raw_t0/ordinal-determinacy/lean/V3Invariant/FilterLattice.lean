import V3Invariant.Lattice
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

def FilterTests (I L F : Z) := (∀ J ∈ F, J ∈ L) ∧ I ∈ F ∧
  (∀ J ∈ F, ∀ H ∈ L, (∀ x ∈ J, x ∈ H) → H ∈ F) ∧
  (∀ J ∈ F, ∀ H ∈ F, J ∩ H ∈ F)

theorem tests (d : OrderData M I R) : FilterTests I (lattice M I R) F ↔ FilterCode M I R F := by
  constructor
  · rintro ⟨s,a,t,e⟩
    exact ⟨fun _ i=>s _ i,a,fun _ h w p=>t _ p _ (d.lattice_iff.mpr h) (fun _ i=>w i),
      fun _ _ p q=>e _ p _ q⟩
  rintro ⟨s,a,t,e⟩
  exact ⟨fun _ p=>s p,a,fun _ p _ h w=>t (d.lattice_iff.mp (s p)) (d.lattice_iff.mp h)
      (fun _ i=>w _ i) p,
    fun _ p _ q=>e (d.lattice_iff.mp (s p)) (d.lattice_iff.mp (s q)) p q⟩

def filters (M I R : Z) :=
  (space M (lattice M I R)).sep (FilterTests I (lattice M I R))

theorem filters_iff (d : OrderData M I R) : F ∈ filters M I R ↔ AllFilters M I R F := by
  rw [filters,mem_sep,in_space,tests d]
  exact ⟨fun ⟨a,b⟩=>⟨a.2,b⟩,fun ⟨a,b⟩=>⟨⟨b.1,a⟩,b⟩⟩

theorem filters_mem (d : OrderData M I R) : filters M I R ∈ M := by
  have m := d.base.model
  have i := d.base.order.conditions
  have l := d.lattice_mem
  exact Boundary.Rel.sep m (m.power _ l) (by unfold FilterTests; model)

def meet (L X : Z) := L.sep fun J=>∀ F ∈ X, J ∈ F

theorem filters_meet (d : OrderData M I R) (a : X ∈ M)
    (h : ∀ F ∈ X, AllFilters M I R F) :
    Join (AllFilters M I R) (fun J H=>H ⊆ J) X (meet (lattice M I R) X) := by
  have m := d.base.model
  refine ⟨⟨Boundary.Rel.sep m d.lattice_mem (by model),sep_subset,
    mem_sep.mpr ⟨d.lattice_iff.mpr d.all,fun _ i=>(h _ i).2.2.top⟩,?_,?_⟩,
    fun _ y _ p=>(mem_sep.mp p).2 _ y,?_⟩
  · intro J H j l s t
    exact mem_sep.mpr ⟨d.lattice_iff.mpr l,fun _ i=>
      (h _ i).2.2.up j l s ((mem_sep.mp t).2 _ i)⟩
  · intro J H j l s t
    exact mem_sep.mpr ⟨d.lattice_iff.mpr (j.inter l m),fun _ i=>
      (h _ i).2.2.meet j l ((mem_sep.mp s).2 _ i) ((mem_sep.mp t).2 _ i)⟩
  exact fun _ v w _ i=>mem_sep.mpr ⟨v.2.1 i,fun _ p=>w _ p i⟩

theorem filters_join (d : OrderData M I R) (a : X ∈ M)
    (h : ∀ F ∈ X, AllFilters M I R F) :
    ∃ Y, Join (AllFilters M I R) inclusionLE X Y := by
  let U := (filters M I R).sep fun G=>∀ F ∈ X, ∀ J ∈ F, J ∈ G
  have m := d.base.model
  have u : U ∈ M := Boundary.Rel.sep m (filters_mem d) (by model)
  have p := filters_meet d u (fun _ i=>(filters_iff d).mp (mem_sep.mp i).1)
  refine ⟨_,p.point,?_,?_⟩
  · intro F f J w
    exact mem_sep.mpr ⟨(h _ f).2.1 w,fun _ i=>(mem_sep.mp i).2 _ f _ w⟩
  exact fun _ i t=>p.upper _ (mem_sep.mpr ⟨(filters_iff d).mpr i,fun _ z _ k=>t _ z k⟩)

end
end V3Invariant.Degrees
