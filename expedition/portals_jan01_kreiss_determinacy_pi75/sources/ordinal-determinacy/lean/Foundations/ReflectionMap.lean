import Foundations.ClubCut

/-! Small elementary maps between ZF ranks. For a countable subset of
a support, its elementary image is the direct image under the small map. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration
variable {M X Y F a b r : Z} {κ η ζ β : Ord}

structure ReflectionMap (M : Z) (κ η ζ : Ord) where
  m : ModelsZF M
  d : ModelsZF (rankIn M η)
  v : ModelsZF (rankIn M ζ)
  small : η < κ
  j : Z → Z
  graph : graphOn (rankIn M η) j ∈ M
  e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j
  nat : ∀ n, j (natZ n) = natZ n
  omega : j omegaZ = omegaZ

namespace ReflectionMap
variable (w : ReflectionMap M κ η ζ)

def Hit (a : Z) := ∃ x ∈ rankIn M η, w.j x = a

def image : Image (rankIn M η) := ⟨_,w.v.trans,w.j,w.e,w.nat,w.omega⟩

theorem make (m : ModelsZF M) (sc : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (lt : β < κ) (ha : a ∈ M) :
    ∃ η ζ, ∃ w : ReflectionMap M κ η ζ, β < η ∧
      (∀ x ∈ M, x.rank ≤ β → w.j x = x) ∧ w.Hit a := by
  obtain ⟨η,ek,α,ae,l,ζ,_,_,d,v,j,g,e,h,_,b,hb,r⟩ :=
    ranks m sc unb (max_lt lt sc.1) ha
  have fix := fixes d v e ae h
  have wo : omegaZ.rank < α := (Ordinal.rank_toZFSet _).trans_lt ((le_max_right _ _).trans_lt l)
  have z := fix omegaZ m.omega_mem wo
  have n := fun i => fix (natZ i) (m.trans _ m.omega_mem (natZ_in_omega i))
    ((rank_lt_of_mem (natZ_in_omega i)).trans wo)
  have ba := (le_max_left _ _).trans_lt l
  exact ⟨_,_,⟨m,d,v,ek,j,g,e,n,z⟩,ba.trans ae,fun x hx u => fix x hx (u.trans_lt ba),b,hb,r⟩

theorem split (h : w.Hit (pair a b)) : w.Hit a ∧ w.Hit b := by
  obtain ⟨x,hx,t⟩ := h
  exact Magidor.unpack w.e w.d.trans w.v.trans hx t

theorem inj (ha : a ∈ rankIn M η) (hb : b ∈ rankIn M η) : w.j a = w.j b ↔ a = b := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => v 0 = v 1) := by firstOrder
  exact (c.transfer w.e w.d.trans w.v.trans ![a,b]
    (by intro i; fin_cases i; exact ha; exact hb)).symm

theorem count (hx : X ∈ rankIn M η) :
    w.j (CountableIn (rankIn M η) X) = CountableIn M (w.j X) := by
  have hc := countable_in w.d hx
  have eq := (ClubCode.space_code (ι := Fin 3) 0 1 2).transfer w.e w.d.trans w.v.trans
    ![omegaZ,X,CountableIn (rankIn M η) X]
    (by intro i; fin_cases i; exact w.d.omega_mem; exact hx; exact hc)
  have k : ClubCode.Space (rankIn M ζ) (w.j omegaZ) (w.j X)
      (w.j (CountableIn (rankIn M η) X)) := eq.mp (ClubCode.space _ _)
  rw [w.omega] at k
  exact (ClubCode.unique w.v (w.e.maps hc) k).trans (same w.v (w.e.maps hx)).symm

theorem fn (hx : X ∈ rankIn M η) (hy : Y ∈ rankIn M η) (hf : F ∈ rankIn M η) :
    IsFunc (CountableIn M X) Y F ↔ IsFunc (CountableIn M (w.j X)) (w.j Y) (w.j F) := by
  have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  rw [same w.d hx,← w.count hx]
  exact c.transfer w.e w.d.trans w.v.trans ![CountableIn (rankIn M η) X,Y,F]
    (by intro i; fin_cases i; exact countable_in w.d hx; exact hy; exact hf)

theorem graph_in (hx : X ∈ rankIn M η) : graphOn X w.j ∈ M :=
  w.m.restrictGraph w.graph (low hx) (fun _ h => w.d.trans _ hx h)

theorem acts (hx : X ∈ rankIn M η) : IsFunc X (w.j X) (graphOn X w.j) := by
  constructor
  · intro p hp
    obtain ⟨x,h,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨h,(w.e.mem (w.d.trans _ hx h) hx).mp h⟩
  exact fun i hi => ⟨_,pair_graphOn.mpr ⟨hi,rfl⟩,fun _ h => (pair_graphOn.mp h).2⟩

theorem count_at (hx : X ∈ rankIn M η) (ha : a ∈ CountableIn M X) :
    w.j a ∈ CountableIn M (w.j X) ∧ RangeTest (w.j X) (graphOn X w.j) a (w.j a) := by
  have t := (same w.d hx) ▸ ha
  have hm := (countable_parts t).1
  refine ⟨?_,?_⟩
  · rw [← w.count hx]
    exact (w.e.mem hm (countable_in w.d hx)).mp t
  have eq : w.j a = imageSupport w.j a := countable_image w.d w.image t
  rw [eq]
  intro x _
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact ⟨i.val,i.property,pair_graphOn.mpr ⟨(countable_parts ha).2 i.property,rfl⟩⟩
  rintro ⟨i,hi,k⟩
  exact mem_range.mpr ⟨⟨i,hi⟩,(pair_graphOn.mp k).2.symm⟩

end ReflectionMap
end
end UniversalDet.Foundations.Cross
