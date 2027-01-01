import UniversalDet.ForcingDense
import UniversalDet.Generic
import UniversalDet.IterationOrbit
import UniversalDet.SearchClub

/-! The actual finite-function collapses, presented as set orders.
Finiteness uses a function on a finite ordinal. All rows and all
conditions in the indicated external orders are internal. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M P Q x y p q : Z} {δ : Ord}

def finite (p : Z) := ∃ l : List Z, ∀ x : Z, x ∈ p ↔ x ∈ l
def FiniteIn (M ω p : Z) := ∃ n ∈ ω, ∃ f ∈ M, IsFunc n p f ∧
  ∀ x ∈ p, ∃ i ∈ n, P₂ i x ∈ f

theorem finite_iff (m : ModelsZF M) (hp : p ∈ M) :
    FiniteIn M omegaZ p ↔ finite p := by
  constructor
  · rintro ⟨n,hn,f,_,h,onto⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases hn
    obtain ⟨l,len,rfl⟩ := posZ_onto h
    refine ⟨l.map Subtype.val,fun x => ?_⟩
    rw [List.mem_map]
    constructor
    · intro hx
      obtain ⟨i,hi,e⟩ := onto x hx
      obtain ⟨j,_,rfl⟩ := natZ_cases hi
      obtain ⟨hj,eq⟩ := (posZ_iff _ _ _).mp e
      exact ⟨_,List.getElem_mem hj,eq.symm⟩
    · rintro ⟨x,_,rfl⟩
      exact x.property
  · rintro ⟨l,h⟩
    let r : List (El p) := l.attach.map (fun x => ⟨x.val,(h x.val).mpr x.property⟩)
    refine ⟨_,natZ_in_omega r.length,_,posZ_internal m hp r,posZ_isFunc _,?_⟩
    intro x hx
    have k : (⟨x,hx⟩ : El p) ∈ r :=
      List.mem_map.mpr ⟨⟨_,(h _).mp hx⟩,List.mem_attach _ _,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp k
    exact ⟨_,natZ_lt.mpr hi,(posZ_iff _ _ _).mpr ⟨hi,congrArg Subtype.val eq.symm⟩⟩

theorem unique_expressible {α : Type} (i : α) :
    Expressible (fun _ (v : α → Z) => UniqueValues (v i)) :=
  ⟨Form.uniqueValues i,fun _ m S v hv => Form.sat_unique m S v i (hv i)⟩

def rows (M ω D p : Z) :=
  ∀ a ∈ p, ∃ n ∈ ω, ∃ b ∈ D, ∃ z ∈ b, ∃ u ∈ M, u = P₂ n b ∧ a = P₂ u z

def LevyTest (M ω D p : Z) := FiniteIn M ω p ∧ UniqueValues p ∧ rows M ω D p

theorem levy_expressible {α : Type} (i d k : α) :
    Expressible (fun M (v : α → Z) => LevyTest M (v i) (v d) (v k)) := by
  unfold LevyTest
  apply Expressible.conj
  · unfold FiniteIn
    firstOrder
  apply Expressible.conj
  · exact unique_expressible k
  · unfold rows
    firstOrder

theorem levy_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (hp : p ∈ M) :
    LevyTest M omegaZ δ.toZFSet p ↔ LevyCondition δ p := by
  unfold LevyTest LevyCondition
  rw [finite_iff m hp]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h a ha
    obtain ⟨n,hn,b,hb,z,hz,_,_,rfl,e⟩ := h a ha
    exact ⟨n,hn,b,hb,z,hz,e⟩
  · intro h a ha
    obtain ⟨n,hn,b,hb,z,hz,e⟩ := h a ha
    exact ⟨n,hn,b,hb,z,hz,_,m.ordered (m.trans _ m.omega_mem hn) (m.trans _ hd hb),rfl,e⟩

def ambient (D : Z) := prod (prod omegaZ D) D
def levy (δ : Ord) := (ambient δ.toZFSet).powerset.sep (LevyCondition δ)

theorem levy_bound (h : LevyCondition δ p) : p ⊆ ambient δ.toZFSet := by
  intro a ha
  obtain ⟨n,hn,b,hb,z,hz,rfl⟩ := h.2.2 a ha
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hn,hb⟩,
    (isOrdinal_toZFSet δ).mem_trans hz hb⟩

theorem levy_mem : p ∈ levy δ ↔ LevyCondition δ p :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_powerset.mpr (levy_bound h),h⟩⟩

theorem levy_in (m : ModelsZF M) (hd : δ.toZFSet ∈ M) : levy δ ∈ M := by
  have hb : ambient δ.toZFSet ∈ M := m.product (m.product m.omega_mem hd) hd
  let A := (ambient δ.toZFSet).powerset ∩ M
  have eq : levy δ = A.sep (LevyTest M omegaZ δ.toZFSet) := by
    ext p
    rw [levy_mem,mem_sep]
    constructor
    · intro h
      have hp := Forcing.finite_mem m h.1 (fun _ k => m.trans _ hb (levy_bound h k))
      exact ⟨mem_inter.mpr ⟨mem_powerset.mpr (levy_bound h),hp⟩,(levy_iff m hd hp).mpr h⟩
    · intro h
      exact (levy_iff m hd (mem_inter.mp h.1).2).mp h.2
  rw [eq]
  exact (levy_expressible (some 0) (some 1) none).sep m (m.power _ hb)
    ![omegaZ,δ.toZFSet] (by intro i; fin_cases i; exact m.omega_mem; exact hd)

def reverse (P : Z) := (prod P P).sep
  (fun z => ∃ p ∈ P, ∃ q ∈ P, z = P₂ p q ∧ q ⊆ p)

theorem reverse_mem : P₂ p q ∈ reverse P ↔ p ∈ P ∧ q ∈ P ∧ q ⊆ p := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hx,hy,k⟩
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h.1,h.2.1⟩,_,h.1,_,h.2.1,rfl,h.2.2⟩

theorem reverse_order (m : ModelsZF M) (hp : P ∈ M) :
    GroundOrder M P (reverse P) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = P₂ p q ∧ ∀ z ∈ q, z ∈ p) := by
    firstOrder
  exact ⟨hp,e.sep m (m.product hp hp) (fun _ => P) (fun _ => hp),sep_subset,
    fun _ h => reverse_mem.mpr ⟨h,h,fun _ k => k⟩,fun _ _ _ a b =>
      reverse_mem.mpr ⟨(reverse_mem.mp a).1,(reverse_mem.mp b).2.1,
        fun _ h => (reverse_mem.mp a).2.2 ((reverse_mem.mp b).2.2 h)⟩⟩

theorem reverse_generic {g : Z} {C : Z → Prop} (test : ∀ p, p ∈ P ↔ C p)
    (h : MeetsGround M C (fun p q => q ⊆ p) g) :
    Forcing.Generic M P (reverse P) g := by
  have cond := fun p hp => (test p).mpr (h.cond p hp)
  refine ⟨h.nonempty,cond,fun p hp q hq k =>
      h.upward p hp q ((test _).mp hq) (reverse_mem.mp k).2.2,?_,?_⟩
  · intro p hp q hq
    obtain ⟨z,hz,le,re⟩ := h.directed p hp q hq
    exact ⟨z,hz,reverse_mem.mpr ⟨cond _ hz,cond _ hp,le⟩,
      reverse_mem.mpr ⟨cond _ hz,cond _ hq,re⟩⟩
  · intro D hd dense
    refine h.meet _ hd ⟨fun q hq => (test _).mp (dense.1 _ hq),?_,?_⟩
    · intro q hq
      obtain ⟨z,hz,k⟩ := dense.2.1 _ ((test _).mpr hq)
      exact ⟨z,hz,(reverse_mem.mp k).2.2⟩
    · intro q hq p hp k
      exact dense.2.2 _ hq _ ((test _).mpr hp)
        (reverse_mem.mpr ⟨(test _).mpr hp,dense.1 _ hq,k⟩)

end
end UniversalDet.Search.Code.Collapse
