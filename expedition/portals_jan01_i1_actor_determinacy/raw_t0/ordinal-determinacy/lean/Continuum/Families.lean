import Continuum.Transport
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

def filters (M I R : Z) :=
  (space M (lattice M I R)).sep fun W => I ∈ W ∧
    (∀ J ∈ W, ∀ H ∈ lattice M I R, (∀ x ∈ J, x ∈ H) → H ∈ W) ∧
    ∀ J ∈ W, ∀ H ∈ W, ∃ K ∈ W, ∀ i ∈ I, (i ∈ K ↔ i ∈ J ∧ i ∈ H)

namespace OrderData
variable (d : OrderData M I R)
include d

theorem filters_mem : filters M I R ∈ M := by
  have m := d.base.model
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v (some 0) ∈ v none ∧
        (∀ J ∈ v none, ∀ H ∈ v (some 1), (∀ x ∈ J, x ∈ H) → H ∈ v none) ∧
        ∀ J ∈ v none, ∀ H ∈ v none, ∃ K ∈ v none, ∀ i ∈ v (some 0), (i ∈ K ↔ i ∈ J ∧ i ∈ H)) := by
    firstOrder
  exact e.sep m (m.power _ d.lattice_mem) ![I,lattice M I R] (by
    intro i; fin_cases i; exact d.all.1; exact d.lattice_mem)

theorem filters_iff : W ∈ filters M I R ↔ AllFilters M I R W := by
  rw [filters,mem_sep,in_space]
  constructor
  · rintro ⟨⟨a,b⟩,t,u,v⟩
    refine ⟨b,a,t,fun _ h l j => u _ j _ (d.lattice_iff.mpr h) (fun _ k => l k),?_⟩
    intro J H j _ p q
    obtain ⟨K,k,r⟩ := v _ p _ q
    have s := d.lattice_iff.mp (a k)
    have e : K = J ∩ H := by
      ext i
      rw [mem_inter]
      exact ⟨fun h => (r i (s.2.1 h)).mp h,fun h => (r i (j.2.1 h.1)).mpr h⟩
    exact e ▸ k
  rintro ⟨b,a,t⟩
  have f : ∀ J ∈ W, Region M I R J := fun _ j => d.lattice_iff.mp (a j)
  exact ⟨⟨a,b⟩,t.top,fun _ j _ h s =>
    t.up (f _ j) (d.lattice_iff.mp h) (fun _ v => s _ v) j,
    fun _ j _ h => ⟨_,t.meet (f _ j) (f _ h) j h,fun _ _ => mem_inter⟩⟩

end OrderData

def fiber (A L T W : Z) := A.sep fun x => ∀ j ∈ L, (pair x j ∈ T ↔ j ∈ W)

def IsFiber (A L T W B : Z) :=
  (∀ x ∈ B, x ∈ A) ∧ (∀ x ∈ A, x ∈ B ↔ ∀ j ∈ L, (pair x j ∈ T ↔ j ∈ W))

theorem isFiber_iff {L : Z} : IsFiber A L T W B ↔ B = fiber A L T W := by
  constructor
  · rintro ⟨s,w⟩
    ext x
    exact ⟨fun a => mem_sep.mpr ⟨s _ a,(w _ (s _ a)).mp a⟩,
      fun a => (w _ (mem_sep.mp a).1).mpr (mem_sep.mp a).2⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,fun _ i => mem_sep.trans (and_iff_right i)⟩

variable {L : Z}

theorem fiber_mem (m : ModelsZF M) (a : A ∈ M) (l : L ∈ M) (t : T ∈ M) (w : W ∈ M) :
    fiber A L T W ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∀ j ∈ v (some 0), (pair (v none) j ∈ v (some 1) ↔ j ∈ v (some 2))) := by firstOrder
  exact e.sep m a ![L,T,W] (by intro i; fin_cases i; exact l; exact t; exact w)

theorem fiber_image (m : ModelsZF M) (a : A ∈ M) (l : L ∈ M) (t : T ∈ M) (u : X ∈ M) :
    ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = fiber A L T x := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), IsFiber (v (some 1)) (v (some 2)) (v (some 3)) x (v none)) := by
    unfold IsFiber
    firstOrder
  refine ⟨_,e.sep m (m.power _ a) ![X,A,L,T] (by
    intro i; fin_cases i; exact u; exact a; exact l; exact t),?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨_,x,k,r⟩ := mem_sep.mp h
    exact ⟨x,k,isFiber_iff.mp r⟩
  rintro ⟨x,k,rfl⟩
  exact mem_sep.mpr ⟨in_space.mpr ⟨by unfold fiber; exact sep_subset,
    fiber_mem m a l t (m.trans _ u k)⟩,x,k,isFiber_iff.mpr rfl⟩

theorem fiber_inverse (m : ModelsZF M) (a : A ∈ M) (l : L ∈ M) (t : T ∈ M)
    (v : V ∈ M) (u : Y ∈ M) :
    ∃ X ∈ M, ∀ x, x ∈ X ↔ x ∈ V ∧ fiber A L T x ∈ Y := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ y ∈ v (some 0), IsFiber (v (some 1)) (v (some 2)) (v (some 3)) (v none) y) := by
    unfold IsFiber
    firstOrder
  refine ⟨_,e.sep m v ![Y,A,L,T] (by intro i; fin_cases i; exact u; exact a; exact l; exact t),?_⟩
  intro x
  rw [mem_sep]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨_,a,h⟩ => (isFiber_iff.mp h) ▸ a,
    fun p => ⟨_,p,isFiber_iff.mpr rfl⟩⟩

end
end CanonicalContinuum.Rebuild
