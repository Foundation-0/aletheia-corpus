import Continuum.LocalFilter
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

def Stationary (M : Z) (α : UniversalDet.Ord) (S : Z) :=
  ∀ C, Omega.Club M α C → ∃ x ∈ C, x ∈ S

theorem club_samples (m : ModelsZFC M) (n : Next M Ordinal.omega0 α) (c : Omega.Club M α C) :
    ClosedUnbounded M Λ C := by
  have b := first_club m n
  have o := isOrdinal_toZFSet α
  have u := (Omega.closed_iff c.mem).mpr c
  refine ⟨c.mem,fun _ h => b.domain (c.sub h),?_,?_⟩
  · intro a i
    obtain ⟨x,k,z⟩ := b.cofinal _ i
    obtain ⟨y,v,l,t⟩ := u.2.1 _ k
    exact ⟨_,t,fun _ q => (o.mem v).mem_trans (z q) l⟩
  intro f w g t
  let A := ⋃₀ (ZFSet.range f)
  have a : A ∈ Λ := b.closed f w (fun i => c.sub (g i)) t
  by_cases e : ∃ i, f i = A
  · obtain ⟨i,h⟩ := e
    change A ∈ C
    rw [← h]
    exact g i
  have l (i) : f i ∈ A := by
    have s : f i ⊆ A := fun _ q => mem_sUnion_of_mem q (mem_range.mpr ⟨i,rfl⟩)
    exact (((o.mem (c.sub (g i))).subset_iff_eq_or_mem (o.mem a)).mp s).resolve_left
      (fun q => e ⟨i,q⟩)
  have h : Omega.Unbounded A C := by
    intro x k
    obtain ⟨y,i,t⟩ := mem_sUnion.mp k
    obtain ⟨j,rfl⟩ := mem_range.mp i
    exact ⟨_,l j,t,g j⟩
  exact u.2.2 _ a ⟨⟨_,l 0,rfl⟩,fun _ k => by obtain ⟨y,i,t,_⟩ := h _ k; exact ⟨y,i,t⟩⟩ h

theorem sample_club (m : ModelsZFC M) (n : Next M Ordinal.omega0 α)
    (c : ClosedUnbounded M Λ C) (s : C ⊆ Λ) : Omega.Club M α C := by
  have o := isOrdinal_toZFSet α
  have b := first_club m n
  apply (Omega.closed_iff c.member).mp
  refine ⟨fun _ k => s k,?_,?_⟩
  · intro x h
    obtain ⟨a,l,t⟩ := ((Limit.noLast_iff _).mpr
      ((Collapse.first_big m n).limit m.1)).2 _ h
    obtain ⟨y,k,g⟩ := c.cofinal _ (b.domain l)
    exact ⟨_,s k,g t,k⟩
  intro a i v z
  obtain ⟨u,l,_⟩ := v.1
  obtain ⟨r,k,_,j⟩ := z _ l
  let B := a ∩ C
  have h := m.1.trans _ n.mem i
  have d : B ∈ M := m.1.intersection h c.member
  let D := filterPairs (prod B a) fun y x => x ∈ y
  have t : D ∈ M := by
    have e : Expressible (fun _ (v : Three (Fin 1) → Z) => v none ∈ v (some none)) := by firstOrder
    exact Long.filter_in m.1 (m.1.product d h) e
      (i := ![a]) (by intro i; fin_cases i; exact h) (fun _ _ _ => Iff.rfl)
  have y : r ∈ B := mem_inter.mpr ⟨k,j⟩
  obtain ⟨f,w,inc,q⟩ := cover_countable (refinement_base m.1 d) (dc_zfc m) t
    (b.domain i) ⟨_,l⟩ ⟨_,y⟩ (by
      intro p g x x'
      have ph := (mem_inter.mp g).1
      have cut : ∃ t ∈ a, x ∈ t ∧ t ∈ C ∧ p ⊆ t := by
        rcases ((o.mem i).mem ph).mem_trichotomous ((o.mem i).mem x') with ht|ht|ht
        · obtain ⟨e,u,d,c⟩ := z _ x'
          exact ⟨e,u,d,c,fun _ k => (o.mem i |>.mem u).isTransitive _ d
            (((o.mem i).mem x').isTransitive _ ht k)⟩
        · subst x
          obtain ⟨e,u,d,c⟩ := z _ ph
          exact ⟨e,u,d,c,((o.mem i).mem u).isTransitive _ d⟩
        exact ⟨p,ph,ht,(mem_inter.mp g).2,fun _ k => k⟩
      obtain ⟨e,u,d,c,k⟩ := cut
      have j : e ∈ B := mem_inter.mpr ⟨u,c⟩
      exact ⟨e,j,(refines j g).mpr k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,x'⟩,d⟩⟩)
  have p := c.closed (fun n => (f n).val) w (fun n => (mem_inter.mp (f n).property).2)
    (fun n => (refines (f (n+1)).property (f n).property).mp (inc n))
  have eq : ⋃₀ (ZFSet.range fun n => (f n).val) = a := by
    ext x
    constructor
    · intro t
      obtain ⟨v,h,g⟩ := mem_sUnion.mp t
      obtain ⟨j,rfl⟩ := mem_range.mp h
      exact (o.mem i).mem_trans g (mem_inter.mp (f j).property).1
    intro k
    obtain ⟨j,g⟩ := q _ k
    exact mem_sUnion_of_mem (pair_filterPairs.mp g).2 (mem_range.mpr ⟨j,rfl⟩)
  rwa [eq] at p

theorem stationary (m : ModelsZFC M) (n : Next M Ordinal.omega0 α) :
    Stationary M α S ↔ Meets M Λ S := by
  constructor
  · intro h C c
    obtain ⟨D,d,l,r⟩ := club_both m n.mem c (first_club m n)
    obtain ⟨x,k,v⟩ := h D (sample_club m n d r)
    exact ⟨_,l k,v⟩
  exact fun h C c => h C (club_samples m n c)

end
end CanonicalContinuum.Reflection
