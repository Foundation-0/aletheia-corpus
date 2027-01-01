import Continuum.DefOrder
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}
variable {D E L F U H J : Z} {κ : UniversalDet.Ord}
local notation "K₁" => κ.toZFSet
local notation "V₁" => extension M G
local notation "P₁" => poset M I R K₁ I
local notation "S₁" => inclusion P₁
variable {U₀ : Z → Prop} {le : Z → Z → Prop} {r : Z}


structure Presents (U : Z → Prop) (le : Z → Z → Prop) (D E : Z) : Prop where
  points : ∀ t, t ∈ D ↔ U t
  order : ∀ p ∈ D, ∀ q ∈ D, relates E p q ↔ le p q

def RevTest (E p q : Z) := ∀ x ∈ p, ∀ y ∈ q, relates E y x

theorem revTest_iff (a : Degree M V K p) (b : Degree M V K q) :
    RevTest (testOrder M V K) p q ↔ RevOrder M V p q := by
  obtain ⟨_,_,rfl⟩ := a
  obtain ⟨_,_,rfl⟩ := b
  exact ⟨fun u _ i _ j => (testOrder_iff (mem_sep.mp j).1 (mem_sep.mp i).1).mp (u _ i _ j),
    fun u _ i _ j => (testOrder_iff (mem_sep.mp j).1 (mem_sep.mp i).1).mpr (u _ i _ j)⟩

theorem Def.subsets {n : ℕ} {S : Z → Env (Option (Fin n)) → Prop}
    (m : ModelsZF V) (b : Def V T Y) (a : X ⊆ Y) (e : Expressible S) (v : Env (Fin n))
    (h : ∀ i, Def V T (v i)) (l : ∀ y ∈ V, S V (bindVar y v) ↔ y ∈ X) :
    Def V T X := by
  have c : Class V T X := ((Pred.of_code m e).constants h).change fun _ i => l _ (i ())
  exact c.capture m b.1 a

theorem order_presentation (d : Setting M I R κ) (g : Generic M P₁ S₁ G) (f : Class V₁ T M)
    (k : Def V₁ T K₁) : ∃ D E, Def V₁ T D ∧ Def V₁ T E ∧
      Presents (Degree M V₁ K₁) (RevOrder M V₁) D E := by
  obtain ⟨D,a,t⟩ := blocks d g f k
  have m := (d.forcing d.toBoard.all.1).zf g
  let E := filterPairs (prod D D) (RevOrder M V₁)
  have s : E ⊆ prod D D := by unfold E filterPairs; exact sep_subset
  have r (p) (i : p ∈ D) (q) (j : q ∈ D) : relates E p q ↔ RevOrder M V₁ p q := by
    unfold E
    rw [relates,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]
  refine ⟨D,E,a,?_,t,r⟩
  have e : Expressible (fun _ (v : Env (Option (Fin 2))) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧ RevTest (v (some 1)) p q) := by
    unfold RevTest relates
    firstOrder
  apply Def.subsets m (a.product a m) s e ![D,testOrder M V₁ K₁] (by
    intro i; fin_cases i; exact a; exact table d g f k)
  exact fun _ _ => pairs s (fun p i q j => (r p i q j).trans (revTest_iff
    ((t p).mp i) ((t q).mp j)).symm)

def DirectedTest (E X : Z) :=
  (∃ i ∈ X, i = i) ∧ ∀ i ∈ X, ∀ j ∈ X, ∃ k ∈ X, relates E i k ∧ relates E j k

def JoinTest (D E X p : Z) :=
  (∀ x ∈ X, relates E x p) ∧ ∀ y ∈ D, (∀ x ∈ X, relates E x y) → relates E p y

namespace Presents
variable (a : Presents U₀ le D E)
include a

theorem directed (s : X ⊆ D) :
    DirectedTest E X ↔ DirectedSet U₀ le X := by
  constructor
  · rintro ⟨⟨x,h,_⟩,d⟩
    refine ⟨⟨x,h⟩,fun i u => (a.points i).mp (s u),?_⟩
    intro i u j v
    obtain ⟨k,t,l,r⟩ := d _ u _ v
    exact ⟨k,t,(a.order _ (s u) _ (s t)).mp l,(a.order _ (s v) _ (s t)).mp r⟩
  intro d
  obtain ⟨x,h⟩ := d.nonempty
  refine ⟨⟨x,h,rfl⟩,?_⟩
  intro i u j v
  obtain ⟨k,t,l,r⟩ := d.pair _ u _ v
  exact ⟨k,t,(a.order _ (s u) _ (s t)).mpr l,(a.order _ (s v) _ (s t)).mpr r⟩

theorem join (s : X ⊆ D) (h : p ∈ D) : JoinTest D E X p ↔ Join U₀ le X p := by
  constructor
  · rintro ⟨l,r⟩
    refine ⟨(a.points _).mp h,fun _ u => (a.order _ (s u) _ h).mp (l _ u),?_⟩
    intro y k v
    have t := (a.points _).mpr k
    exact (a.order _ h _ t).mp (r _ t (fun _ u => (a.order _ (s u) _ t).mpr (v _ u)))
  intro j
  exact ⟨fun _ u => (a.order _ (s u) _ h).mpr (j.upper _ u),fun _ t v =>
    (a.order _ h _ t).mpr (j.least _ ((a.points _).mp t)
      (fun _ u => (a.order _ (s u) _ t).mp (v _ u)))⟩
end Presents
end
end CanonicalContinuum.Definition
