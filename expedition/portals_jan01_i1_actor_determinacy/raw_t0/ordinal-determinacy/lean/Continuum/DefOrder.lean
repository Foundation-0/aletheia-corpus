import Continuum.Certificates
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

def testOrder (M V K : Z) :=
  filterPairs (prod (space V K) (space V K)) (Below M V)

theorem testOrder_iff (a : x ∈ space V K) (b : y ∈ space V K) :
    relates (testOrder M V K) x y ↔ Below M V x y := by
  rw [relates,testOrder,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨a,b⟩)]

theorem table (d : Setting M I R κ) (g : Generic M P₁ S₁ G) (f : Class V₁ T M)
    (k : Def V₁ T K₁) : Def V₁ T (testOrder M V₁ K₁) := by
  have c := d.forcing d.toBoard.all.1
  have m := c.zf g
  have a := k.power m
  let L := Option (Option Unit)
  have h := three_def m f (c.ground g) (some (none : Option Unit)) none
  have e : Expressible (fun _ (v : Env L) => v (some (some ())) = pair (v (some none)) (v none)) :=
    by firstOrder
  have t := Pred.inClass a.members (some (none : Option Unit))
  have v := Pred.inClass a.members (none : L)
  have l : Class V₁ T (testOrder M V₁ K₁) := by
    apply (t.conj (v.conj ((Pred.of_code m e).conj h))).bind.bind.change
    intro w _
    have j (x) (hx : x ∈ space V₁ K₁) (y) (hy : y ∈ space V₁ K₁) :=
      d.by_three g (in_space.mp hx).1 (in_space.mp hx).2 (in_space.mp hy).1 (in_space.mp hy).2
    constructor
    · rintro ⟨x,_,y,_,hx,hy,rfl',b⟩
      change w () = pair x y at rfl'
      rw [rfl']
      exact (testOrder_iff hx hy).mpr ((j _ hx _ hy).mpr b)
    intro b
    have sub : testOrder M V₁ K₁ ⊆ prod (space V₁ K₁) (space V₁ K₁) := by
      unfold testOrder filterPairs; exact sep_subset
    obtain ⟨x,hx,y,hy,r⟩ := mem_prod.mp (sub b)
    have r' : w () = pair x y := r
    rw [r'] at b
    exact ⟨_,(in_space.mp hx).2,_,(in_space.mp hy).2,hx,hy,r',
      (j _ hx _ hy).mp ((testOrder_iff hx hy).mp b)⟩
  exact l.capture m (m.product a.1 a.1) (by unfold testOrder filterPairs; exact sep_subset)

def IsBlock (A E p : Z) := ∃ x ∈ A, (∀ y ∈ p, y ∈ A) ∧
  ∀ y ∈ A, y ∈ p ↔ relates E x y ∧ relates E y x

theorem block_iff : IsBlock (space V K) (testOrder M V K) p ↔ Degree M V K p := by
  constructor
  · rintro ⟨x,h,a,b⟩
    refine ⟨x,h,?_⟩
    ext y
    rw [degree,mem_sep]
    have l (t : y ∈ space V K) := (b y t).trans
      (and_congr (testOrder_iff h t) (testOrder_iff t h))
    exact ⟨fun i => ⟨a _ i,(l (a _ i)).mp i⟩,fun i => (l i.1).mpr i.2⟩
  rintro ⟨x,h,rfl⟩
  refine ⟨x,h,fun _ i => (mem_sep.mp i).1,?_⟩
  intro y t
  rw [degree,mem_sep,and_iff_right t,testOrder_iff h t,testOrder_iff t h]

theorem blocks (d : Setting M I R κ) (g : Generic M P₁ S₁ G) (f : Class V₁ T M)
    (k : Def V₁ T K₁) :
    ∃ D, Def V₁ T D ∧ ∀ p, p ∈ D ↔ Degree M V₁ K₁ p := by
  obtain ⟨D,a,b⟩ := Data.degree_set d g
  have m := (d.forcing d.toBoard.all.1).zf g
  have e : Expressible (fun _ (v : Env (Option (Fin 2))) =>
      IsBlock (v (some 0)) (v (some 1)) (v none)) := by
    unfold IsBlock relates
    firstOrder
  refine ⟨D,?_,b⟩
  apply Def.by_members m a e ![space V₁ K₁,testOrder M V₁ K₁] (by
    intro i; fin_cases i; exact k.power m; exact table d g f k)
  exact fun y _ => block_iff.trans (b y).symm
end
end CanonicalContinuum.Definition
