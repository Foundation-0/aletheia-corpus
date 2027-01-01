import Continuum.GenericCollapse
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀


def support (L D p : Z) := L.sep fun i => ∃ y ∈ D, pair i y ∈ p

theorem graph_lists (m : ModelsZF B) (w : p ∈ B) (d : D ∈ B) (h : p ⊆ prod L D)
    (a : A ∈ B) (b : BoundedAt L D p A) (v : UniqueValues p) : Lists B A p := by
  let F := (prod A p).sep fun z => ∃ i ∈ A, ∃ t ∈ p, z = pair i t ∧ ∃ y ∈ D, t = pair i y
  have e : Expressible (fun _ (u : Option (Fin 3) → Z) =>
      ∃ i ∈ u (some 0), ∃ t ∈ u (some 1), u none = pair i t ∧ ∃ y ∈ u (some 2),
        t = pair i y) := by firstOrder
  have k : F ∈ B := e.sep m (m.product a w) ![A,p,D] (by
    intro i; fin_cases i; exact a; exact w; exact d)
  refine ⟨F,k,?_,?_⟩
  · intro i x y s t
    obtain ⟨_,_,_,_,u,q,r,_,rfl⟩ := mem_sep.mp s
    obtain ⟨_,_,_,_,u',q',r',_,rfl⟩ := mem_sep.mp t
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q'
    exact congrArg (pair _) (v u u')
  intro t ht
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h ht)
  have u := b _ hi _ hy ht
  exact ⟨_,u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,ht⟩,_,u,_,ht,rfl,_,hy,rfl⟩⟩

theorem support_lists (m : ModelsZF B) (w : p ∈ B) (l : L ∈ B) (d : D ∈ B) :
    support L D p ∈ B ∧ Lists B p (support L D p) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
  have a : support L D p ∈ B := e.sep m l ![D,p] (by intro i; fin_cases i; exact d; exact w)
  let F := (prod p L).sep fun z => ∃ t ∈ p, ∃ i ∈ L, z = pair t i ∧ ∃ y ∈ D, t = pair i y
  have f : Expressible (fun _ (u : Option (Fin 3) → Z) =>
      ∃ t ∈ u (some 0), ∃ i ∈ u (some 1), u none = pair t i ∧ ∃ y ∈ u (some 2),
        t = pair i y) := by firstOrder
  have k : F ∈ B := f.sep m (m.product w l) ![p,L,D] (by
    intro i; fin_cases i; exact w; exact l; exact d)
  refine ⟨a,F,k,?_,?_⟩
  · intro t i j u v
    obtain ⟨_,_,_,_,_,q,_,_,r⟩ := mem_sep.mp u
    obtain ⟨_,_,_,_,_,q',_,_,r'⟩ := mem_sep.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q'
    exact (pair_inj.mp (r.symm.trans r')).1
  intro i t
  obtain ⟨h,y,hy,u⟩ := mem_sep.mp t
  exact ⟨_,u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,h⟩,_,u,_,h,rfl,_,hy,rfl⟩⟩

theorem small_support (m : ModelsZF B) (l : Omega.Big B ι) (a : A ∈ B) (s : A ⊆ L₁)
    (p : Lists B omegaZ A) : ∃ i ∈ L₁, A ⊆ i := by
  by_cases h : A.Nonempty
  · obtain ⟨_,k,u,v⟩ := p
    obtain ⟨F,b,g⟩ := Columns.total m m.omega_mem a h k u v
    obtain ⟨β,t,w⟩ := l.reg _ l.uncountable _ b (Companion.widen s g.1)
    refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((l.limit m).succ_lt t),?_⟩
    intro x hx
    obtain ⟨i,hi,q⟩ := g.2 _ hx
    have e := (((isOrdinal_toZFSet ι).mem (s hx)).subset_iff_eq_or_mem
      (isOrdinal_toZFSet β)).mp (w i hi x q)
    rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
    exact e
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable,fun _ u => (h ⟨_,u⟩).elim⟩

theorem countable_iff (m : ModelsZFC B) (n : Next B Ordinal.omega0 ι) (d : D ∈ B) :
    p ∈ conditions B L₁ D ↔ p ∈ B ∧ p ⊆ prod L₁ D ∧ UniqueValues p ∧ Lists B omegaZ p := by
  constructor
  · intro k
    obtain ⟨⟨h,w⟩,v,a,b,t⟩ := mem.mp k
    obtain ⟨α,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp b
    have i := m.1.trans _ n.mem b
    exact ⟨w,h,v,(n.small _ j).chain (graph_lists m.1 w d h i t v) m.1 m.1.omega_mem i w⟩
  rintro ⟨w,h,v,r⟩
  obtain ⟨a,k⟩ := support_lists m.1 w n.mem d
  obtain ⟨i,b,u⟩ := small_support m.1 (first_big m n) a sep_subset
    (r.chain k m.1 m.1.omega_mem w a)
  exact mem.mpr ⟨⟨h,w⟩,v,_,b,fun _ j _ y l => u (mem_sep.mpr ⟨j,_,y,l⟩)⟩

end
end CanonicalContinuum.Collapse
