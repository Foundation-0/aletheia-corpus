import Continuum.ComparisonFactor
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G

/-- A disagreement below a fixed condition between positive and negative
decisions of the same bit. -/
def Fork (P R T p x : Z) :=
  ∃ q ∈ P, ∃ r ∈ P, pair q p ∈ R ∧ pair r p ∈ R ∧ pair x q ∈ T ∧ NoBit P R T x r

def partialChoice (P R K T : Z) :=
  (prod P K).sep fun z => ∃ p ∈ P, ∃ x ∈ K, z = pair p x ∧
    ((∃ y ∈ K, Fork P R T p y) → Fork P R T p x)

theorem choose (m : ModelsZFC M) (o : Base M P R) (h : K ∈ M) (l : K.Nonempty) (k' : T ∈ M) :
    ∃ F ∈ M, IsFunc P K F ∧ ∀ p ∈ P, ∀ x, pair p x ∈ F →
      (∃ y ∈ K, Fork P R T p y) → Fork P R T p x := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ x ∈ v (some 2), v none = pair p x ∧
      ((∃ y ∈ v (some 2), Fork (v (some 0)) (v (some 1)) (v (some 3)) p y) →
        Fork (v (some 0)) (v (some 1)) (v (some 3)) p x)) := by
    unfold Fork NoBit relates; firstOrder
  have i' := o.order.conditions
  have j' : partialChoice P R K T ∈ M := e.sep m.1 (m.1.product i' h) ![P,R,K,T] (by
    intro i; fin_cases i; exact i'; exact o.order.order; exact h; exact k')
  have v (p) (a' : p ∈ P) : ∃ x ∈ K, pair p x ∈ partialChoice P R K T := by
    by_cases w : ∃ x ∈ K, Fork P R T p x
    · obtain ⟨x,u,r'⟩ := w
      exact ⟨x,u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a',u⟩,p,a',x,u,rfl,fun _ => r'⟩⟩
    obtain ⟨x,u⟩ := l
    exact ⟨x,u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a',u⟩,p,a',x,u,rfl,fun t' => (w t').elim⟩⟩
  obtain ⟨F,b',f',s'⟩ := Omega.select m i' h j' v
  refine ⟨F,b',f',?_⟩
  intro p _ x t'
  obtain ⟨_,q,_,y,_,w,u⟩ := mem_sep.mp (s' t')
  obtain ⟨rfl,rfl⟩ := pair_inj.mp w
  exact u

theorem fixed (o : Base M P R) (g : Generic M P R G)
    (h : K ∈ M) (l : T ∈ M) (d : Down K R T)
    (i' : readBits K G T ∈ M) : ∃ p ∈ G, ¬ ∃ x ∈ K, Fork P R T p x := by
  let A := readBits K G T
  have f' : Down K R (prod A P) := fun {_ _ _} _ t' v =>
    pair_mem_prod.mpr ⟨(pair_mem_prod.mp v).1,o.left t'⟩
  have eq : readBits K G T = readBits K G (prod A P) := by
    ext x
    change x ∈ A ↔ _
    rw [readBits,mem_sep]
    obtain ⟨p,v⟩ := g.nonempty
    exact ⟨fun k' => ⟨(mem_sep.mp k').1,p,v,pair_mem_prod.mpr ⟨k',g.cond _ v⟩⟩,
      fun ⟨_,_,_,w⟩ => (pair_mem_prod.mp w).1⟩
  obtain ⟨p,a',b',c'⟩ := (equality_iff o g h l
    (o.model.product i' o.order.conditions) d f').mp eq
  refine ⟨p,a',?_⟩
  rintro ⟨x,v,q,_,r,u,t',s',w,n⟩
  obtain ⟨_,_,_,k'⟩ := b' x v q t' w
  exact n (c' x v r s' (pair_mem_prod.mpr ⟨(pair_mem_prod.mp k').1,u⟩))
end
end CanonicalContinuum.Gap
