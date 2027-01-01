import Continuum.Support
namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}

def unitOrder : Z := {∅}
def unitRel := prod unitOrder unitOrder
def forgetAll (_ : Z) : Z := ∅

theorem empty_exact (b : Base M P R) : Exact M P R unitOrder unitRel forgetAll := by
  have m := b.model
  have a : unitOrder ∈ M := m.sing m.empty
  have h : (∅ : Z) ∈ unitOrder := mem_singleton.mpr rfl
  have eq : graphOn P forgetAll = prod P unitOrder := by
    ext z
    constructor
    · intro i
      obtain ⟨p,hp,rfl⟩ := mem_graphOn.mp i
      exact pair_mem_prod.mpr ⟨hp,h⟩
    · intro i
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp i
      exact pair_graphOn.mpr ⟨hp,mem_singleton.mp hq⟩
  refine ⟨b,⟨m,a,m.product a a,fun _ i => i,fun _ i => pair_mem_prod.mpr ⟨i,i⟩,?_⟩,
    eq.symm ▸ m.product b.order.conditions a,fun _ _ => h,
    fun _ => pair_mem_prod.mpr ⟨h,h⟩,?_⟩
  · intro x y z l k
    exact pair_mem_prod.mpr ⟨(pair_mem_prod.mp l).1,(pair_mem_prod.mp k).2⟩
  · intro p q hp l
    exact ⟨p,b.reflexive hp,(mem_singleton.mp (pair_mem_prod.mp l).1).symm⟩

theorem empty_extension (b : Base M P R) (g : Generic M P R G) :
    extension M (project unitOrder unitRel G forgetAll) = M := by
  have e := empty_exact b
  have a := e.generic g
  have eq : project unitOrder unitRel G forgetAll = unitOrder := by
    ext z
    constructor
    · exact a.cond _
    · intro h
      obtain ⟨q,i⟩ := a.nonempty
      exact a.upward _ i _ h (pair_mem_prod.mpr ⟨a.cond _ i,h⟩)
  have l := evaluations_subset (eval_extension M (project unitOrder unitRel G forgetAll))
    b.model (fun _ h => h) (eq.symm ▸ e.target.order.conditions)
  exact ZFSet.ext fun _ => ⟨fun i => l i,fun i => e.target.ground a i⟩

theorem ground_iff (b : Base M P R) (g : Generic M P R G) (k : K ∈ M)
    (h : T ∈ M) (d : Down K R T) :
    readBits K G T ∈ M ↔ ∃ p ∈ G, ConsistentAt P R K T p forgetAll := by
  have a := (empty_exact b).membership g k h d
  rw [empty_extension b g] at a
  exact a

end
end CanonicalContinuum
