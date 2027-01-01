import SmallRange.Reflect

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Restrict the transitivity check to conditions, using the relation domain to recover the full law. -/

variable {π : Z → Z}

def GoodOrder (P R t : Z) :=
  (∀ a ∈ R, ∃ p ∈ P, ∃ q ∈ P, a = pair p q) ∧
  (∀ p ∈ P, relates R p p) ∧
  (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, relates R p q → relates R q s → relates R p s) ∧
  Forcing.IsTop P R t

theorem order_code (p r y : ι) : Expressible (fun _ v => GoodOrder (v p) (v r) (v y)) := by
  unfold GoodOrder Forcing.IsTop relates
  firstOrder

theorem descend_order (w : ModelsZF W) (e : Limit.Map W D π) (a : A ∈ W)
    (pw : P ∈ W) (rw' : R ∈ W) (tw : t ∈ W)
    (o : GroundOrder (L D (π A)) (π P) (π R)) (top : Forcing.IsTop (π P) (π R) (π t)) :
    GroundOrder (L W A) P R ∧ Forcing.IsTop P R t := by
  have r : GoodOrder P R t ↔ GoodOrder (π P) (π R) (π t) :=
    (order_code (0 : Fin 3) 1 2).transfer e.elem e.left e.right ![P,R,t]
      (by intro i; fin_cases i; exact pw; exact rw'; exact tw)
  obtain ⟨d,b,h,z⟩ := r.mpr ⟨fun _ t => mem_prod.mp (o.domain t),o.refl,
    fun _ _ _ _ _ _ => o.trans _ _ _,top⟩
  have l : R ⊆ prod P P := fun _ u => mem_prod.mpr (d _ u)
  refine ⟨⟨(old_map w e a pw).mpr o.conditions,(old_map w e a rw').mpr o.order,l,b,?_⟩,z⟩
  exact fun p q s j i => h p (pair_mem_prod.mp (l j)).1 q (pair_mem_prod.mp (l j)).2
    s (pair_mem_prod.mp (l i)).2 j i

end
end VerificationMaster.SmallRange.Prefix
