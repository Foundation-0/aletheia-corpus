import Continuum.EventQuotient
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}


/-- The upward statement follows by applying the quotient construction
to the generic that witnesses downward factorization. -/
theorem upward (h : Ground M V) (a' : ModelsZFC A) (u : M ⊆ A) (s' : A ⊆ V) :
    Ground A V := by
  have w := factor h a' u s'
  obtain ⟨_,P,R,G,o,g,e⟩ := factor h a' u s'
  have d : GeneratedModel M V G A := by
    refine ⟨w,s',e.symm ▸ o.generic_mem g,?_⟩
    intro N n v i'
    rw [e]
    exact evaluations_subset (eval_extension M G) n v i'
  exact d.is_ground h o.order.conditions (fun _ i' => g.cond _ i')

theorem intermediate_iff (h : Ground M V) :
    (ModelsZFC A ∧ M ⊆ A ∧ A ⊆ V) ↔ (Ground M A ∧ Ground A V) := by
  exact ⟨fun ⟨m,i',j'⟩ => ⟨factor h m i' j',upward h m i' j'⟩,
    fun ⟨u,v⟩ => ⟨v.1,u.sub,v.sub⟩⟩

theorem below_grounds (h : Ground M V) :
    Below M V x y ↔ ∀ A, Ground A V → M ⊆ A → y ∈ A → x ∈ A :=
  ⟨fun i' A a' l => i' A a'.1 l a'.sub,
    fun i' A a' l s' => i' A (upward h a' l s') l⟩

theorem projected (m : ModelsZFC M) (d : Board M I R K)
    (j' : Region M I R J)
    (g : Generic M (poset M I R K I) (inclusion (poset M I R K I)) G) :
    Ground M (intermediateModel M I R K J G) ∧
    Ground (intermediateModel M I R K J G) (extension M G) :=
  project_factor (d.restricts j') g m
end
end CanonicalContinuum.Intermediate
