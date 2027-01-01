import Continuum.GroundTest
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

theorem self (v : ModelsZFC V) : Geology.Ground V V := by
  let P := ({∅} : Z)
  let R := prod P P
  have a : P ∈ V := v.1.sing v.1.empty
  have b : Base V P R := by
    refine ⟨v.1,a,v.1.product a a,fun _ i => i,fun _ i => pair_mem_prod.mpr ⟨i,i⟩,?_⟩
    exact fun _ _ _ i j => pair_mem_prod.mpr ⟨(pair_mem_prod.mp i).1,(pair_mem_prod.mp j).2⟩
  have e : (∅ : Z) ∈ P := mem_singleton.mpr rfl
  have g : Generic V P R P := by
    refine ⟨⟨_,e⟩,fun _ i => i,fun _ _ _ i _ => i,?_,?_⟩
    · exact fun _ i _ j => ⟨_,e,pair_mem_prod.mpr ⟨e,i⟩,pair_mem_prod.mpr ⟨e,j⟩⟩
    intro D _ d
    obtain ⟨q,r,_⟩ := d.2.1 _ e
    exact ⟨q,d.1 _ r,r⟩
  exact ⟨v,P,R,P,b,g,ZFSet.ext fun _ => ⟨fun i => b.ground g i,
    fun i => evaluations_subset (eval_extension V P) v.1 (fun _ j => j) a i⟩⟩

def Entry (V p x : Z) := ¬ Pass V p ∨ Enumerates V p x

theorem entry_code (i j : ι) : Expressible (fun V v => Entry V (v i) (v j)) :=
  (pass_code i).neg.disj (enumerates_code i j)

/-- One total formula for all transitive ZFC worlds, with no
countability or large-cardinal assumption. Invalid parameters give V. -/
theorem all_worlds :
    ∃ φ : Form (Fin 2), ∀ V, ModelsZFC V → ∀ M,
      Geology.Ground M V ↔ ∃ p ∈ V, M = sectionAt V φ p := by
  obtain ⟨φ,h⟩ := entry_code (0 : Fin 2) 1
  refine ⟨φ,?_⟩
  intro V v
  have at_p (p) (u : p ∈ V) (x) (w : x ∈ V) :
      x ∈ sectionAt V φ p ↔ Entry V p x := by
    rw [sectionAt,mem_sep,and_iff_right w]
    exact h _ v.1.trans (fun _ => False) ![p,x] (by intro i; fin_cases i; exact u; exact w)
  have good (p) (u : p ∈ V) (a : Pass V p) :
      sectionAt V φ p = candidate V p := by
    ext x
    by_cases w : x ∈ V
    · rw [at_p p u _ w,candidate,mem_sep,and_iff_right w]
      exact or_iff_right (not_not.mpr a)
    exact iff_of_false (fun i => w (mem_sep.mp i).1) (fun i => w (mem_sep.mp i).1)
  intro M
  constructor
  · intro e
    obtain ⟨p,u,t'⟩ := present e
    have eq : M = candidate V p := by
      ext x
      rw [candidate,mem_sep,t']
      exact ⟨fun i => ⟨e.sub i,i⟩,And.right⟩
    have a := (pass_iff v.1 u).mpr (eq ▸ e)
    exact ⟨p,u,eq.trans (good p u a).symm⟩
  rintro ⟨p,u,rfl⟩
  by_cases a : Pass V p
  · rw [good p u a]
    exact (pass_iff v.1 u).mp a
  have eq : sectionAt V φ p = V := by
    ext x
    exact ⟨fun i => (mem_sep.mp i).1,fun i => (at_p p u x i).mpr (.inl a)⟩
  rw [eq]
  exact self v

theorem uniform (v : ModelsZFC V) : Uniform V := by
  obtain ⟨φ,w⟩ := all_worlds
  exact ⟨φ,w V v⟩
end
end CanonicalContinuum.Validation
