import UniversalDet.OmegaFormula

/-! The set of all internal subsets in the trace is defined over W from κ alone. -/
namespace UniversalDet.Omega
noncomputable section
open ZFSet
variable {W S : Z} {κ : Ord} {ι : Type}

def subsets (W : Z) (κ : Ord) := κ.toZFSet.powerset ∩ W

def traceSet (W : Z) (κ : Ord) := (subsets W κ).sep (Trace W κ)

theorem mem_subsets : S ∈ subsets W κ ↔ S ⊆ κ.toZFSet ∧ S ∈ W := by
  rw [subsets,mem_inter,mem_powerset]

theorem mem_traceSet : S ∈ traceSet W κ ↔ S ∈ subsets W κ ∧ Trace W κ S := mem_sep

theorem Big.subsets_mem (b : Big W κ) (m : ModelsZF W) : subsets W κ ∈ W :=
  m.power _ b.card.1

theorem traceSet_mem (m : ModelsZF W) (b : Big W κ) : traceSet W κ ∈ W := by
  have e : Trace W κ = Test W κ.toZFSet := funext fun _ => propext (test_iff b).symm
  rw [traceSet,e]
  exact (test_code (some (0 : Fin 1)) none).sep m (b.subsets_mem m) (fun _ => κ.toZFSet)
    (fun _ => b.card.1)

def Defines (W K F : Z) : Prop := ∀ S ∈ W, S ∈ F ↔ (∀ x ∈ S, x ∈ K) ∧ Test W K S

theorem defines_code (k f : ι) : Expressible (fun W v => Defines W (v k) (v f)) := by
  unfold Defines
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  apply Expressible.conj
  · firstOrder
  · apply test_code

theorem defines_iff (m : ModelsZF W) (b : Big W κ) (h : S ∈ W) :
    Defines W κ.toZFSet S ↔ S = traceSet W κ := by
  have atPoint (X : Z) (hx : X ∈ W) :
      X ∈ traceSet W κ ↔ (∀ x ∈ X, x ∈ κ.toZFSet) ∧ Test W κ.toZFSet X := by
    rw [mem_traceSet,mem_subsets,and_iff_left hx,test_iff b]
    exact and_congr ⟨fun s _ k => s k,fun s _ k => s _ k⟩ Iff.rfl
  constructor
  · intro e
    ext x
    by_cases hx : x ∈ W
    · exact (e x hx).trans (atPoint x hx).symm
    · exact iff_of_false (fun k => hx (m.trans _ h k))
        (fun k => hx (m.trans _ (traceSet_mem m b) k))
  · rintro rfl
    exact atPoint

theorem traceSet_od (m : ModelsZF W) (b : Big W κ) : OD W (traceSet W κ) := by
  obtain ⟨p,code⟩ := defines_code (some (0 : Fin 1)) none
  let v := fun _ : Fin 1 => κ.toZFSet
  have hv : InModel W v := fun _ => b.card.1
  refine ⟨traceSet_mem m b,1,p,v,hv,fun _ => isOrdinal_toZFSet _,?_⟩
  intro S h
  exact (code W m.trans (fun _ => False) (bindVar S v) (hv.cons h)).trans (defines_iff m b h)

end
end UniversalDet.Omega
