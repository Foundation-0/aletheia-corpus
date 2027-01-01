import Foundations.AmbientTest
import Foundations.Preservation
import UniversalDet.LimitRowFormula
import UniversalDet.SeedPermit

/-! A uniform first-order formula for the cardinal test used in
Definition 2.1. All quantified graphs and truth tables are internal. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Order Search.Code.Listing Limit.Hierarchy Magidor Preserve
variable {M H d : Z} {δ κ : Ord}

def Check (M w d H : Z) :=
  ∀ k ∈ M, d ∈ k → OrdinalTest k → ∀ t ∈ M, (∀ z ∈ M, z ∈ t ↔ z = k ∨ z ∈ k) →
    ∀ Q ∈ M, Value M k Q → ∀ Y ∈ M, Value M t Y → ∀ a ∈ Q, Candidate M d w H Y a

def Test (M d : Z) := OrdinalTest d ∧ Rows.Initial M d ∧
  ∃ w ∈ M, Seed.Omega w ∧ w ∈ d ∧ ∃ H ∈ M, History M H d ∧ Check M w d H

theorem candidate {ι : Type} (d w h y a : ι) :
    Expressible (fun W v => Candidate W (v d) (v w) (v h) (v y) (v a)) := by
  unfold Candidate
  iterate 3 apply Expressible.bounded
  iterate 2 apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.bound
  iterate 6
    apply Expressible.conj
    · firstOrder
  apply Simulation.test_code

theorem check_code {ι : Type} (w d h : ι) :
    Expressible (fun W v => Check W (v w) (v d) (v h)) := by
  unfold Check
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · unfold OrdinalTest; firstOrder
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  iterate 2
    apply Expressible.univ
    apply Expressible.impl
    · apply code_value
  apply Expressible.boundedAll
  apply candidate

theorem code {ι : Type} (d : ι) : Expressible (fun W v => Test W (v d)) := by
  unfold Test
  apply Expressible.conj
  · unfold OrdinalTest; firstOrder
  apply Expressible.conj (Rows.initial_code _)
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (code_history _ _)
  apply check_code

theorem sound (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (h : Test M δ.toZFSet) :
    SupercompactIn M δ := by
  obtain ⟨_,card,w,hw,ow,big,H,_,hist,check⟩ := h
  obtain rfl := Seed.omega_iff.mp ow
  refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp big,(Rows.initial_iff hd).mp card,?_⟩
  intro κ lt hk a ha
  have hs : (κ+1).toZFSet ∈ M := by rw [Ordinal.toZFSet_add_one]; exact m.adjoin hk hk
  obtain ⟨hq,vq⟩ := built m hk
  obtain ⟨hy,vy⟩ := built m hs
  have c := check _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    (ordinal_iff.mpr (isOrdinal_toZFSet _)) _ hs (by
      intro z _; rw [Ordinal.toZFSet_add_one,mem_insert_iff]) _ hq vq _ hy vy _ ha
  have space : Simulation.Space M (rankIn M (κ+1)) ∈ M := m.power _ (m.product hw hy)
  exact decode m m.trans (fun _ k => k) hd hw (correct m.trans hist) lt hy ha space c

end
end UniversalDet.Foundations.CardinalCode
