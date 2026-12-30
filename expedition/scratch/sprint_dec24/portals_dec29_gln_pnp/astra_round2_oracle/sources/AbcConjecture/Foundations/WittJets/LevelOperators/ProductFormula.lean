module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Line
import AbcConjecture.Foundations.WittJets.LevelOperators.WordInduction.InductionStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
def gw (D : ℕ) (𝔴 : List (AA p m × Kb p)) : ValuePreservingAut (Ω.Sub Unit) := (𝔴.map fun l => X.gam 0 l.1 D l.2).prod
def pw (D : ℕ) (𝔴 : List (AA p m × Kb p)) : Ω.F := X.gw D 𝔴 • X.ζ (sp (eA 0))
abbrev _root_.AbcFoundations.WittJets.WittWord (p m : ℕ) [Fact p.Prime] (ι : Type) := List (AA p m × (ι → Kb p))
def _root_.AbcFoundations.WittJets.WittWord.at (𝔴 : WittWord p m ι) (i : ι) : List (AA p m × Kb p) := 𝔴.map fun l => (l.1, l.2 i)
def gf (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) : ValuePreservingAut (Ω.Sub Unit) := X.gw D (𝔴.at i)
def pf (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) : Ω.F := X.pw D (𝔴.at i)
theorem gf_append_eq_mul (𝔴 𝔴' : WittWord p m ι) (D : ℕ) (i : ι) : X.gf (𝔴 ++ 𝔴') D i = X.gf 𝔴 D i * X.gf 𝔴' D i := by
  simp [gf, gw, WittWord.at]
theorem wordProduct_append (𝔴 𝔴' : WittWord p m ι) (D : ℕ) (i : ι) : X.pf (𝔴 ++ 𝔴') D i = X.gf 𝔴 D i • X.pf 𝔴' D i := by
  rw [pf, pf, pw, pw, ← mul_smul, ← gf, ← gf, gf_append_eq_mul]
theorem wordProduct_nil (D : ℕ) (i : ι) : X.pf ([] : WittWord p m ι) D i = X.ζ (sp (eA 0)) := one_smul _ _

def _root_.AbcFoundations.WittJets.basisWord (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → Kb p))) : WittWord p m ι := 𝔞.map fun l => (eA l.1, l.2)
section
variable {𝔞 𝔞' : List (ℕ × (ι → Kb p))} (nd : (𝔞.map Prod.fst).Nodup) (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem wordProduct_basisWord_sim_prod : Sim p (X.pf (basisWord p m 𝔞)) fun D i =>
    ofUnit (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.nl l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (sp (eA 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else eA l.1).sum)) := by
  change Sim p _ (WordInduction.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact Sim.of_eq fun D i => by simp [basisWord, wordProduct_nil, WordInduction.rhs, WordInduction.tors, WordInduction.vec]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.gam 0 (eA l.1) D (l.2 i)
    have ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (Sim.of_eq fun D i => ?_).trans (ih.trans (WordInduction.gam_smul_rhs_sim_rhs_cons X h0 ha))
    simp [pf, pw, gw, basisWord, WittWord.at, mul_smul]
theorem wordProduct_basisWord_sim_of_perm (h : 𝔞.Perm 𝔞') : Sim p (X.pf (basisWord p m 𝔞)) (X.pf (basisWord p m 𝔞')) :=
  (X.wordProduct_basisWord_sim_prod nd h0).trans ((Sim.of_eq (WordInduction.rhs_eq_of_perm X h)).trans
    (X.wordProduct_basisWord_sim_prod ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem wordProduct_basisWord_levelFixed : FamilyLevelFixedProperty (X.nl 0) p (X.pf (basisWord p m 𝔞)) := (WordInduction.familyLevelFixedProperty_rhs X h0).sim (X.wordProduct_basisWord_sim_prod nd h0).symm
end
end ExactModuleSystem

end AbcFoundations.WittJets
