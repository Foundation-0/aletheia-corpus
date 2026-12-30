import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelativeDimensionStatements
import AbcConjecture.NumberFields.Calculus.RelativeDimensionLowerBound

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace MirrorEnd
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → Witt p}

omit [Fintype ι] in
theorem eval_mirror_le_dualAnnihilator (x : LatticeWord (Letter ι V)) :
    x.eval (mirror p dep N y) ≤ (aWord p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (mirror p dep N y) ⊔ x'.eval (mirror p dep N y) ≤
      (aWord p dep N y x ⊓ aWord p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (mirror p dep N y) ⊓ x'.eval (mirror p dep N y) ≤
      (aWord p dep N y x ⊔ aWord p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_wordSubmodule_le_perp_mirror_witt (x : LatticeWord (Letter ι V)) :
    (aWord p dep N y x).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype ≤
      annihilatedPolynomials p dep (JetTheory.Kb p) N (x.eval (mirror p dep N y)) := by
  have h := le_iff_perp_le_perp.1 (eval_mirror_le_dualAnnihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (aWord p dep N y x).dualAnnihilator =
      ann p dep (JetTheory.Kb p) N ((aWord p dep N y x).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype) := by
    rw [ann, Submodule.comap_map_eq_of_injective (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).injective_subtype]
  rw [e, perp_ann_eq_inf]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem eval_mirror_t (v : V) (θ : ℝ) :
    (LatticeWord.atom (Letter.t v Finset.univ θ) : LatticeWord (Letter ι V)).eval (mirror p dep N y) =
      ann p dep (JetTheory.Kb p) N (indGt dep (JetTheory.Kb p) (y v) (towerIndicator Finset.univ) (θ * N)) :=
  rfl

end MirrorEnd

open MirrorEnd in
theorem mirrorEnd : MirrorEnd := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N),
      F * Q ∈ annihilatedPolynomials p dep (JetTheory.Kb p) N (x'.eval (mirror p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype) hA
    exact map_wordSubmodule_le_perp_mirror_witt x' hm
  have key := relativeDim_ge_of_eval_ne_zero (N := N) (b := x'.eval (mirror p dep N y)) (θ := θ * N) hF hb
  rw [← eval_mirror_t (N := N) (y := y) v θ] at key
  rw [relDim]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end AbcNumberFields.DegreeFree.Calc
