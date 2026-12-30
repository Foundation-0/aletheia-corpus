import AbcConjecture.NumberFields.Calculus.RelativeDimensionStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem eval_mirror_le_dualAnnihilator₂ (x : LatticeWord (Letter ι V)) :
    x.eval (mir p dep N y) ≤ (WordSpace₂ p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (mir p dep N y) ⊔ x'.eval (mir p dep N y) ≤ (WordSpace₂ p dep N y x ⊓ WordSpace₂ p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (mir p dep N y) ⊓ x'.eval (mir p dep N y) ≤ (WordSpace₂ p dep N y x ⊔ WordSpace₂ p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_wordSubmodule_le_perp_mirror (x : LatticeWord (Letter ι V)) :
    (WordSpace₂ p dep N y x).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype ≤
      annihilatedPolynomials p dep (JetTheory.Kb p) N (x.eval (mir p dep N y)) := by
  have h := le_iff_perp_le_perp.1 (eval_mirror_le_dualAnnihilator₂ (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (WordSpace₂ p dep N y x).dualAnnihilator =
      ann p dep (JetTheory.Kb p) N ((WordSpace₂ p dep N y x).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype) := by
    rw [ann, Submodule.comap_map_eq_of_injective (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).injective_subtype]
  rw [e, perp_ann_eq_inf]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem relativeDim_ge_of_eval_ne_zero {b : Submodule K (TruncatedDistribution p dep K N)} {F : O K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weightedDegreeLT p dep K 1 θ, F * Q ∈ annihilatedPolynomials p dep K N b) :
    (Module.finrank K (weightedDegreeLT p dep K 1 θ) : ℝ) ≤ relativeFinrank (ann p dep K N (indGt dep K z (towerIndicator Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : towerIndicator (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [towerIndicator]
  have := finrank_le_rel (a := ann p dep K N (indGt dep K z (towerIndicator Finset.univ) θ)) (b := b)
    (M := (weightedDegreeLT p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [perp_ann_eq_inf, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : tr dep K z Q ∈ weightedDegreeGT p dep K 1 θ := indGt_of_mul hF h2
      have h4 := tr_dLt (fun _ => zero_le_one) z hQ
      have h5 : tr dep K z Q = 0 := by
        by_contra h6
        obtain ⟨a, ha⟩ := support_nonempty.2 h6
        exact lt_asymm (mem_dGt.1 h3 a ha) (mem_dLt.1 h4 a ha)
      have h7 := tr_add (-z) z Q
      rw [h5, map_zero, neg_add_cancel, tr_zero] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relativeFinrank, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem eval_mirror_full_letter {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (LatticeWord.atom (Letter.t v Finset.univ θ) : LatticeWord (Letter ι V)).eval (mir p dep N y) =
      ann p dep (JetTheory.Kb p) N (indGt dep (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (y v)) (towerIndicator Finset.univ) (θ * N)) :=
  rfl

theorem c1e : C1e := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N),
      F * Q ∈ annihilatedPolynomials p dep (JetTheory.Kb p) N (x'.eval (mir p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype) hA
    exact map_wordSubmodule_le_perp_mirror x' hm
  have key := relativeDim_ge_of_eval_ne_zero (N := N) (b := x'.eval (mir p dep N y)) (θ := θ * N) hF hb
  rw [← eval_mirror_full_letter (N := N) (y := y) v θ] at key
  rw [dr]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end AbcNumberFields.BlockC
