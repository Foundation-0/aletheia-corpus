import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.PowerSeriesSlices

open scoped NNReal ENNReal
open ZilberPinkModular.B

theorem monomial_sumElim_sumExp {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    monoidMonomial (Sum.elim lam x) (sumExp γ β) = monoidMonomial lam γ * monoidMonomial x β := by
  simp only [monoidMonomial, sumExp, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem norm_monoidMonomial_le_wt_toReal {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖monoidMonomial y α‖ ≤ (wt ρ α).toReal := by
  rw [monoidMonomial, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem summable_terms {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : wnorm ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • monoidMonomial y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (norm_monoidMonomial_le_wt_toReal ρ y hy α) (norm_nonneg _)

theorem part_one : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (ρΛ : Λ → ℝ≥0) (ρX : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), wnorm (Sum.elim ρΛ ρX) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (ρΛ i : ℝ)) → (∀ i, ‖x i‖ ≤ (ρX i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monoidMonomial x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ ρΛ ρX f hf lam x hlam hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim ρΛ ρX i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact hlam i
    | inr i => exact hx i
  have hsum := summable_terms (Sum.elim ρΛ ρX) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • monoidMonomial (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = sumExp p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have exists_place_above₆ : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * monoidMonomial x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • monoidMonomial lam γ) * monoidMonomial x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (sumExp γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, monomial_sumElim_sumExp, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise exists_place_above₆

theorem part_two : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (includeLeftSeries (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => sumExp γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [sumExp] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (includeLeftSeries (X := X) a) • monoidMonomial (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => sumExp γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [sumExp, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (includeLeftSeries (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [includeLeftSeries, if_neg h2]
      simp [hc]
  unfold ev evA
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (sumExp γ (0 : X →₀ ℕ)) (includeLeftSeries (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [includeLeftSeries, sumExp, Equiv.apply_symm_apply, if_pos]
  have h0 : monoidMonomial x (0 : X →₀ ℕ) = 1 := by simp [monoidMonomial]
  simp only [hc, monomial_sumElim_sumExp, h0, mul_one]

theorem part_three : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (renameSeriesEquiv e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev evA
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (renameSeriesEquiv e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [renameSeriesEquiv]
    rw [hα]
  have hx : monoidMonomial y (Finsupp.equivCongrLeft (M := ℕ) e α) = monoidMonomial (fun i => y (e i)) α := by
    unfold monoidMonomial
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem B3d_holds : ZilberPinkModular.B.B3d := ⟨part_one, part_two, part_three⟩

end ZilberPinkModular.B.PowerSeriesSlices
