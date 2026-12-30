import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.DimensionCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

noncomputable section

theorem count_le {l : ℂ} (Λ : Lat l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → Pol →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (hcurve : ∀ x, ∀ i ∈ J, Φ x (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (wt' : Fin m → ℕ)
    (hμw : ∀ ν, Finsupp.weight wt' (μ ν) < w)
    (hgood : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ MonomialFiltration J N, ∀ x, t x - Φ x q ∈ WeightedOrderIdeal₂ wt' w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : Pol →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, hcurve p.1 i hi, mul_zero, map_zero]
  have hOm : ∀ q ∈ MonomialFiltration J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (red J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (MonomialFiltration J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (red J N n)) := by
      rw [MonomialFiltration, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (red J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := hgood fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have hv : Ψ q = v := by
      funext p
      obtain ⟨x, ν0⟩ := p
      have h1 := hqt x (μ ν0) (hμw ν0)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ ν0) (Φ x q) = v (x, ν0)
      rw [← h1, map_sum, Finset.sum_eq_single ν0]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← hv]
    exact hOm q hq
  have := finrank_red_le J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : Lat l) {m : ℕ}

def good (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (wt' : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ MonomialFiltration J N, ∀ γ ∈ Γ, t γ - Phi Λ u (p1 + γ) q ∈ WeightedOrderIdeal₂ wt' W

section Good

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (wt' : Fin m → ℕ) (W : ℕ)

theorem good_add (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : good Λ u p1 Γ J N wt' W t1) (h2 : good Λ u p1 Γ J N wt' W t2) :
    good Λ u p1 Γ J N wt' W (t1 + t2) := by
  obtain ⟨q1, hq1, e1⟩ := h1
  obtain ⟨q2, hq2, e2⟩ := h2
  refine ⟨q1 + q2, Submodule.add_mem _ hq1 hq2, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem good_zero : good Λ u p1 Γ J N wt' W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem good_sum {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, good Λ u p1 Γ J N wt' W (t a)) : good Λ u p1 Γ J N wt' W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero Λ u p1 Γ J N wt' W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact good_add Λ u p1 Γ J N wt' W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem good_congr (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : good Λ u p1 Γ J N wt' W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : good Λ u p1 Γ J N wt' W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end Good

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
