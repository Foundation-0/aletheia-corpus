import Ising.Shared.Anisotropic.NormalForms.Jet
import Ising.Shared.Anisotropic.NormalForms.Sine
import Ising.Shared.Anisotropic.NormalForms.Normal

/-!
# Auxiliary lemmas of the anisotropic section in the manuscript's own form

Collects, under the manuscript's labels, the lemmas of the section "Anisotropic differential
transcendence" and of the appendix "The product formula for tree amplitudes" that the library
reaches by other routes:

* `aniso:jet-growth` — `combA_main_jetGrowth` (`CombAnisoAuxJet.lean`);
* `aniso:tree-amplitude`, eq. `aniso:product-formula-main` — `combA_main_treeAmplitude`
  (`CombAnisoAuxCherry.lean`, `CombAnisoAuxTreeGraph.lean`, `CombAnisoAuxTree.lean`);
* eq. `aniso:sine` and the uniform sign `(-1)^{r-1}` — `combA_main_sine`
  (`CombAnisoAuxSine.lean`);
* `aniso:residue-formula` — `combA_logLam_residue_formula` (`CombAnisoAuxResidue.lean`);
* eq. `aniso:positive-residue` — `combA_main_positiveResidue`;
* `aniso:normal`, `aniso:ends` — `combA_resonant_normal_form`, `combA_minimal_transition`
  (`CombAnisoAuxNormal.lean`, with `CombAnisoAuxNormal*.lean`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- **Lemma `aniso:jet-growth`.** Let `K ⊆ L` be fields of characteristic zero with commuting
derivations `D₁ = δ`, `D₂ = ∂_q` of `L` preserving `K`, and `h ∈ L`. If `h` satisfies a nonzero
algebraic partial differential equation over `K`, then `trdeg_K K(J_N(h)) = O(N)`; otherwise
`trdeg_K K(J_N(h)) = (N + 1)(N + 2) / 2` for every `N`. -/
theorem combA_main_jetGrowth {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero L]
    (D₁ D₂ : Derivation ℤ L L) (hcomm : ∀ y, D₁ (D₂ y) = D₂ (D₁ y))
    (hK₁ : ∀ k : K, D₁ (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (hK₂ : ∀ k : K, D₂ (algebraMap K L k) ∈ Set.range (algebraMap K L)) (h : L) :
    (combA_SatisfiesPDE K D₁ D₂ h → ∃ C : ℕ, ∀ N : ℕ,
        Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ h N)) ≤
          ((C * (N + 1) : ℕ) : Cardinal)) ∧
      (¬ combA_SatisfiesPDE K D₁ D₂ h → ∀ N : ℕ,
        Algebra.trdeg K (IntermediateField.adjoin K (combA_jetSet D₁ D₂ h N)) =
          (((N + 1) * (N + 2) / 2 : ℕ) : Cardinal)) :=
  ⟨combA_jetGrowth_dependent D₁ D₂ hcomm hK₁ hK₂ h,
    fun hP N ↦ combA_jetGrowth_independent D₁ D₂ h hP N⟩

/-- **Lemma `aniso:tree-amplitude`.** Let `J` be an all-odd spanning tree of a set `S` of `2r`
sites, all of degree `1` or `3`, and `ζ` a primitive `r`-th root of unity. With `b_b(v)` the
number of sites of the component of `J ∖ {v}` through the bond `b` at the trivalent site `v` and
`t_b(v) = (b_b(v) + 1)/2`:
`a_J(ζ) = ∏_{v trivalent} -2 (1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})`; moreover
`1 ≤ t_b(v) ≤ r - 1`, `Σ_b t_b(v) = r + 1`, and each denominator is non-zero. -/
theorem combA_main_treeAmplitude {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) :
    ratEval ζ (bondAmp J) =
        ∏ v ∈ S.filter (fun v ↦ bondDegree J v = 3),
          -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
            (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) ∧
      ∀ v ∈ S, bondDegree J v = 3 →
        (∀ b ∈ combA_incident J v, 1 ≤ ((combA_branch J v b).card + 1) / 2 ∧
          ((combA_branch J v b).card + 1) / 2 ≤ r - 1 ∧
          1 - ζ ^ (((combA_branch J v b).card + 1) / 2) ≠ 0) ∧
        ∑ b ∈ combA_incident J v, ((combA_branch J v b).card + 1) / 2 = r + 1 := by
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  refine ⟨combA_treeAmp_product hζ hJ hS hdeg, fun v hv hv3 ↦ ?_⟩
  obtain ⟨h1, h2⟩ := combA_branch_t_bounds hJ hS hdeg3 (Finset.mem_filter.2 ⟨hv, hv3⟩)
  exact ⟨fun b hb ↦ ⟨(h1 b hb).2.1, (h1 b hb).2.2,
    combA_treeAmp_denom_ne_zero hζ hJ hS hdeg hv hv3 hb⟩, h2⟩

/-- **Eq. `aniso:sine` and the uniform sign.** At `ζ_r = e^{2πi/r}` (`r ≥ 2`) every local factor
of the product formula is `-sin(π/r) / (2 ∏_a sin(π t_a/r)) < 0`, and the amplitude of an
all-odd tree on `2r` sites with degrees `1` or `3` is real with sign `(-1)^{r-1}`. -/
theorem combA_main_sine {r : ℕ} (hr : 2 ≤ r) {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) :
    (∀ v ∈ S, bondDegree J v = 3 →
      -2 * (1 - Complex.exp (2 * Real.pi * Complex.I / r)) /
          ∏ b ∈ combA_incident J v, (1 - Complex.exp (2 * Real.pi * Complex.I / r) ^
            (((combA_branch J v b).card + 1) / 2)) =
        ((-Real.sin (Real.pi / r) / (2 * ∏ b ∈ combA_incident J v,
          Real.sin (Real.pi / r * (((combA_branch J v b).card + 1) / 2 : ℕ))) : ℝ) : ℂ) ∧
      -Real.sin (Real.pi / r) / (2 * ∏ b ∈ combA_incident J v,
          Real.sin (Real.pi / r * (((combA_branch J v b).card + 1) / 2 : ℕ))) < 0) ∧
      ∃ ρ : ℝ, ratEval (Complex.exp (2 * Real.pi * Complex.I / r)) (bondAmp J) = ρ ∧
        0 < (-1) ^ (r - 1) * ρ := by
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  refine ⟨fun v hv hv3 ↦ ?_, combA_treeAmp_sign hr hJ hS hdeg⟩
  have hvt : v ∈ combA_trivalent J S := Finset.mem_filter.2 ⟨hv, hv3⟩
  obtain ⟨h1, h2⟩ := combA_branch_t_bounds hJ hS hdeg3 hvt
  exact combA_sine_factor hr (combA_incident J v) (fun b ↦ ((combA_branch J v b).card + 1) / 2)
    hv3 h2 fun b hb ↦ ⟨(h1 b hb).2.1, (h1 b hb).2.2⟩

/-- **Eq. `aniso:positive-residue`.** For `r ≥ 2`, `(1 - q^r) T_{2r-1}` and
`(1 - q^r) R_{r,r-1}` are regular at `ζ_r = e^{2πi/r}` with real values
`ρ_T ≥ ρ_R ≥ 4^{r-1}/r⁴ > 0` there; moreover `(1 - q^r) T_{2r-1}` has a real value
`≥ 4^{r-1}/r⁴` at every primitive `r`-th root of unity. -/
theorem combA_main_positiveResidue {r : ℕ} (hr : 2 ≤ r) (RT RR : RatFunc ℚ)
    (hT : (RT : ℚ⸨X⸩) = ((transverseCoeff (2 * r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hRR : (RR : ℚ⸨X⸩) = ((slice htFreeEnergy r (r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (∃ ρT ρR : ℝ,
        ratEval (Complex.exp (2 * Real.pi * Complex.I / r))
            ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * RT) = ρT ∧
          ratEval (Complex.exp (2 * Real.pi * Complex.I / r))
            ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * RR) = ρR ∧
          ρR ≤ ρT ∧ (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ 4 ≤ ρR) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * RT ∈ regAt ζ ∧
          ∃ ρ : ℝ, ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * RT) = ρ ∧
            (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ 4 ≤ ρ :=
  ⟨(combA_positive_residue hr RT RR hT hRR).2.2,
    fun _ hζ ↦ combA_transverseCoeff_residue_ge hr hζ RT hT⟩

end Ising3D
