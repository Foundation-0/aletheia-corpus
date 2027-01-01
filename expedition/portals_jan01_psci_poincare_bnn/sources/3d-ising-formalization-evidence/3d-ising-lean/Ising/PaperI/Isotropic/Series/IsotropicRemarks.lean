import Ising.Shared.Foundations.CollectedResults

/-!
# Isotropic remarks: the energy and differential algebraicity

Two remarks of the isotropic part of `manuscript/ising_obstructions_combined.tex`.

* `U = -∂_β P` (l.151, l.410). With `z = tanh(βJ)`, `∂_β z = J(1 - z²)`:
  - `combR_energy_formal`: the formal identity `U = -J(1 - z²) P'(z)` between the series
    `artIndepEnergy J` and `artIndepP` (via `(1 - z²) P' = 3z + (1 - z²) H`,
    `combR_isoRemarks_thetaP`);
  - `combR_energy_beta_deriv`: for the physical pressure `ψ = isoPressure`, wherever
    `tanh²(βJ) < 1/100`, the function `β ↦ ψ(βJ)` has derivative
    `-U(tanh(βJ)) = J(3z + (1 - z²) Σ Hₙ zⁿ)`. The pressure series in `x = tanh K` of the
    `K`-derivative files is `P` (`combR_isoRemarks_pressureSeriesC`); the derivative comes from
    termwise differentiation inside the disc `|z| < 1/10` and the chain rule.
* Differential algebraicity versus the transcendence degree of the jet field (l.169):
  `combR_diffAlg_iff_trdeg`. For a derivation `D` of a field `L` of characteristic zero
  preserving a subfield `K`, `h` satisfies a nonzero algebraic differential equation over `K`
  iff `trdeg_K K(h, Dh, D²h, …) < ℵ₀`. Forward direction: the leader `Dᵐ h` of a minimal
  relation is algebraic over the lower jets (`combR_isoRemarks_exists_leader`), and differentiating
  its separable minimal polynomial keeps every higher jet algebraic over `K(h, …, D^{m-1} h)`
  (`combR_isoRemarks_propagate`, via `combA_deriv_mem_of_isAlgebraic`), so the transcendence
  degree is at most `m`. Converse: an algebraically independent sequence of jets has transcendence
  degree `ℵ₀`. This is the one-derivation counterpart of `combA_main_jetGrowth`
  (CombAnisoAuxMain), where two commuting derivations give linear rather than bounded growth of
  the transcendence degree of the dependent jet fields.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- `(1 - z²) P'(z) = 3z + (1 - z²) H(z)`: the derivative of the middle term
`-(3/2) log(1 - z²)` of the pressure, multiplied by `1 - z²`, is `3z`. -/
theorem combR_isoRemarks_thetaP :
    (1 - PowerSeries.X ^ 2 : ℂ⟦X⟧) * PowerSeries.derivative artIndepP =
      3 * PowerSeries.X + (1 - PowerSeries.X ^ 2) * artIndepH := by
  have hdP : PowerSeries.derivative artIndepP = PowerSeries.derivative
      (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artIndepH := by
    rw [artIndepP, map_add, map_add, PowerSeries.derivative_C, zero_add]
    rfl
  rw [hdP, mul_add, artIndep_one_sub_X_sq_mul_derivative_L, map_ofNat]

/-- **The energy as a `β`-derivative, formal identity** (l.151, l.410): with `z = tanh(βJ)` and
`∂_β z = J(1 - z²)`, the internal energy `U = -J(3z + (1 - z²)H)` equals
`-∂_β P = -J(1 - z²) P'(z)`. -/
theorem combR_energy_formal (J : ℂ) :
    artIndepEnergy J =
      -(PowerSeries.C J * (1 - PowerSeries.X ^ 2) * PowerSeries.derivative artIndepP) := by
  rw [artIndepEnergy, mul_assoc, combR_isoRemarks_thetaP]

/-- The internal energy `U(z) = -J(3z + (1 - z²)H(z))` as a real function, `H = F'` summed. -/
def combR_isoEnergy (J z : ℝ) : ℝ :=
  -J * (3 * z + (1 - z ^ 2) * ∑' n : ℕ, ((PowerSeries.coeff n artIndepHQ : ℚ) : ℝ) * z ^ n)

/-- The pressure series `Ψ` in `x = tanh K` (used for the `K`-derivatives of the physical
pressure) is the pressure `P` of the isotropic section. -/
theorem combR_isoRemarks_pressureSeriesC : pressureSeriesC = artIndepP := by
  ext n
  simp only [pressureSeriesC, artIndepP, artIndepF, pressureSeriesX, map_add,
    PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_expand]
  rw [add_assoc]
  congr 1
  by_cases he : Even n
  · have h2 : 2 ∣ n := even_iff_two_dvd.mp he
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [he, h2, hn, ne_eq, not_false_eq_true, and_self, ↓reduceIte, map_add,
        eq_ratCast]
      push_cast
      ring
  · have h2 : ¬ 2 ∣ n := fun h ↦ he (even_iff_two_dvd.mpr h)
    simp [he, h2]

/-- The coefficients of `F(z) = p(z²)` are `O(n³ 10ⁿ)`. -/
theorem combR_isoRemarks_geomBounded_F : GeomBounded artIndepF 10 := by
  refine ⟨24, 3, fun n ↦ ?_⟩
  rw [artIndepF, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m two_pos, eq_ratCast, Complex.norm_ratCast]
    refine (abs_coeff_isotropicSeries_le m).trans (le_of_eq ?_)
    push_cast
    rw [pow_mul]
    norm_num
  · rw [map_zero, norm_zero]
    positivity

/-- `H = F'` has rational coefficients: it is the image of `artIndepHQ`. -/
theorem combR_isoRemarks_H_map : artIndepH = PowerSeries.map (algebraMap ℚ ℂ) artIndepHQ := by
  ext n
  simp only [artIndepH, artIndepHQ, artIndepF, artIndepFQ, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- At a real point the sum of `H` is the real sum `Σ Hₙ zⁿ`. -/
theorem combR_isoRemarks_seriesSum_H (z : ℝ) :
    seriesSum artIndepH (z : ℂ) =
      ((∑' n : ℕ, ((PowerSeries.coeff n artIndepHQ : ℚ) : ℝ) * z ^ n : ℝ) : ℂ) := by
  rw [seriesSum, Complex.ofReal_tsum, combR_isoRemarks_H_map]
  refine tsum_congr fun n ↦ ?_
  simp [PowerSeries.coeff_map]

/-- Inside the disc `|z| < 1/10` the sum of `θΨ = (1 - z²) Ψ'` at a real point is
`3z + (1 - z²) Σ Hₙ zⁿ`. -/
theorem combR_isoRemarks_seriesSum_theta {z : ℝ} (hz : ‖(z : ℂ)‖ * 10 < 1) :
    seriesSum (thetaOp pressureSeriesC) (z : ℂ) =
      ((3 * z + (1 - z ^ 2) * ∑' n : ℕ, ((PowerSeries.coeff n artIndepHQ : ℚ) : ℝ) * z ^ n :
        ℝ) : ℂ) := by
  have hH : GeomBounded artIndepH 10 :=
    geomBounded_derivative (by norm_num) combR_isoRemarks_geomBounded_F
  have h3X : (3 * PowerSeries.X : ℂ⟦X⟧) = ((Polynomial.C 3 * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, map_ofNat]
  have h1X : (1 - PowerSeries.X ^ 2 : ℂ⟦X⟧) = ((1 - Polynomial.X ^ 2 : ℂ[X]) : ℂ⟦X⟧) := by
    simp
  have hp : ∀ q : ℂ[X], GeomBounded (q : ℂ⟦X⟧) 10 :=
    fun q ↦ geomBounded_polynomial q 10 (by norm_num)
  rw [thetaOp, combR_isoRemarks_pressureSeriesC, combR_isoRemarks_thetaP, h3X, h1X,
    seriesSum_add (by norm_num) (hp _) (geomBounded_mul (by norm_num) (hp _) hH) hz,
    seriesSum_mul (by norm_num) (hp _) hH hz, seriesSum_polynomial, seriesSum_polynomial,
    combR_isoRemarks_seriesSum_H]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  ring

/-- **The energy as a `β`-derivative, physical form** (l.151, l.410): where
`tanh²(βJ) < 1/100`, the physical pressure `β ↦ ψ(βJ)` has derivative `-U(tanh(βJ))`, i.e.
`U = -∂_β P`. -/
theorem combR_energy_beta_deriv (J β : ℝ) (hβ : Real.tanh (β * J) ^ 2 < 1 / 100) :
    HasDerivAt (fun b : ℝ ↦ isoPressure (b * J)) (-combR_isoEnergy J (Real.tanh (β * J))) β := by
  have h1 := hasDerivAt_seriesSum_iterate_real_tanh 0 hβ
  rw [Function.iterate_zero_apply, zero_add, Function.iterate_one] at h1
  have hm : HasDerivAt (fun b : ℝ ↦ b * J) J β := by
    simpa using (hasDerivAt_id β).mul_const J
  have h2 := h1.scomp β hm
  have hc : ContinuousAt (fun b : ℝ ↦ Real.tanh (b * J) ^ 2) β :=
    ((hasDerivAt_real_tanh (β * J)).continuousAt.comp (f := fun b : ℝ ↦ b * J)
      hm.continuousAt).pow 2
  have hev : ∀ᶠ b in 𝓝 β, Real.tanh (b * J) ^ 2 < 1 / 100 :=
    hc.eventually_lt continuousAt_const hβ
  have h3 : HasDerivAt (fun b : ℝ ↦ ((isoPressure (b * J) : ℝ) : ℂ))
      (J • seriesSum (thetaOp pressureSeriesC) ((Real.tanh (β * J) : ℝ) : ℂ)) β :=
    h2.congr_of_eventuallyEq
      (hev.mono fun b hb ↦ (seriesSum_pressureSeriesC_tanh (b * J) hb).symm)
  rw [combR_isoRemarks_seriesSum_theta (norm_tanh_mul_lt hβ)] at h3
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β h3
  convert hre using 1
  · funext b
    simp
  · rw [Complex.reCLM_apply, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
      combR_isoEnergy]
    ring

/-- If a sequence `x : ℕ → L` is algebraically dependent over `K`, some `x m` is algebraic over
`K[x 0, …, x (m - 1)]` (the leader of a minimal relation). -/
theorem combR_isoRemarks_exists_leader {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : ℕ → L} (hdep : ¬ AlgebraicIndependent K x) :
    ∃ m : ℕ, IsAlgebraic (Algebra.adjoin K (x '' Set.Iio m)) (x m) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hdep
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  obtain ⟨u, rfl⟩ := ht.exists_finset_coe
  induction u using Finset.induction_on_max with
  | empty =>
    have : IsEmpty (↑(↑(∅ : Finset ℕ) : Set ℕ)) := by simp
    exact algebraicIndependent_empty_type
  | insert a u hlt ihu =>
    have hsub : (↑u : Set ℕ) ⊆ Set.Iio a := fun y hy ↦ hlt y hy
    have htr : Transcendental (Algebra.adjoin K (x '' ↑u)) (x a) := fun halg ↦
      hcon a (combA_isAlgebraic_mono (Set.image_mono hsub) halg)
    rw [Finset.coe_insert]
    exact AlgebraicIndepOn.insert (ihu u.finite_toSet) htr

/-- Separant step for the jets `Dʲ h`: once `Dᵐ h` is algebraic over `K[h, …, D^{m-1} h]`, every
`Dⁿ h` with `n ≥ m` is algebraic over `K[h, …, D^{n-1} h]` (differentiate the separable minimal
polynomial, `combA_deriv_mem_of_isAlgebraic`). -/
theorem combR_isoRemarks_propagate {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero L]
    (D : Derivation ℤ L L) (hK : ∀ k : K, D (algebraMap K L k) ∈ Set.range (algebraMap K L))
    (h : L) {m : ℕ}
    (hm : IsAlgebraic (Algebra.adjoin K ((fun j : ℕ ↦ (⇑D)^[j] h) '' Set.Iio m)) ((⇑D)^[m] h)) :
    ∀ n : ℕ, m ≤ n →
      IsAlgebraic (Algebra.adjoin K ((fun j : ℕ ↦ (⇑D)^[j] h) '' Set.Iio n)) ((⇑D)^[n] h) := by
  set x : ℕ → L := fun j ↦ (⇑D)^[j] h
  have hD : ∀ j, D (x j) = x (j + 1) := fun j ↦ (Function.iterate_succ_apply' _ _ _).symm
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hmn ih =>
    have hmem := combA_deriv_mem_of_isAlgebraic D hK _ ih
    rw [hD] at hmem
    refine combA_isAlgebraic_of_mem_adjoin (IntermediateField.adjoin.mono _ _ _ ?_ hmem)
    rintro z ((⟨j, hj, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩) | rfl)
    · exact ⟨j, Set.mem_Iio.mpr (Nat.lt_succ_of_lt hj), rfl⟩
    · exact ⟨j + 1, Set.mem_Iio.mpr (Nat.succ_lt_succ hj), (hD j).symm⟩
    · exact ⟨n, Set.mem_Iio.mpr (Nat.lt_succ_self n), rfl⟩

/-- **Differential algebraicity versus finite transcendence degree** (l.169): for a derivation
`D` of a field `L` of characteristic zero preserving a subfield `K`, an element `h` satisfies a
nonzero algebraic differential equation over `K` iff `trdeg_K K⟨h⟩ = trdeg_K K(h, Dh, D²h, …)`
is finite. -/
theorem combR_diffAlg_iff_trdeg {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero L]
    (D : Derivation ℤ L L)
    (hK : ∀ k : K, D (algebraMap K L k) ∈ Set.range (algebraMap K L)) (h : L) :
    (∃ P : MvPolynomial ℕ K, P ≠ 0 ∧ MvPolynomial.aeval (fun j : ℕ ↦ (⇑D)^[j] h) P = 0) ↔
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j : ℕ ↦ (⇑D)^[j] h)) <
        Cardinal.aleph0 := by
  set x : ℕ → L := fun j ↦ (⇑D)^[j] h
  have hdep : (∃ P : MvPolynomial ℕ K, P ≠ 0 ∧ MvPolynomial.aeval x P = 0) ↔
      ¬ AlgebraicIndependent K x := by
    rw [algebraicIndependent_iff]
    push Not
    exact ⟨fun ⟨P, h0, h1⟩ ↦ ⟨P, h1, h0⟩, fun ⟨P, h1, h0⟩ ↦ ⟨P, h0, h1⟩⟩
  rw [hdep]
  constructor
  · intro hnot
    obtain ⟨m, hm⟩ := combR_isoRemarks_exists_leader hnot
    have hall : ∀ n, IsAlgebraic (Algebra.adjoin K (x '' Set.Iio m)) (x n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hnm : n < m
        · exact isAlgebraic_algebraMap
            (⟨x n, Algebra.subset_adjoin ⟨n, hnm, rfl⟩⟩ : Algebra.adjoin K (x '' Set.Iio m))
        · refine IsAlgebraic.adjoin_of_forall_isAlgebraic ?_
            (combR_isoRemarks_propagate D hK h hm n (not_lt.mp hnm))
          rintro _ ⟨⟨j, hj, rfl⟩, -⟩
          exact ih j hj
    have h1 := combA_trdeg_le (K := K) (Set.range x) (x '' Set.Iio m)
      (Set.image_subset_range _ _) (by rintro _ ⟨n, rfl⟩; exact hall n)
    have h2 := combA_mk_le_card (K := K) (Set.range x) x (Finset.range m)
    rw [Finset.coe_range] at h2
    exact (h1.trans h2).trans_lt Cardinal.natCast_lt_aleph0
  · intro hfin hind
    set F := IntermediateField.adjoin K (Set.range x)
    let y : ℕ → F := fun j ↦ ⟨x j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have hy : AlgebraicIndependent K y := AlgebraicIndependent.of_comp F.val hind
    have h1 := hy.lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_nat, Cardinal.lift_aleph0] at h1
    exact absurd h1 (not_le.mpr (Cardinal.lift_lt_aleph0.mpr hfin))

end

end Ising3D
