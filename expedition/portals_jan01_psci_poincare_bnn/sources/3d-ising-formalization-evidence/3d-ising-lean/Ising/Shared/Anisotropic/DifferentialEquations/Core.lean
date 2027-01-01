import Ising.Shared.Anisotropic.DifferentialEquations.Linearise
import Ising.Shared.Anisotropic.DifferentialEquations.PoleLemma
import Ising.Shared.Anisotropic.DifferentialEquations.Vanishing

/-!
# No algebraic differential equation for a series with fresh poles in its layers

`not_satisfiesADE₂_of_fresh_poles`: let `G(q, u) = Σ_n G_n(q) uⁿ` have rational layers `G_n`,
and suppose that for infinitely many primes `r` and every primitive `r`-th root of unity `ζ`
the layers `G_m`, `m < 2r - 1`, are regular at `ζ` while `G_{2r-1}` is not. Then `G` satisfies no
algebraic differential equation `P(δ^a ∂_q^b G) = 0` over `ℂ[q, u]`.

More generally (`eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles`) the jets of `G` are
algebraically independent over every coefficient domain `K` of characteristic `0` inside the
two-variable power series whose elements have rational layers, regular at the roots of unity `ζ`
in question (for instance `K = ℂ[q, u]`, or `ℂ[q, u, (1 - q)⁻¹, (1 - u)⁻¹]`).

Proof. Take a relation `P` of minimal total degree: some separant `∂P/∂y_i` is non-zero and
the non-zero ones do not vanish on the jet of `G` (`exists_relation_with_nonzero_separants`).
Let `Λ` be the least `u`-order of the separant series `D_i` (`exists_least_uLayer_ne_zero`),
`d_i = (D_i)_Λ`, rational series, not all zero, and `J` the largest `b` with some `d_{(a,b)} ≠ 0`.
For a prime `r` with `2r - 1 > Λ` and `n = 2r - 1` the linearised relation reads
`Σ_{b ≤ J} (Σ_a n^a d_{(a,b)}) G_n^{(b)} = (regular at ζ)` with coefficients regular at `ζ`,
and `G_n` has a pole at `ζ`: so `Σ_a n^a d_{(a,J)}` vanishes at `ζ`
(`regSeriesVal_top_separant_eq_zero`). This for infinitely many `r` and all `ζ` forces
`d_{(a,J)} = 0` for all `a` (`eq_zero_of_regSeriesVal_eq_zero`), contradicting the choice of `J`.

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The polynomials in `q, u` embed into the power series. -/
theorem ade_algebraMap_mvPolynomial_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)) := by
  intro a b h
  rw [MvPowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    MvPowerSeries.map_id] at h
  exact MvPolynomial.coe_injective _ _ h

/-- A family of two-variable series, not all zero, has a least `u`-order: an index `Λ` such
that all layers below `Λ` of all members vanish and the `Λ`-th layer of some member does not. -/
theorem exists_least_uLayer_ne_zero {ι : Type*} (D : ι → MvPowerSeries (Fin 2) ℂ)
    (h : ∃ i, D i ≠ 0) :
    ∃ Λ : ℕ, (∀ i, ∀ k < Λ, uLayer k (D i) = 0) ∧ ∃ i, uLayer Λ (D i) ≠ 0 := by
  classical
  have hex : ∃ k, ∃ i, uLayer k (D i) ≠ 0 := by
    obtain ⟨i, hi⟩ := h
    by_contra hc
    refine hi (uLayer_ext fun n ↦ ?_)
    rw [map_zero]
    by_contra hne
    exact hc ⟨n, i, hne⟩
  refine ⟨Nat.find hex, fun i k hk ↦ ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hk ⟨i, hne⟩

/-- Regrouping a sum over pairs `i = (a, b)` by the second component, when the terms with
`b > J` vanish: `Σ_{b ≤ J} (Σ_{i, i.2 = b} x^{i.1} c_i) t_b = Σ_i c_i (x^{i.1} t_{i.2})`. -/
theorem ade_sum_range_sum_filter_snd {B : Type*} [CommRing B] (s : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → B) (x : B) (t : ℕ → B) (J : ℕ) (hJ : ∀ i ∈ s, J < i.2 → c i = 0) :
    ∑ b ∈ Finset.range (J + 1), (∑ i ∈ s.filter (fun i ↦ i.2 = b), x ^ i.1 * c i) * t b =
      ∑ i ∈ s, c i * (x ^ i.1 * t i.2) := by
  classical
  have h1 : ∀ b ∈ Finset.range (J + 1),
      (∑ i ∈ s.filter (fun i ↦ i.2 = b), x ^ i.1 * c i) * t b =
        ∑ i ∈ s, if i.2 = b then c i * (x ^ i.1 * t i.2) else 0 := by
    intro b _
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hib
    · subst hib
      ring
    · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_ite_eq]
  split_ifs with hiJ
  · rfl
  · have hlt : J < i.2 := by
      rw [Finset.mem_range] at hiJ
      omega
    rw [hJ i hi hlt, zero_mul]

variable {K : Type*} [CommRing K] [Algebra K (MvPowerSeries (Fin 2) ℂ)]

/-- **The local step.** Let `P(jet G) = 0`, let all layers below `Λ` of the separant series
`D_i` vanish, put `d_i = (D_i)_Λ`, and let `d_{(a,b)} = 0` for `b > J`. Let `n > Λ` and `ζ` be
such that the layers of the coefficients and the layers `G_m`, `m < n`, are regular at `ζ`,
while `G_n` is rational and not regular at `ζ`. Then `Σ_a n^a d_{(a,J)}` is regular at `ζ` and
vanishes there. -/
theorem regSeriesVal_top_separant_eq_zero (P : MvPolynomial (ℕ × ℕ) K)
    (G : MvPowerSeries (Fin 2) ℂ) (hP : MvPolynomial.aeval (jetFamily G) P = 0) (Λ J n : ℕ)
    (hΛn : Λ < n) (hΛ : ∀ i, ∀ k < Λ, uLayer k (separantSeries P G i) = 0)
    (hJ : ∀ i ∈ P.vars, J < i.2 → uLayer Λ (separantSeries P G i) = 0) (ζ : ℂ)
    (hK : ∀ (c : K) (m : ℕ),
      uLayer m (algebraMap K (MvPowerSeries (Fin 2) ℂ) c) ∈ regSeries ζ)
    (hreg : ∀ m < n, uLayer m G ∈ regSeries ζ) (hrat : uLayer n G ∈ ratSeriesC)
    (hpole : uLayer n G ∉ regSeries ζ) :
    (∑ i ∈ P.vars.filter (fun i ↦ i.2 = J),
        (n : ℂ⟦X⟧) ^ i.1 * uLayer Λ (separantSeries P G i)) ∈ regSeries ζ ∧
      regSeriesVal ζ (∑ i ∈ P.vars.filter (fun i ↦ i.2 = J),
        (n : ℂ⟦X⟧) ^ i.1 * uLayer Λ (separantSeries P G i)) = 0 := by
  have hd : ∀ i, uLayer Λ (separantSeries P G i) ∈ regSeries ζ := fun i ↦
    uLayer_aeval_jetFamily_mem (isDiffSubring_regSeries ζ) Λ (fun c m _ ↦ hK c m) G
      (fun m hm ↦ hreg m (lt_of_le_of_lt hm hΛn)) _ Λ le_rfl
  have he_mem : ∀ b : ℕ, (∑ i ∈ P.vars.filter (fun i ↦ i.2 = b),
      (n : ℂ⟦X⟧) ^ i.1 * uLayer Λ (separantSeries P G i)) ∈ regSeries ζ := fun b ↦
    Subring.sum_mem _ fun i _ ↦
      Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ n) _) (hd i)
  have hlin := linearised_relation_mem (isDiffSubring_regSeries ζ) hK P G hP Λ n hΛn hΛ hreg
  rw [← ade_sum_range_sum_filter_snd P.vars (fun i ↦ uLayer Λ (separantSeries P G i))
    (n : ℂ⟦X⟧) (fun b ↦ iterDeriv b (uLayer n G)) J hJ] at hlin
  exact ⟨he_mem J, regSeriesVal_top_coeff_eq_zero hrat hpole J
    (fun b ↦ ∑ i ∈ P.vars.filter (fun i ↦ i.2 = b),
      (n : ℂ⟦X⟧) ^ i.1 * uLayer Λ (separantSeries P G i)) (fun b _ ↦ he_mem b) hlin⟩

/-- **Algebraic independence of the jets from fresh poles.** Let `K` be a coefficient domain of
characteristic `0` that embeds into the two-variable power series, all of whose elements have
rational layers, and let `G(q, u) = Σ_n G_n(q) uⁿ` have rational layers. Suppose that for every
bound `r₀` there is a prime `r ≥ r₀` such that for every primitive `r`-th root of unity `ζ` the
layers of the elements of `K` and the layers `G_m`, `m < 2r - 1`, are regular at `ζ`, and the
layer `G_{2r-1}` is not. Then the jets `δ^a ∂_q^b G` satisfy no non-trivial polynomial relation
over `K`. -/
theorem eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles [IsDomain K] [CharZero K]
    (hinj : Function.Injective (algebraMap K (MvPowerSeries (Fin 2) ℂ)))
    (hKrat : ∀ (c : K) (m : ℕ),
      uLayer m (algebraMap K (MvPowerSeries (Fin 2) ℂ) c) ∈ ratSeriesC)
    (G : MvPowerSeries (Fin 2) ℂ) (hrat : ∀ n, uLayer n G ∈ ratSeriesC)
    (hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ (c : K) (m : ℕ), uLayer m (algebraMap K (MvPowerSeries (Fin 2) ℂ) c) ∈ regSeries ζ) ∧
      (∀ m < 2 * r - 1, uLayer m G ∈ regSeries ζ) ∧ uLayer (2 * r - 1) G ∉ regSeries ζ)
    (P : MvPolynomial (ℕ × ℕ) K) (hP₀ : MvPolynomial.aeval (jetFamily G) P = 0) : P = 0 := by
  classical
  by_contra hne
  obtain ⟨P, -, hP, ⟨i₀, hi₀⟩, hsep⟩ := exists_relation_with_nonzero_separants hinj
    (jetFamily G) ⟨P, hne, hP₀⟩
  obtain ⟨Λ, hΛ, i₁, hi₁⟩ :=
    exists_least_uLayer_ne_zero (separantSeries P G) ⟨i₀, hsep i₀ hi₀⟩
  have hi₁v : i₁ ∈ P.vars := by
    by_contra hni
    exact hi₁ (by rw [separantSeries_eq_zero_of_notMem_vars G hni, map_zero])
  obtain ⟨iJ, hiJ, hmax⟩ := Finset.exists_max_image
    (P.vars.filter fun i ↦ uLayer Λ (separantSeries P G i) ≠ 0) (fun i ↦ i.2)
    ⟨i₁, Finset.mem_filter.mpr ⟨hi₁v, hi₁⟩⟩
  rw [Finset.mem_filter] at hiJ
  have hJ : ∀ i ∈ P.vars, iJ.2 < i.2 → uLayer Λ (separantSeries P G i) = 0 := by
    intro i hi hlt
    by_contra hne
    exact absurd (hmax i (Finset.mem_filter.mpr ⟨hi, hne⟩)) (not_le.mpr hlt)
  have hd_rat : ∀ i, uLayer Λ (separantSeries P G i) ∈ ratSeriesC := fun i ↦
    uLayer_aeval_jetFamily_mem isDiffSubring_ratSeriesC Λ (fun c m _ ↦ hKrat c m) G
      (fun m _ ↦ hrat m) _ Λ le_rfl
  have hzero := eq_zero_of_regSeriesVal_eq_zero (P.vars.filter fun i ↦ i.2 = iJ.2) Prod.fst
    (by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      exact Prod.ext hij (hi.2.trans hj.2.symm))
    (fun i ↦ uLayer Λ (separantSeries P G i)) (fun i _ ↦ hd_rat i)
    (by
      intro r₀
      obtain ⟨r, hr₀, hr, hζ⟩ := hpole (max r₀ (Λ + 1))
      refine ⟨r, le_trans (le_max_left _ _) hr₀, hr, fun ζ hζr ↦ ?_⟩
      obtain ⟨hKreg, hreg, hnot⟩ := hζ ζ hζr
      have hΛn : Λ < 2 * r - 1 := by
        have := le_trans (le_max_right r₀ (Λ + 1)) hr₀
        omega
      exact regSeriesVal_top_separant_eq_zero P G hP Λ iJ.2 (2 * r - 1) hΛn hΛ hJ ζ hKreg hreg
        (hrat _) hnot)
  exact hiJ.2 (hzero iJ (Finset.mem_filter.mpr ⟨hiJ.1, rfl⟩))

/-- **No algebraic differential equation from fresh poles.** Let `G(q, u) = Σ_n G_n(q) uⁿ` have
rational layers. Suppose that for every bound `r₀` there is a prime `r ≥ r₀` such that for every
primitive `r`-th root of unity `ζ` the layers `G_m`, `m < 2r - 1`, are regular at `ζ` and the
layer `G_{2r-1}` is not. Then `G` satisfies no algebraic differential equation over `ℂ(q, u)`. -/
theorem not_satisfiesADE₂_of_fresh_poles (G : MvPowerSeries (Fin 2) ℂ)
    (hrat : ∀ n, uLayer n G ∈ ratSeriesC)
    (hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ m < 2 * r - 1, uLayer m G ∈ regSeries ζ) ∧ uLayer (2 * r - 1) G ∉ regSeries ζ) :
    ¬ SatisfiesADE₂ G := by
  intro hADE
  obtain ⟨P, hP0, hP⟩ := (satisfiesADE₂_iff_jetFamily G).mp hADE
  refine hP0 (eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles
    ade_algebraMap_mvPolynomial_injective
    (fun c m ↦ uLayer_algebraMap_mem isDiffSubring_ratSeriesC c m) G hrat (fun r₀ ↦ ?_) P hP)
  obtain ⟨r, hr₀, hr, hζ⟩ := hpole r₀
  exact ⟨r, hr₀, hr, fun ζ hζr ↦
    ⟨fun c m ↦ uLayer_algebraMap_mem (isDiffSubring_regSeries ζ) c m, hζ ζ hζr⟩⟩

end Ising3D
