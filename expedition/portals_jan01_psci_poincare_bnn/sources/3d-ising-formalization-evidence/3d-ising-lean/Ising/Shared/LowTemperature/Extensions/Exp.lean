import Ising.Shared.LowTemperature.Extensions.Log

/-!
# The low-temperature obstruction, supplements: the exponential of a convergent double series

If `G` is the absolutely convergent sum of `φ ∈ ℂ⟦q, u⟧` on a polydisc and `ψ` has the
coefficients `[q^e] ψ = Σ_k [q^e] φ^k / k!`, then `exp ∘ G` is the absolutely convergent sum of
`ψ` there (`lowTX_DSOn_exp`). The double family `[q^e] φ^k / k! · x^e` is absolutely summable
over `(k, e)`: its `k`-th row sums to at most `M^k / k!`, `M = Σ_e |[q^e] φ| |x^e|`
(`lowTX_tsum_norm_pow_le`), so the sums by rows (`Σ_k G^k / k! = exp G`) and by columns agree.

Applied to the reduced pressure: `exp ∘ F` is the sum of the formal normalized partition function
`lowTC_partition = exp f` on the polydisc of radius `ρ` (`lowTX_DSOn_partition`).
-/

open Filter Topology

namespace Ising3D

/-- A convergent double series on a polydisc converges on every smaller polydisc. -/
theorem lowTX_DSOn_mono {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r r' : ℝ}
    (h : lowTA_DSOn φ G r) (hr : r' ≤ r) : lowTA_DSOn φ G r' :=
  fun x hx ↦ h x ⟨hx.1.trans_le hr, hx.2.trans_le hr⟩

/-- The constant `1`. -/
theorem lowTX_DSOn_one (r : ℝ) : lowTA_DSOn 1 (fun _ ↦ 1) r := by
  have h := lowTA_DSOn_coe 1 r
  simpa using h

/-- Constants. -/
theorem lowTX_DSOn_const (c : ℂ) (r : ℝ) :
    lowTA_DSOn (MvPowerSeries.C c) (fun _ ↦ c) r := by
  have h := lowTA_DSOn_coe (MvPolynomial.C c) r
  simpa using h

/-- Powers of a convergent double series. -/
theorem lowTX_DSOn_pow {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (h : lowTA_DSOn φ G r) (k : ℕ) : lowTA_DSOn (φ ^ k) (fun x ↦ G x ^ k) r := by
  induction k with
  | zero => simpa using lowTX_DSOn_one r
  | succ k ih =>
    rw [pow_succ]
    convert lowTA_DSOn_mul ih h using 1
    funext x
    rw [Pi.mul_apply, pow_succ]

/-- Affine combinations `a + b G`. -/
theorem lowTX_DSOn_affine {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (h : lowTA_DSOn φ G r) (a b : ℂ) :
    lowTA_DSOn (MvPowerSeries.C a + MvPowerSeries.C b * φ) (fun x ↦ a + b * G x) r := by
  convert lowTA_DSOn_add (lowTX_DSOn_const a r) (lowTA_DSOn_mul (lowTX_DSOn_const b r) h)
    using 1

/-- **Majorant for powers.** `Σ_e |[q^e] φ^k| |x^e| ≤ (Σ_e |[q^e] φ| |x^e|)^k`. -/
theorem lowTX_tsum_norm_pow_le {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (h : lowTA_DSOn φ G r) {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc r) (k : ℕ) :
    ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
      (∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0 fun e he ↦ by simp [MvPowerSeries.coeff_one, he]]
    simp
  | succ k ih =>
    set f : (Fin 2 →₀ ℕ) → ℝ := fun e ↦
      ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖ with hf
    set g : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖
      with hg
    have hfs : Summable f := (lowTX_DSOn_pow h k x hx).1
    have hgs : Summable g := (h x hx).1
    have hhs := (lowTX_DSOn_pow h (k + 1) x hx).1
    have hterm : ∀ e : Fin 2 →₀ ℕ,
        ‖MvPowerSeries.coeff e (φ ^ (k + 1)) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, f p.1 * g p.2 := by
      intro e
      have he : MvPowerSeries.coeff e (φ ^ (k + 1)) * x.1 ^ e 0 * x.2 ^ e 1 =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
            (MvPowerSeries.coeff p.1 (φ ^ k) * x.1 ^ p.1 0 * x.2 ^ p.1 1) *
              (MvPowerSeries.coeff p.2 φ * x.1 ^ p.2 0 * x.2 ^ p.2 1) := by
        rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
        ring
      rw [he]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_mul_le _ _))
    have hfg : Summable fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ f p.1 * g p.2 :=
      Summable.mul_of_nonneg hfs hgs (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
    have hprod := hfs.tsum_mul_tsum_eq_tsum_sum_antidiagonal hgs hfg
    have hsum2 : Summable fun e : Fin 2 →₀ ℕ ↦
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, f p.1 * g p.2 :=
      summable_sum_mul_antidiagonal_of_summable_mul hfg
    calc ∑' e, ‖MvPowerSeries.coeff e (φ ^ (k + 1)) * x.1 ^ e 0 * x.2 ^ e 1‖
        ≤ ∑' e, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, f p.1 * g p.2 :=
          hhs.tsum_le_tsum hterm hsum2
      _ = (∑' e, f e) * ∑' e, g e := hprod.symm
      _ ≤ (∑' e, g e) ^ k * ∑' e, g e :=
          mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ = (∑' e, g e) ^ (k + 1) := (pow_succ _ _).symm

/-- **The exponential of a convergent double series.** If `G` is the sum of `φ` on the polydisc
and `[q^e] ψ = Σ_k [q^e] φ^k / k!`, then `exp ∘ G` is the sum of `ψ`. -/
theorem lowTX_DSOn_exp {φ ψ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r)
    (hψ : ∀ e, HasSum (fun k : ℕ ↦ MvPowerSeries.coeff e (φ ^ k) / (k.factorial : ℂ))
      (MvPowerSeries.coeff e ψ)) :
    lowTA_DSOn ψ (fun x ↦ Complex.exp (G x)) r := by
  intro x hx
  set M : ℝ := ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖ with hM
  set t : ℕ × (Fin 2 →₀ ℕ) → ℂ := fun p ↦
    MvPowerSeries.coeff p.2 (φ ^ p.1) / (p.1.factorial : ℂ) * x.1 ^ p.2 0 * x.2 ^ p.2 1
    with ht
  have heq : ∀ k e, t (k, e) =
      MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1 / (k.factorial : ℂ) := by
    intro k e
    simp only [ht]
    ring
  have hk : ∀ k : ℕ, Summable (fun e ↦ ‖t (k, e)‖) ∧
      HasSum (fun e ↦ t (k, e)) (G x ^ k / (k.factorial : ℂ)) := by
    intro k
    obtain ⟨h1, h2⟩ := lowTX_DSOn_pow hφ k x hx
    refine ⟨?_, ?_⟩
    · simp_rw [heq, norm_div, Complex.norm_natCast]
      exact h1.div_const _
    · simp_rw [heq]
      exact h2.div_const _
  have hrow : ∀ k : ℕ, ∑' e, ‖t (k, e)‖ ≤ M ^ k / (k.factorial : ℝ) := by
    intro k
    have h := lowTX_tsum_norm_pow_le hφ hx k
    calc ∑' e, ‖t (k, e)‖ = (∑' e : Fin 2 →₀ ℕ,
          ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖) / (k.factorial : ℝ) := by
          rw [← tsum_div_const]
          refine tsum_congr fun e ↦ ?_
          rw [heq, norm_div, Complex.norm_natCast]
      _ ≤ M ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right h (by positivity)
  have hnorm : Summable fun p ↦ ‖t p‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun k ↦ (hk k).1, (Real.summable_pow_div_factorial M).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow⟩
  have hsum : HasSum t (Complex.exp (G x)) := by
    have h1 := hnorm.of_norm.hasSum.prod_fiberwise fun k ↦ (hk k).2
    have h2 : HasSum (fun k : ℕ ↦ G x ^ k / (k.factorial : ℂ)) (Complex.exp (G x)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (G x)
    rw [h2.unique h1]
    exact hnorm.of_norm.hasSum
  have hswap : HasSum (fun p : (Fin 2 →₀ ℕ) × ℕ ↦ t (p.2, p.1)) (Complex.exp (G x)) :=
    (Equiv.prodComm (Fin 2 →₀ ℕ) ℕ).hasSum_iff.2 hsum
  have hnorm' : Summable fun p : (Fin 2 →₀ ℕ) × ℕ ↦ ‖t (p.2, p.1)‖ :=
    (Equiv.prodComm (Fin 2 →₀ ℕ) ℕ).summable_iff.2 hnorm
  have he : ∀ e : Fin 2 →₀ ℕ, HasSum (fun k ↦ t (k, e))
      (MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1) := by
    intro e
    have h := ((hψ e).mul_right (x.1 ^ e 0)).mul_right (x.2 ^ e 1)
    simpa only [ht] using h
  have hS := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hnorm'
  refine ⟨hS.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ ?_,
    hswap.prod_fiberwise he⟩
  rw [← (he e).tsum_eq]
  exact norm_tsum_le_tsum_norm (hS.1 e)

/-- The coefficients of `exp f` mapped to `ℂ`: `[q^e] exp f = Σ_k [q^e] f^k / k!` (a finite
sum). -/
theorem lowTX_hasSum_coeff_partition (e : Fin 2 →₀ ℕ) :
    HasSum (fun k : ℕ ↦ MvPowerSeries.coeff e
        ((MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ^ k) / (k.factorial : ℂ))
      (MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition)) := by
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero
    (lowTC_constantCoeff_of_pos lowTC_freeEnergy_pos)
  have hfin := PowerSeries.coeff_subst_finite ha (PowerSeries.exp ℚ) e
  rw [Function.HasFiniteSupport] at hfin
  have hval := PowerSeries.coeff_subst ha (PowerSeries.exp ℚ) e
  rw [finsum_eq_sum _ hfin] at hval
  have hterm : ∀ k : ℕ, MvPowerSeries.coeff e
      ((MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ^ k) / (k.factorial : ℂ) =
      ((PowerSeries.coeff k (PowerSeries.exp ℚ) • MvPowerSeries.coeff e (lowT_freeEnergy ^ k) :
        ℚ) : ℂ) := by
    intro k
    rw [← map_pow, lowTX_coeff_map, PowerSeries.coeff_exp, smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast]
    ring
  simp_rw [hterm]
  rw [lowTX_coeff_map, lowTC_partition, hval, Rat.cast_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
    rw [hk, Rat.cast_zero]

/-- **`exp ∘ F` is the sum of `exp f`** on the open polydisc of radius `ρ`. -/
theorem lowTX_DSOn_partition :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition)
      (fun x ↦ Complex.exp (lowTA_F x)) lowTA_rho :=
  lowTX_DSOn_exp lowTA_DSOn_F lowTX_hasSum_coeff_partition

end Ising3D
