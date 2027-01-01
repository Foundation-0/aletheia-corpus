import Ising.PaperII.Arithmetic.Kernels.Series
import Ising.PaperII.MagneticField.Overview.Intro

set_option autoImplicit false

/-!
# Paper II, stage P2W: the zero-field pressure is even in `tanh K` (Appendix E, l.14)

"On the bipartite simple cubic lattice the zero-field series is even in `tanh K`."

* `p2W_partitionFn_flip`: on every finite region with free boundary and for every set `σ` of axes,
  the zero-field partition function does not change when the couplings of the axes in `σ` change
  sign. The bijection of the configurations turns over the spins at the sites `x` with
  `Σ_{i ∈ σ} x_i` odd; for `σ` = all axes these sites are one of the two sublattices of the
  bipartite lattice `ℤ³`, and every bond joins the two sublattices.
* `p2W_pressure_flip`, `p2W_isoPressure_neg`: the same for the infinite-volume pressure;
  `ψ(-K) = ψ(K)` for every real `K`.
* `p2W_zeroSeries`: the zero-field series `Σ_k a_k tanh^k K` of the pressure, including the terms
  `log 2 + 3 log cosh K`; `p2W_zeroSeries_hasSum`: it converges to `ψ(K)` for `tanh² K < 1/100`.
* `p2W_even_of_hasSum`: every power series in `tanh K` that represents the zero-field pressure near
  `K = 0` has only even powers, because the pressure is even in `K`.
* `p2W_zero_field_even`: the sentence of the paper, for the pressure and for the part
  `ψ(K) - log 2 - 3 log cosh K`.
-/

open Filter Topology Finset
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Turning over a sublattice -/

/-- The sites `x` of `Λ` with `Σ_{i ∈ σ} x_i` odd. For `σ` = all three axes this is the part of
`Λ` in the odd sublattice of the bipartite lattice `ℤ³`. -/
def p2W_odd (σ : Finset (Fin 3)) (Λ : Finset Site) : Finset Site :=
  Λ.filter fun x ↦ Odd (∑ i ∈ σ, x i)

/-- The sign `-1` on `p2W_odd σ Λ` and `1` elsewhere. -/
theorem p2W_spin_symmDiff (S O : Finset Site) (x : Site) :
    spin (symmDiff S O) x = spin S x * spin O x := by
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ O <;>
    simp [spin, Finset.mem_symmDiff, h1, h2]

/-- A bond in direction `d` with both ends in `Λ` joins two sites of opposite sign if `d ∈ σ`, and
of equal sign otherwise. -/
theorem p2W_bond_sign (σ : Finset (Fin 3)) (Λ : Finset Site) (b : Site × Fin 3)
    (hb : b ∈ bonds Λ) :
    spin (p2W_odd σ Λ) b.1 * spin (p2W_odd σ Λ) (b.1 + unitVec b.2) =
      if b.2 ∈ σ then -1 else 1 := by
  simp only [bonds, mem_filter, mem_product, mem_univ, and_true] at hb
  have hsum : ∑ i ∈ σ, (b.1 + unitVec b.2) i =
      ∑ i ∈ σ, b.1 i + if b.2 ∈ σ then 1 else 0 := by
    simp only [unitVec, Pi.add_apply, sum_add_distrib, Finset.sum_pi_single']
  have h1 : b.1 ∈ p2W_odd σ Λ ↔ Odd (∑ i ∈ σ, b.1 i) := by
    simp [p2W_odd, hb.1]
  have h2 : b.1 + unitVec b.2 ∈ p2W_odd σ Λ ↔
      Odd (∑ i ∈ σ, b.1 i + if b.2 ∈ σ then 1 else 0) := by
    rw [← hsum]
    simp [p2W_odd, hb.2]
  by_cases hσ : b.2 ∈ σ
  · have h3 : Odd (∑ i ∈ σ, b.1 i + 1) ↔ ¬ Odd (∑ i ∈ σ, b.1 i) := by grind
    simp only [hσ, ↓reduceIte, h3] at h2 ⊢
    by_cases h : Odd (∑ i ∈ σ, b.1 i) <;> simp [spin, h1, h2, h]
  · simp only [hσ, ↓reduceIte, add_zero] at h2 ⊢
    by_cases h : Odd (∑ i ∈ σ, b.1 i) <;> simp [spin, h1, h2, h]

/-- **Reversal of the couplings in finite volume.** On every finite region `Λ ⊆ ℤ³` with free
boundary, for every set `σ` of axes, the zero-field partition function is unchanged when `K_d` is
replaced by `-K_d` for the axes `d ∈ σ`. -/
theorem p2W_partitionFn_flip (σ : Finset (Fin 3)) (Λ : Finset Site) (K : Fin 3 → ℝ) :
    partitionFn Λ (fun d ↦ if d ∈ σ then -K d else K d) 0 = partitionFn Λ K 0 := by
  have hO : p2W_odd σ Λ ⊆ Λ := filter_subset _ _
  have hmem : ∀ S ∈ Λ.powerset, symmDiff S (p2W_odd σ Λ) ∈ Λ.powerset := fun S hS ↦ by
    rw [mem_powerset] at hS ⊢
    exact (symmDiff_le_sup (a := S)).trans (Finset.union_subset hS hO)
  refine sum_nbij' (fun S ↦ symmDiff S (p2W_odd σ Λ)) (fun S ↦ symmDiff S (p2W_odd σ Λ))
    hmem hmem (fun S _ ↦ symmDiff_symmDiff_cancel_right _ _)
    (fun S _ ↦ symmDiff_symmDiff_cancel_right _ _) fun S _ ↦ ?_
  rw [boltzmann, boltzmann, zero_mul, zero_mul]
  congr 2
  refine sum_congr rfl fun b hb ↦ ?_
  have h := p2W_bond_sign σ Λ b hb
  rw [p2W_spin_symmDiff, p2W_spin_symmDiff]
  have h1 : K b.2 * (spin S b.1 * spin (p2W_odd σ Λ) b.1) *
      (spin S (b.1 + unitVec b.2) * spin (p2W_odd σ Λ) (b.1 + unitVec b.2)) =
      K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) *
        (spin (p2W_odd σ Λ) b.1 * spin (p2W_odd σ Λ) (b.1 + unitVec b.2)) := by ring
  rw [h1, h]
  split_ifs <;> ring

/-- **The zero-field pressure is even in every coupling**: it is unchanged when `K_d` is replaced
by `-K_d` for the axes `d` in any set `σ`. -/
theorem p2W_pressure_flip (σ : Finset (Fin 3)) (K : Fin 3 → ℝ) :
    pressure (fun d ↦ if d ∈ σ then -K d else K d) 0 = pressure K 0 := by
  simp only [pressure, p2W_partitionFn_flip]

/-- **`ψ(-K) = ψ(K)` for every real `K`**: on the bipartite lattice `ℤ³` the zero-field pressure
of the antiferromagnet is that of the ferromagnet. -/
theorem p2W_isoPressure_neg (K : ℝ) : isoPressure (-K) = isoPressure K := by
  have h := p2W_pressure_flip univ fun _ ↦ K
  simp only [mem_univ, ↓reduceIte] at h
  exact h

/-! ### The zero-field series in `tanh K` -/

/-- A power series in `tanh K` that represents an even function of `K` near `K = 0` has only even
powers. -/
theorem p2W_even_of_hasSum {G : ℝ⟦X⟧} {f : ℝ → ℝ} (hf : ∀ K, f (-K) = f K)
    (hG : ∀ᶠ K in 𝓝 (0 : ℝ),
      HasSum (fun k ↦ PowerSeries.coeff k G * Real.tanh K ^ k) (f K)) (k : ℕ) (hk : Odd k) :
    PowerSeries.coeff k G = 0 := by
  have hc : ContinuousAt Real.artanh 0 := by
    have h1 : Real.artanh = fun x ↦ Real.log √((1 + x) / (1 - x)) := rfl
    rw [h1]
    have h2 : √((1 + (0 : ℝ)) / (1 - 0)) ≠ 0 := by norm_num
    have h3 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have ht : Tendsto Real.artanh (𝓝 0) (𝓝 0) := by
    have h1 := hc.tendsto
    rwa [Real.artanh_zero] at h1
  have hI : ∀ᶠ z in 𝓝 (0 : ℝ), z ∈ Set.Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine p2W_fps_even (f := fun z ↦ f (Real.artanh z)) ?_ ?_ k hk
  · filter_upwards [ht.eventually hG, hI] with z h1 hz
    rwa [Real.tanh_artanh hz] at h1
  · filter_upwards [hI] with z hz
    have h1 : Real.artanh (-z) = -Real.artanh z := by
      rw [← Real.artanh_tanh (-Real.artanh z), Real.tanh_neg, Real.tanh_artanh hz]
    rw [h1, hf]

/-- The zero-field series of the pressure in `z = tanh K`:
`log 2 + 3 log cosh K + F₃(z) = log 2 + Σ_{n ≥ 1} (3/(2n)) z^{2n} + F₃(z)`, where `F₃ = cubAB_F3` is
the library's formal zero-field pressure. -/
def p2W_zeroSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (if k = 0 then Real.log 2 else 0) +
    (if 2 ∣ k then 3 / (k : ℝ) else 0) + ((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ)

/-- `3 log cosh K = Σ_{n ≥ 1} (3/(2n)) tanh^{2n} K` for every real `K`. -/
theorem p2W_log_cosh_hasSum (K : ℝ) :
    HasSum (fun k : ℕ ↦ (if 2 ∣ k then 3 / (k : ℝ) else 0) * Real.tanh K ^ k)
      (3 * Real.log (Real.cosh K)) := by
  have hc := Real.cosh_pos K
  have h1 : 1 - Real.tanh K ^ 2 = (Real.cosh K ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq K]
  have h2 : |Real.tanh K ^ 2| < 1 := by
    have h3 : 0 < 1 - Real.tanh K ^ 2 := by
      rw [h1]
      positivity
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith
  have h4 := (Real.hasSum_pow_div_log_of_abs_lt_one h2).mul_left (3 / 2)
  rw [h1, Real.log_inv, Real.log_pow] at h4
  have h5 : 3 / 2 * - -(((2 : ℕ) : ℝ) * Real.log (Real.cosh K)) =
      3 * Real.log (Real.cosh K) := by
    push_cast
    ring
  rw [h5] at h4
  have hinj : Function.Injective fun n : ℕ ↦ 2 * (n + 1) := fun a b hab ↦ by
    have : 2 * (a + 1) = 2 * (b + 1) := hab
    omega
  refine (hinj.hasSum_iff fun k hk ↦ ?_).1 (h4.congr_fun fun n ↦ ?_)
  · by_cases h6 : 2 ∣ k
    · obtain ⟨n, rfl⟩ := h6
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact absurd ⟨n - 1, by simp only; omega⟩ hk
    · simp [h6]
  · simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, pow_mul]
    push_cast
    field_simp

/-- **The zero-field series converges to the pressure** for `tanh² K < 1/100` (both signs of
`K`). -/
theorem p2W_zeroSeries_hasSum (K : ℝ) (ht : Real.tanh K ^ 2 < 1 / 100) :
    HasSum (fun k ↦ PowerSeries.coeff k p2W_zeroSeries * Real.tanh K ^ k) (isoPressure K) := by
  have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then Real.log 2 else 0) * Real.tanh K ^ k)
      (Real.log 2) := by
    have h := hasSum_single (f := fun k : ℕ ↦ (if k = 0 then Real.log 2 else 0) *
      Real.tanh K ^ k) 0 fun k hk ↦ by simp [hk]
    simpa using h
  have h := (h0.add (p2W_log_cosh_hasSum K)).add (exAQ_taylor_hasSum K ht)
  have hv : Real.log 2 + 3 * Real.log (Real.cosh K) +
      (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K)) = isoPressure K := by ring
  rw [hv] at h
  refine h.congr_fun fun k ↦ ?_
  rw [p2W_zeroSeries, PowerSeries.coeff_mk]
  ring

/-- `tanh² K < 1/100` for all `K` near `0`. -/
theorem p2W_tanh_small : ∀ᶠ K in 𝓝 (0 : ℝ), Real.tanh K ^ 2 < 1 / 100 := by
  have hc : ContinuousAt (fun K : ℝ ↦ Real.tanh K ^ 2) 0 :=
    (hasDerivAt_real_tanh 0).continuousAt.pow 2
  refine hc.eventually_lt continuousAt_const ?_
  simp

/-- **Appendix E, l.14: on the bipartite simple cubic lattice the zero-field series is even in
`tanh K`.**

1. The zero-field pressure satisfies `ψ(-K) = ψ(K)` for every real `K`.
2. For `tanh² K < 1/100` it is the sum of the power series `p2W_zeroSeries` in `tanh K`, and
   `ψ(K) - log 2 - 3 log cosh K` is the sum of the series `F₃ = cubAB_F3`.
3. Every power series in `tanh K` whose sum is `ψ(K)` for all `K` near `0` has zero coefficients at
   the odd powers; so has every power series whose sum is `ψ(K) - log 2 - 3 log cosh K`.
4. In particular the two series of item 2 have only even powers. -/
theorem p2W_zero_field_even :
    (∀ K : ℝ, isoPressure (-K) = isoPressure K) ∧
    (∀ K : ℝ, Real.tanh K ^ 2 < 1 / 100 →
      HasSum (fun k ↦ PowerSeries.coeff k p2W_zeroSeries * Real.tanh K ^ k) (isoPressure K) ∧
      HasSum (fun k ↦ ((PowerSeries.coeff k cubAB_F3 : ℚ) : ℝ) * Real.tanh K ^ k)
        (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K))) ∧
    (∀ G : ℝ⟦X⟧,
      ((∀ᶠ K in 𝓝 (0 : ℝ),
          HasSum (fun k ↦ PowerSeries.coeff k G * Real.tanh K ^ k) (isoPressure K)) ∨
        ∀ᶠ K in 𝓝 (0 : ℝ), HasSum (fun k ↦ PowerSeries.coeff k G * Real.tanh K ^ k)
          (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K))) →
      ∀ k, Odd k → PowerSeries.coeff k G = 0) ∧
    ∀ k, Odd k → PowerSeries.coeff k p2W_zeroSeries = 0 ∧ PowerSeries.coeff k cubAB_F3 = 0 := by
  have h3 : ∀ G : ℝ⟦X⟧,
      ((∀ᶠ K in 𝓝 (0 : ℝ),
          HasSum (fun k ↦ PowerSeries.coeff k G * Real.tanh K ^ k) (isoPressure K)) ∨
        ∀ᶠ K in 𝓝 (0 : ℝ), HasSum (fun k ↦ PowerSeries.coeff k G * Real.tanh K ^ k)
          (isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K))) →
      ∀ k, Odd k → PowerSeries.coeff k G = 0 := by
    rintro G (hG | hG) k hk
    · exact p2W_even_of_hasSum p2W_isoPressure_neg hG k hk
    · refine p2W_even_of_hasSum (f := fun K ↦
        isoPressure K - Real.log 2 - 3 * Real.log (Real.cosh K)) (fun K ↦ ?_) hG k hk
      simp only [p2W_isoPressure_neg, Real.cosh_neg]
  refine ⟨p2W_isoPressure_neg, fun K hK ↦ ⟨p2W_zeroSeries_hasSum K hK, exAQ_taylor_hasSum K hK⟩,
    h3, fun k hk ↦ ⟨h3 _ (Or.inl (p2W_tanh_small.mono p2W_zeroSeries_hasSum)) k hk, ?_⟩⟩
  have h4 := h3 (cubAB_F3.map (algebraMap ℚ ℝ))
    (Or.inr (p2W_tanh_small.mono fun K hK ↦ by simpa using exAQ_taylor_hasSum K hK)) k hk
  simpa using h4

end

end Ising3D
