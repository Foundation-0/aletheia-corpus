import Ising.Shared.Arithmetic.Algebraization.Siegel
import Ising.PaperI.Arithmetic.Algebraization.Denominators

/-!
# `prop:arith` from a Schwarz bound on the covering surface: the arithmetic core

`manuscript/ising_obstructions_combined.tex`, proof of Proposition `prop:arith`, l.2492-2562.
The manuscript builds integer polynomials `Q_n(z, Y) = Σ q_{ij} zⁱ Yʲ` vanishing to high order
along the germ `f` (Siegel's lemma, eq. `eq:aux-ord`, `eq:aux-height`), bounds the leading
coefficient `a` of `Q_n(z, f)` from below by integrality (eq. `eq:aux-lower`), and from above
by `lem:green` applied to `h_n = Q_R(π)^m Q_n(π, υ)` on the surface of `lem:cover`:

`D^{-m(t+1)} ≤ |a| ≤ M ht(Q_n) Rⁿ B_R^m e^{-(t + mb) r_R}`, `r_R ≥ c log R - C`.

This file isolates the surface input as a proposition and proves the arithmetic part:

* `combQX_SurfaceSchwarz F`: the upper bound of the display, for the germ `F`. For every large
  `R` there are a pole-clearing polynomial `Q_R(z) = z^b Q(z)`, `Q(0) = 1`, and a bound `V`
  (the manuscript's `B_R`) such that, whenever `Q_R(z)^m Σ q_{ij} zⁱ F(z)ʲ = z^τ g(z)` near `0`,
  `|g(0)| ≤ (Σ |q_{ij}|) (R + 1)^N V^m e^{-τ (c log R - C)}`. (The manuscript has
  `M ht(Q_n) ≥ Σ |q_{ij}|` and `Rⁿ`; the radius `R + 1` comes from the open neighbourhood of
  `closure S_R` required by `combRS_lem_green`.)
* `combQX_arith_core`: a convergent `f ∈ ℚ⟦z⟧` with denominators `d_N ≤ D^{N+1}` whose sum
  satisfies `combQX_SurfaceSchwarz` is algebraic over `ℂ[z]`. The proof is the manuscript's
  (l.2499-2561): Siegel's lemma `artAlgG_siegel_box`, integrality `artAlgG_one_le_of_int`, the
  choice of `m`, then `R`, then `N`. It follows the library's `artAlg_siegel` line by line,
  with the plane bound `artAlgSchwarzBound` replaced by `combQX_SurfaceSchwarz`.

The surface input `combQX_SurfaceSchwarz` is derived from Lemmas `lem:cover` and `lem:green`
in `CombQXArithSurf.lean`; the proposition is assembled in `CombQXMain.lean`. Everything in
this file is proved.
-/

set_option autoImplicit false

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- **The Schwarz bound on the covering surface, read at the germ** (l.2529-2541). For the
germ `F` at `0`: there are `c > 0`, `C`, `R₀` such that for every `R ≥ R₀` there are a
pole-clearing polynomial `Q_R(z) = z^b Q(z)` with `Q(0) = 1` and a constant `V ≥ 1` with the
following property. If `q_{ij}` (`i ≤ N`, `j ≤ m`) are complex numbers and
`Q_R(z)^m Σ_{i,j} q_{ij} zⁱ F(z)ʲ = z^τ g(z)` near `0` with `g` analytic at `0`, then
`|g(0)| ≤ (Σ_{i,j} |q_{ij}|) (R + 1)^N V^m e^{-τ (c log R - C)}`. -/
def combQX_SurfaceSchwarz (F : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∃ (b : ℕ) (Q : ℂ[X]) (V : ℝ), Q.eval 0 = 1 ∧ 1 ≤ V ∧
      ∀ (N m : ℕ) (q : ℕ → ℕ → ℂ) (τ : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 →
        (∀ᶠ z in 𝓝 (0 : ℂ), (z ^ b * Q.eval z) ^ m *
            ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
              q i j * z ^ i * F z ^ j = z ^ τ * g z) →
        ‖g 0‖ ≤ (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), ‖q i j‖) *
          (R + 1) ^ N * V ^ m * Real.exp (-(τ : ℝ) * (c * Real.log R - C))

/-- **The arithmetic core of `prop:arith`** (l.2499-2561: Siegel's lemma, Cauchy bounds,
integrality, and the choice of `m`, `R`, `n`). A convergent `f ∈ ℚ⟦z⟧` with common denominators
`d_N ≤ D^{N+1}` whose sum satisfies the surface bound `combQX_SurfaceSchwarz` is algebraic over
`ℂ[z]`. -/
theorem combQX_arith_core (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n)
    (hS : combQX_SurfaceSchwarz (artMerSum (map (algebraMap ℚ ℂ) f))) :
    IsAlgebraic ℂ[X] (map (algebraMap ℚ ℂ) f) := by
  classical
  by_contra halg
  set fc : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) f with hfc
  have hgeo : artMerGeom fc := artAlgG_geom_of_summable f hρ hconv
  obtain ⟨c, hc, C₀, R₀, hSb⟩ := hS
  -- the `Y`-degree `m = 2v + 1`, with `(v + 1) c ≥ 2`
  obtain ⟨v, hv⟩ : ∃ v : ℕ, 2 ≤ ((v : ℝ) + 1) * c := by
    obtain ⟨v, hv⟩ := exists_nat_gt (2 / c)
    refine ⟨v, ?_⟩
    rw [div_lt_iff₀ hc] at hv
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * v + 1 := ⟨_, rfl⟩
  obtain ⟨Cs, Bs, hCs, hBs, hpow⟩ := artAlgG_geom_pow_unif hgeo m
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set LD := Real.log D with hLDdef
  set LB := Real.log Bs with hLBdef
  have hLD : 0 ≤ LD := Real.log_nonneg hD1
  have hLB : 0 ≤ LB := Real.log_nonneg hBs
  -- the radius `R`
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ,
      K₁ = Real.log 2 + 3 + ((v : ℝ) + 1) * (C₀ + 2 * m * LD + LB) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max (max R₀ 1) (Real.exp K₁) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact le_max_of_le_left (le_max_right _ _)
  have hRR₀ : R₀ ≤ R := by
    rw [hR]
    exact le_max_of_le_left (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hLR : K₁ ≤ Real.log R := by
    rw [← Real.log_exp K₁]
    exact Real.log_le_log (Real.exp_pos _) (by rw [hR]; exact le_max_right _ _)
  have hLR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hLR1 : Real.log (R + 1) ≤ Real.log 2 + Real.log R := by
    rw [← Real.log_mul (by norm_num) hRpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hLR10 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  set lam : ℝ := c * Real.log R - C₀ with hlam
  have hkey1 : Real.log (R + 1) + 3 ≤ ((v : ℝ) + 1) * (lam - 2 * m * LD - LB) := by
    have h1 : 2 * Real.log R ≤ ((v : ℝ) + 1) * c * Real.log R :=
      mul_le_mul_of_nonneg_right hv hLR0
    rw [hlam]
    linarith
  -- pole clearing on the surface at radius `R`
  obtain ⟨b, Q, V, hQ0, hV1, hSb'⟩ := hSb R hRR₀
  -- the `z`-degree `N`
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ,
      K₀ = 2 * m * LD + Real.log (max 1 Cs) + m * Real.log V := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.log 2 + 2 * Real.log ((v : ℝ) + 1) + K₀)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (v + 1) * (N + 1) := ⟨_, rfl⟩
  have hcard : 2 * T = (N + 1) * (m + 1) := by
    rw [hT, hm]
    ring
  -- the integer matrix `dᵐ [zˡ] zⁱ fʲ`
  obtain ⟨d, hd0, hdD, hdint⟩ := hden T
  have hent : ∀ l i j, ∃ e : ℤ, l ≤ T → j ≤ m →
      (d : ℚ) ^ m * coeff l (X ^ i * f ^ j) = e := by
    intro l i j
    by_cases h : l ≤ T ∧ j ≤ m
    · obtain ⟨e, he⟩ := RingHom.mem_range.mp (artAlgG_int_coeff_term f d T hdint h.2 i h.1)
      exact ⟨e, fun _ _ ↦ by rw [← he, eq_intCast]⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose e he using hent
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (D : ℝ) ^ ((T + 1) * m) * (Cs * Bs ^ T) := ⟨_, rfl⟩
  have heE : ∀ l < T, ∀ i ≤ N, ∀ j ≤ m, |(e l i j : ℝ)| ≤ E := by
    intro l hl i _ j hj
    have h1 := congrArg (fun x : ℚ ↦ (x : ℝ)) (he l i j hl.le hj)
    push_cast at h1
    rw [← h1, abs_mul, abs_pow, Nat.abs_cast, hE]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdD) m
    · rw [coeff_X_pow_mul']
      split_ifs with hi
      · have h2 := hpow j hj (l - i)
        rw [hfc, ← map_pow, coeff_map, eq_ratCast, Complex.norm_ratCast] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBs (by omega)) hCs)
      · rw [Rat.cast_zero, abs_zero]
        positivity
  obtain ⟨q, hq0, hqb, hqeq⟩ := artAlgG_siegel_box T N m hcard e E heE
  -- the series `G = Σ q_{ij} zⁱ fʲ` vanishes to order `t ≥ T`
  set G := artAlgG_series f N m q with hGdef
  have hGlow : ∀ l < T, coeff l G = 0 := by
    intro l hl
    have h1 : (d : ℚ) ^ m * coeff l G = ((∑ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (m + 1), e l i j * q i j : ℤ) : ℚ) := by
      rw [hGdef, artAlgG_coeff_series, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← he l i j hl.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      ring
    rw [hqeq l hl, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by exact_mod_cast hd0.ne'))
  have hG0 : G ≠ 0 := fun h ↦ halg (artAlgG_isAlgebraic_of_series f N m q hq0 h)
  have hex : ∃ l, coeff l G ≠ 0 := by
    by_contra h
    push Not at h
    exact hG0 (PowerSeries.ext fun n ↦ by rw [h n, map_zero])
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hex := ⟨_, rfl⟩
  have hγ : coeff t G ≠ 0 := by
    rw [ht]
    exact Nat.find_spec hex
  have hbelow : ∀ l < t, coeff l G = 0 := fun l hl ↦ by
    by_contra h
    exact Nat.find_min hex (ht ▸ hl) h
  have htT : T ≤ t := by
    by_contra h
    push Not at h
    exact hγ (hGlow t h)
  -- integrality of the leading coefficient `γ = [zᵗ] G`
  obtain ⟨d', hd'0, hd'D, hd'int⟩ := hden t
  have hlow := artAlgG_one_le_of_int hγ hd'0 hd'D
    (artAlgG_int_coeff_series f d' t hd'int N m q le_rfl)
  -- the analytic side
  obtain ⟨hGcgeo, hGcsum⟩ := artAlgG_sum_double hgeo N m (fun i j ↦ (q i j : ℂ))
  set Gc := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
    C ((q i j : ℂ)) * X ^ i * fc ^ j with hGc
  have hGcmap : Gc = map (algebraMap ℚ ℂ) G := by
    rw [hGc, hGdef, artAlgG_series]
    simp only [map_sum, map_mul, map_pow, map_X, map_intCast, hfc]
  have hGcbelow : ∀ l < t, coeff l Gc = 0 := fun l hl ↦ by
    rw [hGcmap, coeff_map, hbelow l hl, map_zero]
  obtain ⟨g₁, hg₁an, hg₁0, hg₁eq⟩ := artAlgG_factor hGcgeo hGcbelow
  obtain ⟨Qb, hQb⟩ : ∃ Qb : ℝ, Qb = 2 * T * max 1 E := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * T * Qb * (R + 1) ^ N * V ^ m := ⟨_, rfl⟩
  have hTpos : (0 : ℝ) < T := by
    rw [hT]
    positivity
  have hmaxE : 0 < max 1 E := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hQbpos : 0 < Qb := by
    rw [hQb]
    positivity
  have hMpos : 0 < M := by
    rw [hM]
    have : 0 < V := by linarith
    positivity
  have hHeq : ∀ᶠ z in 𝓝 (0 : ℂ), (z ^ b * Q.eval z) ^ m *
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
        ((q i j : ℤ) : ℂ) * z ^ i * artMerSum fc z ^ j =
      z ^ (t + b * m) * (Q.eval z ^ m * g₁ z) := by
    filter_upwards [hGcsum, hg₁eq] with z h1 h2
    rw [← h1, h2]
    ring
  have hgan : AnalyticAt ℂ (fun z ↦ Q.eval z ^ m * g₁ z) 0 :=
    ((Q.differentiable.analyticAt 0).pow m).mul hg₁an
  have hg0 : Q.eval 0 ^ m * g₁ 0 = ((coeff t G : ℚ) : ℂ) := by
    simp only [hQ0, one_pow, one_mul, hg₁0, hGcmap, coeff_map, eq_ratCast]
  have key0 := hSb' N m (fun i j ↦ ((q i j : ℤ) : ℂ)) (t + b * m) _ hgan hHeq
  have hsumq : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), ‖((q i j : ℤ) : ℂ)‖ ≤
      2 * T * Qb := by
    have h3 : ∀ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (m + 1), ‖((q i j : ℤ) : ℂ)‖ ≤ (m + 1) * Qb := by
      intro i _
      have h4 : ∀ j ∈ Finset.range (m + 1), ‖((q i j : ℤ) : ℂ)‖ ≤ Qb := by
        intro j _
        rw [Complex.norm_intCast]
        exact hQb ▸ hqb i j
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      exact le_rfl
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((N : ℝ) + 1) * ((m : ℝ) + 1) = 2 * T := by
      exact_mod_cast hcard.symm
    push_cast
    nlinarith [h2, hQbpos]
  set γr := |((coeff t G : ℚ) : ℝ)| with hγr
  have hγpos : 0 < γr := abs_pos.mpr (Rat.cast_ne_zero.mpr hγ)
  have key : Real.log γr ≤ Real.log M - ((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀) := by
    have hV0 : 0 < V := by linarith
    have h5 : γr ≤ M * Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀)) := by
      have h6 : ‖(fun z ↦ Q.eval z ^ m * g₁ z) 0‖ = γr := by
        show ‖Q.eval 0 ^ m * g₁ 0‖ = γr
        rw [hg0, Complex.norm_ratCast]
      rw [← h6]
      refine key0.trans ?_
      rw [hM]
      have hpos : 0 ≤ (R + 1) ^ N * V ^ m *
          Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀)) := by positivity
      calc (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), ‖((q i j : ℤ) : ℂ)‖) *
            (R + 1) ^ N * V ^ m * Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀))
          = (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), ‖((q i j : ℤ) : ℂ)‖) *
            ((R + 1) ^ N * V ^ m *
              Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀))) := by ring
        _ ≤ 2 * T * Qb * ((R + 1) ^ N * V ^ m *
              Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀))) :=
            mul_le_mul_of_nonneg_right hsumq hpos
        _ = 2 * T * Qb * (R + 1) ^ N * V ^ m *
              Real.exp (-((t + b * m : ℕ) : ℝ) * (c * Real.log R - C₀)) := by ring
    have h7 := Real.log_le_log hγpos h5
    rw [Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
    linarith
  -- arithmetic
  have hlow' : -(((t : ℝ) + 1) * m * LD) ≤ Real.log γr := by
    have h1 := Real.log_le_log one_pos hlow
    rw [Real.log_one, Real.log_mul (by positivity) hγpos.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogM : Real.log M ≤ 2 * Real.log (2 * T) + (((T : ℝ) + 1) * m * LD +
      Real.log (max 1 Cs) + T * LB) + N * Real.log (R + 1) + m * Real.log V := by
    have hE1 : max 1 E ≤ (D : ℝ) ^ ((T + 1) * m) * (max 1 Cs * Bs ^ T) := by
      have h1 : 1 ≤ (D : ℝ) ^ ((T + 1) * m) := one_le_pow₀ hD1
      have h2 : 1 ≤ max 1 Cs * Bs ^ T :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hBs)
      refine max_le (by nlinarith) ?_
      rw [hE]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    have hlE : Real.log (max 1 E) ≤
        ((T : ℝ) + 1) * m * LD + Real.log (max 1 Cs) + T * LB := by
      have hC1 : 0 < max 1 Cs := lt_of_lt_of_le one_pos (le_max_left _ _)
      have h3 := Real.log_le_log hmaxE hE1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC1.ne' (by positivity),
        Real.log_pow, Real.log_pow] at h3
      push_cast at h3
      linarith
    have hV0 : 0 < V := by linarith
    rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hQb, Real.log_mul (by positivity) hmaxE.ne']
    linarith
  have hTr : (T : ℝ) = ((v : ℝ) + 1) * ((N : ℝ) + 1) := by
    rw [hT]
    push_cast
    ring
  have hlog2T : Real.log (2 * T) ≤ Real.log 2 + Real.log ((v : ℝ) + 1) + N := by
    rw [hTr, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N + 1 by positivity)
    linarith
  have hmu : 0 < lam - 2 * m * LD - LB := by
    by_contra h
    push Not at h
    have : ((v : ℝ) + 1) * (lam - 2 * m * LD - LB) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hmLD : 0 ≤ (m : ℝ) * LD := mul_nonneg (Nat.cast_nonneg _) hLD
  have hlam0 : 0 ≤ lam := by linarith
  have h_a : 0 ≤ (b : ℝ) * m * lam := mul_nonneg (by positivity) hlam0
  have h_b : (T : ℝ) * (lam - m * LD) ≤ t * (lam - m * LD) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htT) (by linarith)
  have h_c : ((N : ℝ) + 1) * (Real.log (R + 1) + 3) ≤ T * (lam - 2 * m * LD - LB) := by
    rw [hTr, mul_comm ((v : ℝ) + 1), mul_assoc]
    exact mul_le_mul_of_nonneg_left hkey1 (by positivity)
  push_cast at key
  have hLC : 0 ≤ Real.log (max 1 Cs) := Real.log_nonneg (le_max_left _ _)
  linarith

end Ising3D
