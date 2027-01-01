import Ising.Shared.Arithmetic.Algebraization.Definitions
import Ising.Shared.Arithmetic.MeromorphicFunctions.Poles
import Ising.Shared.Arithmetic.Algebraization.SiegelAux

/-!
# Proposition 9.3, Stage J (part 2): Siegel's lemma, Cauchy bounds and integrality (Step 5)

Locked statement `artAlg_siegel`: the transcendence argument of the article's proof of
Proposition 9.3, with Lemmas 9.1-9.2 replaced by the plane bound `artAlgSchwarzBound`
(the plane form 9.2′ of Lemma 9.2, `ArtAlgSchwarz.lean`) and the pole clearing of the
coefficients at `0` (`artAlg_pole_clearing` centred at `0`, `ArtAlgSheets.lean`), both taken
as hypotheses. It uses nothing else about `a`.

Proof (Route P, Step 5; `k` is the degree of `P`, `m` the `Y`-degree, `N` the `z`-degree), by
contradiction with the goal. The helpers are in `ArtAlgSiegelAux.lean`.
* Bounds: `f` is geometrically bounded in `ℂ⟦X⟧`, so `‖[zˡ] fʲ‖ ≤ C_* B_*ˡ` for `j ≤ m`, with
  `C_* ≥ 0`, `B_* ≥ 1` depending on `m` only (`artAlgG_geom_pow_unif`).
* Order of choices: `c, C, R₀` (from `artAlgSchwarzBound`), then `m = 2v + 1` with
  `(v + 1) c ≥ 2`, then `C_*, B_*`, then `R = max(R₀, 1, e^{K₁})` so that
  `(v + 1)(c log R - C - 2 m log D - log B_*) ≥ log (R + 1) + 3`, then the clearing data
  `b, Q, B` at radius `R + 1` and `W ≥ sup ‖z^b Q(z)‖` there, then `N` large.
* Unknowns `q_{ij}` (`i ≤ N`, `j ≤ m`), `2T = (N + 1)(m + 1)` of them, `T = (v + 1)(N + 1)`
  equations `dᵐ [zˡ] Σ q_{ij} zⁱ fʲ = 0` (`l < T`, `d = d_T`; integer entries at most
  `E = D^{(T+1)m} C_* B_*ᵀ`). Siegel's lemma (`artAlgG_siegel_box`, exponent exactly `1`)
  gives `q` not all zero with `|q_{ij}| ≤ 2T max(1, E)`.
* `G = Σ q_{ij} zⁱ fʲ ≠ 0` since `f` is not algebraic over `ℂ[X]`
  (`artAlgG_isAlgebraic_of_series`); its order is `t ≥ T` and `γ = [zᵗ] G` has
  `d_tᵐ γ ∈ ℤ \ {0}`, so `1 ≤ D^{(t+1)m} |γ|` (`artAlgG_one_le_of_int`).
* `H(z, Y) = Σ_j β_j(z) Yʲ` with `β_j(z) = (z^b Q(z))ᵐ Σ_i q_{ij} zⁱ` (polynomials, hence
  entire) satisfies `H(z, F(z)) = z^{t + bm} Q(z)ᵐ g₁(z)` near `0`, `g₁(0) = γ`
  (`artAlgG_sum_double`, `artAlgG_factor`), and, writing
  `H = Σ q_{ij} zⁱ (z^b Q)^{m-j} (z^b Q y)ʲ`, `‖H(z, y)‖ ≤ M = 2T · 2T max(1, E) (R+1)ᴺ Vᵐ`
  at the roots over the good points of `closedBall 0 (R + 1)`, `V = max(W, B, 1)`.
* `artAlgSchwarzBound` and `t ≥ T` give
  `T (c log R - C - 2 m log D - log B_*) ≤ 2 log (2T) + K₀ + N log (R + 1)` with `K₀`
  independent of `N`; with `log (N + 1) ≤ N` this forces `N < 2 log 2 + 2 log (v + 1) + K₀`,
  contradicting the choice of `N`.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- **Step 5 of Proposition 9.3 (Siegel, Cauchy, integrality).** A convergent `f ∈ ℚ⟦z⟧` with
common denominators `d_N ≤ D^{N+1}` is algebraic over `ℂ[X]` if, for some coefficient functions
`a_j` (`j < k`), the poles of the roots of `P_z = Yᵏ + Σ a_j(z) Yʲ` can be cleared on every disc
`closedBall 0 R` by some `z^b Q(z)` with `Q(0) = 1`, and the sum `F` of `f` satisfies the plane
bound `artAlgSchwarzBound a F` (Lemma 9.2′). -/
theorem artAlg_siegel (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n)
    {k : ℕ} (a : Fin k → ℂ → ℂ)
    (hclear : ∀ R : ℝ, ∃ (b : ℕ) (Q : ℂ[X]), Q.eval 0 = 1 ∧ ∃ B : ℝ,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ∉ artAlgBad a →
        ∀ y, (artAlgPoly a z).IsRoot y → ‖z ^ b * Q.eval z * y‖ ≤ B)
    (hS : artAlgSchwarzBound a (artMerSum (map (algebraMap ℚ ℂ) f))) :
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
  -- pole clearing at radius `R + 1`
  obtain ⟨b, Q, hQ0, B, hB⟩ := hclear (R + 1)
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ z ^ b * Q.eval z) (by fun_prop)
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = max (max W B) 1 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact le_max_right _ _
  have hWV : W ≤ V := by
    rw [hV]
    exact le_max_of_le_left (le_max_left _ _)
  have hBV : B ≤ V := by
    rw [hV]
    exact le_max_of_le_left (le_max_right _ _)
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
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℂ → ℂ, β = fun j z ↦
      (z ^ b * Q.eval z) ^ m * ∑ i ∈ Finset.range (N + 1), (q i j : ℂ) * z ^ i := ⟨_, rfl⟩
  have hβd : ∀ j, Differentiable ℂ (β j) := fun j ↦ by
    rw [hβ]
    fun_prop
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
  have hMb : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M := by
    intro z hz hzb y hy
    have hz' : ‖z‖ ≤ R + 1 := by simpa using hz
    have hw : ‖z ^ b * Q.eval z‖ ≤ V := (hW z hz).trans hWV
    have hwy : ‖z ^ b * Q.eval z * y‖ ≤ V := (hB z hz hzb y hy).trans hBV
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ‖β j z * y ^ j‖ ≤ (N + 1) * Qb * (R + 1) ^ N * V ^ m := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e1 : β j z * y ^ j = (∑ i ∈ Finset.range (N + 1), (q i j : ℂ) * z ^ i) *
          ((z ^ b * Q.eval z) ^ (m - j) * (z ^ b * Q.eval z * y) ^ j) := by
        rw [hβ]
        dsimp only
        rw [mul_pow (z ^ b * Q.eval z) y j,
          show (z ^ b * Q.eval z) ^ m = (z ^ b * Q.eval z) ^ (m - j) * (z ^ b * Q.eval z) ^ j
            by rw [← pow_add, Nat.sub_add_cancel hjm]]
        ring
      have hs : ‖∑ i ∈ Finset.range (N + 1), (q i j : ℂ) * z ^ i‖ ≤
          (N + 1) * (Qb * (R + 1) ^ N) := by
        refine (norm_sum_le _ _).trans ?_
        have h3 : ∀ i ∈ Finset.range (N + 1), ‖(q i j : ℂ) * z ^ i‖ ≤ Qb * (R + 1) ^ N := by
          intro i hi
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          refine mul_le_mul (hQb ▸ hqb i j) ?_ (by positivity) hQbpos.le
          calc ‖z‖ ^ i ≤ (R + 1) ^ i := pow_le_pow_left₀ (norm_nonneg _) hz' i
            _ ≤ (R + 1) ^ N := pow_le_pow_right₀ (by linarith)
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        exact le_rfl
      rw [e1, norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖∑ i ∈ Finset.range (N + 1), (q i j : ℂ) * z ^ i‖ *
            (‖z ^ b * Q.eval z‖ ^ (m - j) * ‖z ^ b * Q.eval z * y‖ ^ j)
          ≤ ((N + 1) * (Qb * (R + 1) ^ N)) * (V ^ (m - j) * V ^ j) :=
            mul_le_mul hs (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw _)
              (pow_le_pow_left₀ (norm_nonneg _) hwy _) (by positivity)
              (by positivity)) (by positivity) (by positivity)
        _ = (N + 1) * Qb * (R + 1) ^ N * V ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hjm]
            ring
    calc ‖artAlgEval m β z y‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖β j z * y ^ j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), (N + 1) * Qb * (R + 1) ^ N * V ^ m :=
          Finset.sum_le_sum hterm
      _ = M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM]
          have h2 : ((m : ℝ) + 1) * ((N : ℝ) + 1) = 2 * T := by
            have h4 : (m + 1) * (N + 1) = 2 * T := by rw [hcard]; ring
            exact_mod_cast h4
          push_cast
          linear_combination (Qb * (R + 1) ^ N * V ^ m) * h2
  have hHeq : ∀ᶠ z in 𝓝 (0 : ℂ), artAlgEval m β z (artMerSum fc z) =
      z ^ (t + b * m) * (Q.eval z ^ m * g₁ z) := by
    filter_upwards [hGcsum, hg₁eq] with z h1 h2
    have h3 : artAlgEval m β z (artMerSum fc z) = (z ^ b * Q.eval z) ^ m *
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
          (q i j : ℂ) * z ^ i * artMerSum fc z ^ j := by
      rw [artAlgEval, hβ]
      dsimp only
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h3, ← h1, h2]
    ring
  have hgan : AnalyticAt ℂ (fun z ↦ Q.eval z ^ m * g₁ z) 0 :=
    ((Q.differentiable.analyticAt 0).pow m).mul hg₁an
  have hg0 : Q.eval 0 ^ m * g₁ 0 = ((coeff t G : ℚ) : ℂ) := by
    simp only [hQ0, one_pow, one_mul, hg₁0, hGcmap, coeff_map, eq_ratCast]
  have hg0ne : (fun z ↦ Q.eval z ^ m * g₁ z) 0 ≠ 0 := by
    show Q.eval 0 ^ m * g₁ 0 ≠ 0
    rw [hg0]
    exact_mod_cast hγ
  have key := hSb R hRR₀ m β hβd M hMpos hMb (t + b * m) _ hgan hg0ne hHeq
  rw [hg0, Complex.norm_ratCast] at key
  -- arithmetic
  set γr := |((coeff t G : ℚ) : ℝ)| with hγr
  have hγpos : 0 < γr := abs_pos.mpr (Rat.cast_ne_zero.mpr hγ)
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
