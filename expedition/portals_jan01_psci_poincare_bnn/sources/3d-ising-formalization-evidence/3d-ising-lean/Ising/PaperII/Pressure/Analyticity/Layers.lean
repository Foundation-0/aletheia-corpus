import Ising.PaperII.DifferentialAlgebra.Layers.Magnetization
import Ising.PaperII.Arithmetic.Supports.Definitions
import Ising.PaperII.Pressure.Analyticity.LogPoly
import Ising.Shared.MagneticField.Isotropic.Main
import Ising.PaperII.Moments.Tori.Lattice
import Ising.PaperII.ClosedForms.Moments.Row

/-!
# Paper II, stage P2M: the normalised partition function at zero field, coefficient by coefficient

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C
(`appendices/C-series-expansions.tex`) l.75-86. With plus boundary conditions the normalised
partition function of a cube of side `L` is `Q_{LLL}(t, y) = Σ_{S ⊆ Λ_L} t^{|S|} y^{|∂S|/2}`
(`exAH_QV (lowT_cube L)`, a polynomial in `t` over `ℤ[y]`; `3|S| - e(S) = |∂S|/2`).

* `p2M_half_eq`: `3|S| - e(S) = |∂S|/2 ≤ 3|S|`;
* `p2M_Q1 L = Q_{LLL}(1, y) ∈ ℤ[y]`; `p2M_Q1_eq`, `p2M_Q1_aeval`; `p2M_Qbox_cube`: the polynomial
  `Q_{abc}` of stage P2J at `a = b = c = L`;
* `p2M_layer L s = [y^s] log Q_{LLL}(1, y) ∈ ℚ`, the coefficient of the formal logarithm;
* `p2M_layer_eq`: "we can set `t = 1` separately in each coefficient": `[y^s] log Q_{LLL}(1, y)` is
  `Σ_n [t^n y^s] log Q_{LLL}(t, y)`, a sum over `n ≤ s³` (only `27 n² ≤ s³` contributes);
* `p2M_layer_tendsto`: `L^{-3} [y^s] log Q_{LLL}(1, y) → C_s^*(1)`, where
  `C_s^*(t) = [y^s] f(t, y) ∈ ℚ[t]` is `p2Q_magLayer s`;
* `p2M_Cstar_eq`: `C_s^*(1) = -Σ_{m=1}^{⌊(s/3)^{3/2}⌋} [y^s] G_m/m`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

set_option autoImplicit false

namespace Ising3D

/-! ### The exponent `3|S| - e(S)` -/

/-- `e(S) + |∂S|/2 = 3|S|` for a finite set `S ⊆ ℤ³`: the exponent `3|S| - e(S)` of
(eq:model-Q) is half the number of boundary bonds. -/
theorem p2M_half_eq (S : Finset Site) :
    (bonds S).card + isoFld_half S = 3 * S.card ∧ 3 * S.card - (bonds S).card = isoFld_half S := by
  have hdir : ∀ i : Fin 3, ((bonds S).filter fun b ↦ b.2 = i).card +
      (lowTG_exits (unitVec i) S).card = S.card := by
    intro i
    have h1 : ((bonds S).filter fun b ↦ b.2 = i).card =
        (S.filter fun v ↦ v + unitVec i ∈ S).card := by
      refine Finset.card_bij' (fun b _ ↦ b.1) (fun v _ ↦ (v, i)) ?_ ?_ ?_ ?_
      · rintro ⟨v, j⟩ hb
        rw [Finset.mem_filter, mem_bonds_iff] at hb
        obtain ⟨⟨h1, h2⟩, rfl⟩ := hb
        exact Finset.mem_filter.2 ⟨h1, h2⟩
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact Finset.mem_filter.2 ⟨mem_bonds_iff.2 hv, rfl⟩
      · rintro ⟨v, j⟩ hb
        rw [Finset.mem_filter] at hb
        rw [← hb.2]
      · intro v _
        rfl
    rw [h1, lowTG_exits]
    exact Finset.card_filter_add_card_filter_not _
  have hsum : (bonds S).card = ∑ i : Fin 3, ((bonds S).filter fun b ↦ b.2 = i).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have h0 := hdir 0
  have h1 := hdir 1
  have h2 := hdir 2
  rw [Fin.sum_univ_three] at hsum
  rw [isoFldG_half_eq_exits]
  omega

/-! ### `Q_{LLL}(1, y)` -/

/-- The polynomial `Q_{abc}` of appendix A at `a = b = c = L` is the polynomial of the cube
`Λ_L = [0, L)³` used here. -/
theorem p2M_Qbox_cube (L : ℕ) : p2J_Qbox L L L = exAH_QV (lowT_cube L) := by
  have h : (![L, L, L] : Fin 3 → ℕ) = fun _ ↦ L := by
    funext i
    fin_cases i <;> rfl
  rw [p2J_Qbox, h, lowT_cube]

/-- `Q_{LLL}(1, y) ∈ ℤ[y]`: the normalised plus-boundary partition function of the cube of side
`L` at zero field (`t = 1`). -/
noncomputable def p2M_Q1 (L : ℕ) : ℤ[X] := (exAH_QV (lowT_cube L)).eval 1

/-- `Q_{LLL}(1, y) = Σ_{S ⊆ Λ_L} y^{|∂S|/2}`. -/
theorem p2M_Q1_eq (L : ℕ) :
    p2M_Q1 L = ∑ S ∈ (lowT_cube L).powerset, (Polynomial.X : ℤ[X]) ^ isoFld_half S := by
  rw [p2M_Q1, exAH_QV, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.eval_monomial, one_pow, mul_one, (p2M_half_eq S).2]

/-- The value of `Q_{LLL}(1, y)` at a point of a commutative ring. -/
theorem p2M_Q1_aeval {R : Type*} [CommRing R] (L : ℕ) (w : R) :
    Polynomial.aeval w (p2M_Q1 L) = ∑ S ∈ (lowT_cube L).powerset, w ^ isoFld_half S := by
  rw [p2M_Q1_eq, map_sum]
  simp only [map_pow, Polynomial.aeval_X]

/-- `|∂S|/2 = 0` only for `S = ∅`. -/
theorem p2M_half_pos (S : Finset Site) (hS : S.Nonempty) : 1 ≤ isoFld_half S := by
  have h1 := isoFld_card_sq_le S
  have h2 : 1 ≤ S.card := hS.card_pos
  by_contra h
  have h0 : isoFld_half S = 0 := by omega
  rw [h0] at h1
  have h3 : 1 ≤ S.card ^ 2 := Nat.one_le_pow _ _ h2
  omega

/-- `Q_{LLL}(1, 0) = 1`. -/
theorem p2M_Q1_coeff_zero (L : ℕ) : (p2M_Q1 L).coeff 0 = 1 := by
  rw [p2M_Q1_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · rw [Polynomial.coeff_X_pow]
    simp [isoFld_half, lowT_bdry]
  · intro S _ hS
    have := p2M_half_pos S (Finset.nonempty_of_ne_empty hS)
    rw [Polynomial.coeff_X_pow]
    have h : ¬ 0 = isoFld_half S := by omega
    simp only [h, ↓reduceIte]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- `deg Q_{LLL}(1, y) ≤ 3L³`. -/
theorem p2M_Q1_natDegree_le (L : ℕ) : (p2M_Q1 L).natDegree ≤ 3 * L ^ 3 := by
  rw [p2M_Q1_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  refine (Polynomial.natDegree_X_pow_le _).trans ((isoFldY_half_le S).trans ?_)
  have h := Finset.card_le_card (Finset.mem_powerset.1 hS)
  rw [isoFld_cube_card] at h
  omega

/-! ### The coefficients of the formal logarithm -/

/-- `[y^s] log Q_{LLL}(1, y) ∈ ℚ`, the coefficient of the formal logarithm. -/
noncomputable def p2M_layer (L s : ℕ) : ℚ :=
  PowerSeries.coeff s ((PowerSeries.log ℚ).subst
    (((p2M_Q1 L).map (Int.castRingHom ℚ) : ℚ⟦X⟧) - 1) : ℚ⟦X⟧)

/-- The substitution `t = 1` on polynomials in `(t, y)`: `[y^s] p(1, y) = Σ_{n < M} [t^n y^s] p` for
all large `M`. -/
theorem p2M_coeff_at_one (p : MvPolynomial (Fin 2) ℚ) (s : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X] p).coeff s =
        ∑ n ∈ Finset.range M, p.coeff (lowT_mono n s) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    refine ⟨e 0 + 1, fun M hM ↦ ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : s = e 1
    · subst h
      rw [Finset.sum_eq_single (e 0)]
      · simp only [lowTM_mono_eq, ↓reduceIte]
      · intro n _ hn
        have h1 : ¬ e = lowT_mono n (e 1) := fun h2 ↦ hn (by
          have := congrArg (· 0) h2
          simpa using this.symm)
        simp only [h1, ↓reduceIte]
      · intro h1
        exact absurd (Finset.mem_range.2 (by omega)) h1
    · simp only [h, ↓reduceIte]
      refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
      have h1 : ¬ e = lowT_mono n s := fun h2 ↦ h (by
        have := congrArg (· 1) h2
        simpa using this.symm)
      simp only [h1, ↓reduceIte]
  | add p q hp hq =>
    obtain ⟨M₁, h1⟩ := hp
    obtain ⟨M₂, h2⟩ := hq
    refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
    rw [map_add, Polynomial.coeff_add, h1 M (le_of_max_le_left hM), h2 M (le_of_max_le_right hM),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- `[t^n y^s] (Q_V(t, y) - 1)^k = 0` for `k > s`: every term of `Q_V - 1` is divisible by `y`. -/
theorem p2M_coeff_pow_eq_zero (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, e 1 < k → MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) = 0 := by
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    intro e he
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : MvPowerSeries.coeff p.2 (isoFldM_ser T - 1) = 0
    · rw [h, mul_zero]
    · have h1 := (isoFldM_adm_of_coeff_pow_ne_zero T 1 p.2 (by rwa [pow_one])).2.1 le_rfl
      have h2 : 1 ≤ p.2 1 := by
        by_contra h3
        have h4 : p.2 1 = 0 := by omega
        rw [h4] at h1
        have h5 : 1 ≤ p.2 0 ^ 2 := Nat.one_le_pow _ _ h1.1
        omega
      have h3 : p.1 1 + p.2 1 = e 1 := by
        rw [← hp]
        rfl
      rw [ih p.1 (by omega), zero_mul]

/-- The coefficients of the two-variable logarithm as sums of a fixed length:
`[t^n y^s] log Q_V = Σ_{k ≤ s} [log]_k [t^n y^s] (Q_V - 1)^k`. -/
theorem p2M_coeff_log_fixed (T : Finset Site) (n s : ℕ) :
    MvPowerSeries.coeff (lowT_mono n s) (isoFldM_log T) =
      ∑ k ∈ Finset.range (s + 1), PowerSeries.coeff k (PowerSeries.log ℚ) *
        MvPowerSeries.coeff (lowT_mono n s) ((isoFldM_ser T - 1) ^ k) := by
  rw [isoFldM_coeff_log]
  simp only [smul_eq_mul]
  have hdeg : (lowT_mono n s).degree = n + s := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, lowTM_mono_zero, lowTM_mono_one]
  rw [hdeg]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [p2M_coeff_pow_eq_zero T k _ (by rw [lowTM_mono_one]; omega), mul_zero]

/-- **"We can set `t = 1` separately in each coefficient"** (appendix C, l.77-82), finite volume:
`[y^s] log Q_{LLL}(1, y) = Σ_{n ≤ s³} [t^n y^s] log Q_{LLL}(t, y)`. The terms with `27 n² > s³`,
that is `n > (s/3)^{3/2}`, vanish for every box. -/
theorem p2M_layer_eq (L s : ℕ) :
    p2M_layer L s = ∑ n ∈ Finset.range (s ^ 3 + 1),
        MvPowerSeries.coeff (lowT_mono n s) (isoFld_logXi L) ∧
      ∀ n : ℕ, s ^ 3 < 27 * n ^ 2 →
        MvPowerSeries.coeff (lowT_mono n s) (isoFld_logXi L) = 0 := by
  set T := lowT_cube L with hT
  have hzero : ∀ n : ℕ, s ^ 3 < 27 * n ^ 2 →
      MvPowerSeries.coeff (lowT_mono n s) (isoFldM_log T) = 0 := by
    intro n hn
    refine isoFldM_coeff_log_eq_zero T ?_
    rw [lowTM_mono_zero, lowTM_mono_one]
    omega
  refine ⟨?_, hzero⟩
  -- the polynomial `Q_V - 1` in two variables and its value at `t = 1`
  set p : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1 with hp
  set Φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![(1 : ℚ[X]), Polynomial.X]
    with hΦ
  have hΦp : Φ p = (p2M_Q1 L).map (Int.castRingHom ℚ) - 1 := by
    rw [hp, map_sub, map_one, isoFldM_poly, p2M_Q1_eq, map_sum, map_sum, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X, map_mul, map_pow,
      map_pow, hΦ, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.map_pow,
      Polynomial.map_X]
    simp
  have hp1 : ((p : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = isoFldM_ser T - 1 := by
    change MvPolynomial.coeToMvPowerSeries.ringHom p = _
    rw [hp, map_sub, map_one]
    rfl
  have hcoe : ∀ k : ℕ, ∀ e, MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) = (p ^ k).coeff e := by
    intro k e
    rw [← hp1, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  have hg : ((p2M_Q1 L).map (Int.castRingHom ℚ) : ℚ⟦X⟧) - 1 = ((Φ p : ℚ[X]) : ℚ⟦X⟧) := by
    rw [hΦp]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_sub, map_one]
  have hg0 : PowerSeries.constantCoeff ((Φ p : ℚ[X]) : ℚ⟦X⟧) = 0 := by
    rw [Polynomial.constantCoeff_coe, hΦp, Polynomial.coeff_sub, Polynomial.coeff_map,
      p2M_Q1_coeff_zero, map_one, AddMonoidAlgebra.coeff_one_zero, sub_self]
  choose M₀ hM₀ using fun k ↦ p2M_coeff_at_one (p ^ k) s
  set M := (Finset.range (s + 1)).sup M₀ + (s ^ 3 + 1) with hM
  rw [p2M_layer, hg, exAA_coeff_subst _ _ hg0 s s le_rfl]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      PowerSeries.coeff k (PowerSeries.log ℚ) *
          PowerSeries.coeff s (((Φ p : ℚ[X]) : ℚ⟦X⟧) ^ k) =
        ∑ n ∈ Finset.range M, PowerSeries.coeff k (PowerSeries.log ℚ) *
          MvPowerSeries.coeff (lowT_mono n s) ((isoFldM_ser T - 1) ^ k) := by
    intro k hk
    rw [← Finset.mul_sum, ← Polynomial.coe_pow, ← map_pow, Polynomial.coeff_coe,
      hM₀ k M ((Finset.le_sup hk).trans (Nat.le_add_right _ _))]
    simp only [hcoe]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp only [← p2M_coeff_log_fixed]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ hzero n ?_
  rw [Finset.mem_range, not_lt] at hn
  have h1 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  omega

/-! ### The limit and the coefficients `C_s^*(1)` -/

/-- `C_s^*(1) = Σ_{n ≤ s³} [t^n y^s] f`. -/
theorem p2M_magLayer_one (s : ℕ) : (p2Q_magLayer s).eval 1 =
    ∑ n ∈ Finset.range (s ^ 3 + 1), MvPowerSeries.coeff (lowT_mono n s) isoFld_freeEnergy := by
  rw [p2Q_magLayer, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.eval_monomial, one_pow, mul_one]

/-- **The limit of the coefficients**: `L^{-3} [y^s] log Q_{LLL}(1, y) → C_s^*(1)`, where
`C_s^*(t) = [y^s] f(t, y)` is the polynomial `p2Q_magLayer s`. -/
theorem p2M_layer_tendsto (s : ℕ) :
    Tendsto (fun L : ℕ ↦ ((p2M_layer L s : ℚ) : ℝ) / (L : ℝ) ^ 3) atTop
      (𝓝 (((p2Q_magLayer s).eval 1 : ℚ) : ℝ)) := by
  rw [p2M_magLayer_one]
  push_cast
  refine (tendsto_finsetSum _ fun n _ ↦ isoFld_coeff_tendsto (lowT_mono n s)).congr fun L ↦ ?_
  rw [(p2M_layer_eq L s).1]
  push_cast
  rw [Finset.sum_div]

/-- The cut `⌊(s/3)^{3/2}⌋` as a natural square root. -/
theorem p2M_floor_cut (s : ℕ) : ⌊((s : ℝ) / 3) ^ (3 / 2 : ℝ)⌋₊ = Nat.sqrt (s ^ 3 / 27) := by
  obtain ⟨h1, h2⟩ := p2Q_phi_sq (Nat.cast_nonneg (α := ℝ) s)
  rw [p2Q_phi] at h1 h2
  refine eq_of_forall_le_iff fun m ↦ ?_
  rw [exAS_mem_cut, Nat.le_floor_iff h2, ← pow_le_pow_iff_left₀ (Nat.cast_nonneg m) h2 two_ne_zero,
    h1, div_pow, le_div_iff₀ (by positivity)]
  constructor
  · intro h
    have h3 : (27 : ℝ) * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by linarith
    exact_mod_cast h3
  · intro h
    have h3 : (27 : ℝ) * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by exact_mod_cast h
    linarith

/-- `[t^m y^s] f = -[y^s] G_m/m` for `m ≥ 1`. -/
theorem p2M_coeff_freeEnergy_q (m s : ℕ) (hm : 1 ≤ m) :
    MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy = -(((exAE_q m).coeff s : ℚ) / m) := by
  have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff s) (exAE_q_map m)
  simp only [Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, eq_intCast,
    isoFldS_fieldCoeff_coeff] at h1
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [h1]
  field_simp

/-- **`C_s^*(1) = -Σ_{m=1}^{⌊(s/3)^{3/2}⌋} [y^s] G_m/m`** (second equality of (eq:lt-pressure)), for
every `s` (for `s = 0` both sides are `0`). -/
theorem p2M_Cstar_eq (s : ℕ) :
    (p2Q_magLayer s).eval 1 =
      -∑ m ∈ Finset.Icc 1 ⌊((s : ℝ) / 3) ^ (3 / 2 : ℝ)⌋₊, ((exAE_q m).coeff s : ℚ) / m := by
  rw [p2M_magLayer_one, p2M_floor_cut, ← Finset.sum_neg_distrib]
  symm
  have hterm : ∀ m ∈ Finset.Icc 1 (Nat.sqrt (s ^ 3 / 27)), -(((exAE_q m).coeff s : ℚ) / m) =
      MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy := fun m hm ↦
    (p2M_coeff_freeEnergy_q m s (Finset.mem_Icc.1 hm).1).symm
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    rw [exAS_mem_cut] at h2
    have h3 : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
    rw [Finset.mem_range]
    omega
  · by_contra h
    obtain ⟨h1, h2⟩ := isoFld_coeff_law.1 m s h
    exact hm (Finset.mem_Icc.2 ⟨h1, (exAS_mem_cut m s).2 h2⟩)

end Ising3D
