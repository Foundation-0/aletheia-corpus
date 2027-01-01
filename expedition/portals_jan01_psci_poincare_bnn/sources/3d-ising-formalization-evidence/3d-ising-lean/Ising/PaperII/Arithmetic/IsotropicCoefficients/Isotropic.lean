import Ising.PaperII.Arithmetic.IsotropicCoefficients.Height
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Euler

set_option autoImplicit false

/-!
# Paper II, stage P2O: isotropic divisibility and the polynomials `B_n^{(4)}`

Source: Appendix H of the paper, l.199-216 (`appendices/H-four-dimensional-model.tex`).

* `p2O_Wpoly N ∈ ℤ[y][η]` is the polynomial with `Q_V(t, y, …, y) = (1 + t)^V W(t/(1 + t)², y)`.
  `p2O_W_dvd`: `(1 - y)^n` divides `[η^n] W`; this is the expansion over edge subsets
  (eq:edgeexpand), in which a set `J` of edges contributes `(√y - 1)^{|J|}` times a polynomial of
  degree at most `|J|` in `η`.
* `p2O_taylor_degree`: the Taylor coefficient of order `r` at `y = 1` of `Q_V/(1 + t)^V` is a
  polynomial of degree at most `r` in `η`; `p2O_log_dvd`: the same for the logarithm.
* `p2O_C_dvd`: `(1 - y)^n ∣ C_n^{(d)}(y, …, y)` in `ℤ[y]` (H.20), and `p2O_B_spec`: the polynomial
  `B_n^{(4)} ∈ ℤ[y]` of degree at most `3n` (H.21).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Power series in `t` and the variable `η = t/(1 + t)²` -/

section Eta

variable {A : Type*} [CommRing A]

/-- The inverse of `1 + t` in `A⟦t⟧`. -/
noncomputable def p2O_u (A : Type*) [CommRing A] : A⟦X⟧ :=
  PowerSeries.invOfUnit (1 + PowerSeries.X) 1

/-- `(1 + t) u = 1`. -/
theorem p2O_u_mul : (1 + PowerSeries.X : A⟦X⟧) * p2O_u A = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)

/-- The constant term of `u` is one. -/
theorem p2O_u_const : PowerSeries.constantCoeff (p2O_u A) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (p2O_u_mul (A := A))
  simpa using h

/-- `(1 + t)^{-V} Σ_j w_j t^j (1 + t)^{V - 2j} = W(η)`, `η = t/(1 + t)²`. -/
theorem p2O_recSum_aeval (V : ℕ) (W : A[X]) (hW : W.natDegree ≤ V / 2) :
    ((exAH_recSum V W : A[X]) : A⟦X⟧) * p2O_u A ^ V =
      eval₂ PowerSeries.C (PowerSeries.X * p2O_u A ^ 2 : A⟦X⟧) W := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hW), exAH_recSum,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : V = 2 * j + (V - 2 * j) := by omega
  have h2 : (1 + PowerSeries.X : A⟦X⟧) ^ (V - 2 * j) * p2O_u A ^ (V - 2 * j) = 1 := by
    rw [← mul_pow, p2O_u_mul, one_pow]
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X]
  rw [mul_pow, ← pow_mul]
  calc _ = PowerSeries.C (W.coeff j) * PowerSeries.X ^ j * p2O_u A ^ (2 * j) *
        ((1 + PowerSeries.X) ^ (V - 2 * j) * p2O_u A ^ (V - 2 * j)) := by
        conv_lhs => rw [h1, pow_add (p2O_u A), ← h1]
        ring
    _ = _ := by
        rw [h2]
        ring

/-- `η` is transcendental: a polynomial that vanishes at `η = t/(1 + t)² ∈ A⟦t⟧` is zero. -/
theorem p2O_eta_injective (G : A[X])
    (h : eval₂ PowerSeries.C (PowerSeries.X * p2O_u A ^ 2 : A⟦X⟧) G = 0) : G = 0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := congrArg (PowerSeries.coeff n) h
    rw [eval₂_eq_sum_range' _ (n := max (G.natDegree + 1) (n + 1)) (by omega), map_zero,
      map_sum] at h1
    rw [Finset.sum_eq_single n] at h1
    · rw [PowerSeries.coeff_C_mul, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_pow, p2O_u_const,
        one_pow, one_pow, mul_one] at h1
      exact h1
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [ih j hlt, map_zero, zero_mul, map_zero]
      · rw [PowerSeries.coeff_C_mul, mul_pow, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn

end Eta

variable {d : ℕ}

/-! ### The polynomial `W` of the isotropic torus -/

/-- The polynomial `W ∈ ℤ[y][η]` with `Q_V^{(d)}(t, y, …, y) = (1 + t)^V W(t/(1 + t)², y)`. -/
noncomputable def p2O_Wpoly (N : Fin d → ℕ) [∀ i, NeZero (N i)] : (ℤ[X])[X] :=
  exAH_recW (∏ i, N i) (p2O_Qiso N)

/-- `W` has degree at most `V/2`, constant term one, and `Q_V = Σ_j w_j t^j (1 + t)^{V - 2j}` ("spin
reversal"). -/
theorem p2O_Wpoly_spec (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (p2O_Wpoly N).natDegree ≤ (∏ i, N i) / 2 ∧ (p2O_Wpoly N).coeff 0 = 1 ∧
      exAH_recSum (∏ i, N i) (p2O_Wpoly N) = p2O_Qiso N := by
  obtain ⟨h1, h2, h3⟩ := p2O_glue_reciprocal N (R := ℤ[X]) fun _ ↦ X
  have h := exAH_recW_spec (∏ i, N i) (p2O_Qiso N) h1.le h3
  rw [show (p2O_Qiso N).coeff 0 = 1 from h2] at h
  exact h

/-- The number of bonds leaving `S`: `Σ_b D_b(S) = 2 Σ_i p_i(S)`. -/
theorem p2O_dis_sum (N : Fin d → ℕ) [∀ i, NeZero (N i)] (S : Finset (p2A_TorusSite N)) :
    ∑ b : p2A_TorusSite N × Fin d, p2K_dis (fun b ↦ b.1) (fun b ↦ b.1 + p2N_tu N b.2) b S =
      2 * p2O_ptot N S := by
  rw [Fintype.sum_prod_type_right, p2O_ptot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← p2O_glue_boundary N S i, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [p2K_dis]
  split_ifs <;> simp_all

/-- `p2K_edge_expansion_graph` with the values of the integer polynomials `P_J` written by
`Int.castRingHom`. -/
theorem p2O_edge_expansion_ring {V ι B : Type*} [Fintype V] [DecidableEq V] [CommRing B]
    (src tgt : ι → V) (E : Finset ι) (p v : B) :
    p2K_expect p (fun S ↦ ∏ e ∈ E, v ^ p2K_dis src tgt e S) =
      ∑ J ∈ E.powerset, (v - 1) ^ J.card * eval₂ (Int.castRingHom B) p (p2K_PJ src tgt J) :=
  p2K_edge_expansion_graph src tgt E p v

/-- The expansion over edge subsets (eq:edgeexpand) on the torus, for a homomorphism `φ` from `ℤ[y]`
to a ring `A` with an element `v` such that `φ(y) = v²`; the polynomials `R_J` do not depend on `A`.
-/
theorem p2O_edge_expansion_gen (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    ∃ R : Finset (p2A_TorusSite N × Fin d) → ℤ[X], (∀ J, (R J).natDegree ≤ J.card) ∧
      ∀ {A : Type*} [CommRing A] (φ : ℤ[X] →+* A) (v : A), φ X = v ^ 2 →
        (p2O_Wpoly N).map φ =
          ∑ J, C ((v - 1) ^ J.card) * (R J).map (Int.castRingHom A) := by
  classical
  set src : p2A_TorusSite N × Fin d → p2A_TorusSite N := fun b ↦ b.1 with hsrc
  set tgt : p2A_TorusSite N × Fin d → p2A_TorusSite N := fun b ↦ b.1 + p2N_tu N b.2 with htgt
  choose R hR1 hR2 using fun J : Finset (p2A_TorusSite N × Fin d) ↦ (p2K_PJ_s src tgt J).2.2.2
  refine ⟨R, hR1, fun {A} _ φ v hφX ↦ ?_⟩
  set u := p2O_u A with hu
  have hu1 : (1 + PowerSeries.X : A⟦X⟧) * u = 1 := p2O_u_mul
  set p : A⟦X⟧ := PowerSeries.X * u with hp
  have hp1 : 1 - p = u := by rw [hp]; linear_combination -hu1
  have hcard : Fintype.card (p2A_TorusSite N) = ∏ i, N i := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
  refine sub_eq_zero.1 (p2O_eta_injective _ ?_)
  rw [eval₂_sub, sub_eq_zero]
  -- the left side is `Q_V(t, v²)/(1 + t)^V`
  have hW := p2O_Wpoly_spec N
  have hdeg : ((p2O_Wpoly N).map φ).natDegree ≤ (∏ i, N i) / 2 :=
    natDegree_map_le.trans hW.1
  have hsum : exAH_recSum (∏ i, N i) ((p2O_Wpoly N).map φ) = (p2O_Qiso N).map φ := by
    rw [← hW.2.2, exAH_recSum, exAH_recSum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [coeff_map]
  rw [← p2O_recSum_aeval _ _ hdeg, hsum]
  have hQ : (((p2O_Qiso N).map φ : A[X]) : A⟦X⟧) =
      ∑ S : Finset (p2A_TorusSite N), PowerSeries.X ^ S.card *
        PowerSeries.C v ^ (2 * p2O_ptot N S) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← coe_mapRingHom, p2O_Qiso, p2N_QT, p2N_Q,
      Finset.powerset_univ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
    simp only [map_mul, map_pow, coe_mapRingHom, map_X, map_C, hφX,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [← pow_mul]
    rfl
  have hexp := p2O_edge_expansion_ring src tgt Finset.univ p (PowerSeries.C v)
  have hleft : p2K_expect p (fun S ↦ ∏ e, PowerSeries.C v ^ p2K_dis src tgt e S) =
      (((p2O_Qiso N).map φ : A[X]) : A⟦X⟧) * u ^ ∏ i, N i := by
    rw [hQ, p2K_expect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, p2O_dis_sum N S, hp1, hcard, hp, mul_pow]
    have h1 : S.card ≤ ∏ i, N i := hcard ▸ Finset.card_le_univ S
    have h2 : u ^ (∏ i, N i) = u ^ S.card * u ^ (∏ i, N i - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' h1]
    rw [h2]
    ring
  rw [← hleft, hexp, Finset.powerset_univ, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have h3 : p * (1 - p) = PowerSeries.X * u ^ 2 := by
    rw [hp1, hp]
    ring
  have h4 : eval₂ (Int.castRingHom A⟦X⟧) p (p2K_PJ src tgt J) =
      eval₂ PowerSeries.C (PowerSeries.X * u ^ 2) ((R J).map (Int.castRingHom A)) := by
    rw [hR2 J, eval₂_comp, eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, h3, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h4, eval₂_mul, eval₂_C, map_pow, map_sub, map_one]

/-- **The expansion over edge subsets (eq:edgeexpand) on the torus**, in the variable `η`: with `v²
= y` there are integer polynomials `R_J` of degree at most `|J|` with `W(η, v²) = Σ_J (v - 1)^{|J|}
R_J(η)`, the sum running over the sets `J` of bonds ("`r` edges involve at most `2r` vertices"). -/
theorem p2O_edge_expansion (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    ∃ R : Finset (p2A_TorusSite N × Fin d) → ℤ[X], (∀ J, (R J).natDegree ≤ J.card) ∧
      (p2O_Wpoly N).map (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom =
        ∑ J, C ((X - 1 : ℤ[X]) ^ J.card) * (R J).map (Int.castRingHom ℤ[X]) := by
  obtain ⟨R, hR, h⟩ := p2O_edge_expansion_gen N
  exact ⟨R, hR, h _ X (expand_X 2)⟩

/-- If `(v - 1)^n` divides `f(v²)`, then `(y - 1)^n` divides `f(y)`, in `ℤ[y]`. -/
theorem p2O_dvd_of_expand (n : ℕ) (f : ℤ[X]) (h : (X - 1 : ℤ[X]) ^ n ∣ expand ℤ 2 f) :
    (X - 1 : ℤ[X]) ^ n ∣ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact dvd_zero _
  obtain ⟨g, hg, hg1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 1
  rw [C_1] at hg hg1
  set k := rootMultiplicity 1 f
  rcases le_or_gt n k with hnk | hnk
  · rw [hg]
    exact (pow_dvd_pow _ hnk).mul_right _
  · exfalso
    have h1 : (X - 1 : ℤ[X]) ^ (k + 1) ∣ expand ℤ 2 f := (pow_dvd_pow _ hnk).trans h
    have h2 : expand ℤ 2 f = (X - 1) ^ k * ((X + 1) ^ k * expand ℤ 2 g) := by
      conv_lhs => rw [hg]
      rw [map_mul, map_pow, map_sub, map_one, expand_X, ← mul_assoc, ← mul_pow]
      congr 2
      ring
    have hne : (X - 1 : ℤ[X]) ^ k ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero (1 : ℤ))
    rw [h2, pow_succ, mul_dvd_mul_iff_left hne] at h1
    have h3 := eval_dvd (x := (1 : ℤ)) h1
    have h4 : g.eval 1 ≠ 0 := fun h ↦ hg1 (by
      rw [← C_1]
      exact dvd_iff_isRoot.2 h)
    rw [eval_sub, eval_X, eval_one, sub_self, zero_dvd_iff, eval_mul, eval_pow, eval_add, eval_X,
      eval_one, expand_eval, one_pow] at h3
    exact h4 ((mul_eq_zero.1 h3).resolve_left (by positivity))

/-- **The order in `1 - y`** (Appendix H l.199-208): `(1 - y)^n` divides the coefficient of `η^n` of
`Q_V^{(d)}(t, y, …, y)/(1 + t)^V`, for every torus and every `n`. -/
theorem p2O_W_dvd (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) :
    (1 - X : ℤ[X]) ^ n ∣ (p2O_Wpoly N).coeff n := by
  obtain ⟨R, hR, hW⟩ := p2O_edge_expansion N
  have h1 := congrArg (fun P ↦ P.coeff n) hW
  simp only [coeff_map, finsetSum_coeff, coeff_C_mul] at h1
  have h2 : (X - 1 : ℤ[X]) ^ n ∣ expand ℤ 2 ((p2O_Wpoly N).coeff n) := by
    change (X - 1 : ℤ[X]) ^ n ∣ (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom ((p2O_Wpoly N).coeff n)
    rw [h1]
    refine Finset.dvd_sum fun J _ ↦ ?_
    rcases le_or_gt n J.card with hJ | hJ
    · exact (pow_dvd_pow _ hJ).mul_right _
    · rw [coeff_eq_zero_of_natDegree_lt ((hR J).trans_lt hJ), map_zero, mul_zero]
      exact dvd_zero _
  have h3 := p2O_dvd_of_expand n _ h2
  have h4 : (1 - X : ℤ[X]) ^ n = (-1) ^ n * (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h4]
  exact (IsUnit.mul_left_dvd ((isUnit_one.neg).pow n)).2 h3

/-! ### Taylor coefficients at `y = 1` -/

/-- The Taylor coefficients of order `r < n` at `y = 1` of a multiple of `(1 - y)^n` vanish. -/
theorem p2O_taylor_zero {A : Type*} [CommRing A] (n r : ℕ) (f : A[X]) (hf : (1 - X) ^ n ∣ f)
    (hr : r < n) : (taylor 1 f).coeff r = 0 := by
  obtain ⟨g, rfl⟩ := hf
  have h1 : taylor (1 : A) (1 - X) = -X := by
    rw [map_sub, taylor_X, taylor_one, C_1]
    ring
  rw [taylor_mul, taylor_pow, h1, neg_pow, mul_assoc, mul_left_comm, coeff_X_pow_mul',
    ite_eq_right (by omega)]

/-- **(Appendix H l.199-203)** "After division by this product and setting `t_i = t`, spin reversal
bounds the degree in `η = t/(1 + t)²` by `r`": the coefficient of `(y - 1)^r` of `Q_V^{(d)}(t, y, …,
y)` is `(1 + t)^V P_r(t/(1 + t)²)` with a polynomial `P_r ∈ ℤ[η]` of degree at most `r`.
(`exAH_recSum V P = Σ_j p_j t^j (1 + t)^{V - 2j}`.) -/
theorem p2O_taylor_degree (N : Fin d → ℕ) [∀ i, NeZero (N i)] (r : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ r ∧ p2C_taylorY r (p2O_Qiso N) = exAH_recSum (∏ i, N i) P := by
  refine ⟨p2C_taylorY r (p2O_Wpoly N), ?_, ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
    rw [p2C_taylorY_coeff]
    exact p2O_taylor_zero n r _ (p2O_W_dvd N n) hn
  · ext k
    rw [p2C_taylorY_coeff]
    conv_lhs => rw [← (p2O_Wpoly_spec N).2.2]
    rw [exAH_recSum, exAH_recSum, finsetSum_coeff, finsetSum_coeff, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ((X : (ℤ[X])[X]) ^ j * (1 + X) ^ (∏ i, N i - 2 * j)).coeff k =
        C ((X ^ j * (1 + X) ^ (∏ i, N i - 2 * j) : ℤ[X]).coeff k) := by
      rw [← coeff_map]
      simp
    rw [mul_assoc, coeff_C_mul, h1, mul_assoc, coeff_C_mul, p2C_taylorY_coeff, taylor_mul,
      taylor_C, coeff_mul_C]

/-- The operator `y ∂_y` on `ℤ[y]` lowers the order of vanishing at `y = 1` by at most one. -/
theorem p2O_euler_dvd (n : ℕ) (f : ℤ[X]) (hf : (1 - X : ℤ[X]) ^ (n + 1) ∣ f) :
    (1 - X : ℤ[X]) ^ n ∣ X * derivative f := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨X * (-(C ((n + 1 : ℕ) : ℤ)) * g + (1 - X) * derivative g), ?_⟩
  rw [derivative_mul, derivative_pow_succ, derivative_sub, derivative_one, derivative_X, pow_succ]
  push_cast
  ring

/-- **(Appendix H l.199-203) for the Euler derivatives**: "at `y = 1` … after division by this
product and setting `t_i = t`, spin reversal bounds the degree in `η = t/(1 + t)²` by `r`". The
`r`th Euler derivative `(y ∂_y)^r Q` at `y = 1` and equal fugacities `t_i = t` is `(1 + t)^V
P_r(t/(1 + t)²)` with `P_r ∈ ℤ[η]` of degree at most `r`; it does not involve `y`, which is
expressed by `map C`. -/
theorem p2O_thermal_degree (N : Fin d → ℕ) [∀ i, NeZero (N i)] (r : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ r ∧
      p2C_diag (p2A_TorusSite N) (p2C_yOne (p2A_TorusSite N) ((p2C_theta none ^ r) (p2O_Qmv N))) =
        (exAH_recSum (∏ i, N i) P).map C := by
  -- the functional `f ↦ (y ∂_y)^r f (1)` on `ℤ[y]`
  set E : ℤ[X] →ₗ[ℤ] ℤ[X] := LinearMap.mulLeft ℤ X ∘ₗ derivative with hE
  set ev : ℤ[X] →ₗ[ℤ] ℤ := (aeval (1 : ℤ)).toLinearMap ∘ₗ E ^ r with hev
  have hEX : ∀ s a : ℕ, (E ^ s) (X ^ a) = ((a : ℤ) ^ s) • (X : ℤ[X]) ^ a := by
    intro s a
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hE, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, derivative_X_pow]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel, smul_eq_C_mul, map_pow, map_natCast]
        push_cast
        ring
  have hevX : ∀ a : ℕ, ev (X ^ a) = (a : ℤ) ^ r := fun a ↦ by
    rw [hev, LinearMap.comp_apply, hEX, map_smul, AlgHom.toLinearMap_apply, map_pow, aeval_X,
      one_pow, smul_eq_mul, mul_one]
  have hev0 : ∀ (n : ℕ) (f : ℤ[X]), r < n → (1 - X : ℤ[X]) ^ n ∣ f → ev f = 0 := by
    have h1 : ∀ (s n : ℕ) (f : ℤ[X]), (1 - X : ℤ[X]) ^ (n + s) ∣ f → (1 - X) ^ n ∣ (E ^ s) f := by
      intro s
      induction s with
      | zero => exact fun n f h ↦ h
      | succ s ih =>
        intro n f h
        rw [pow_succ', mul_apply_eq_comp]
        exact p2O_euler_dvd n _ (ih (n + 1) f (by rwa [show n + 1 + s = n + (s + 1) by omega]))
    intro n f hr hf
    obtain ⟨g, hg⟩ := h1 r 1 f ((pow_dvd_pow _ (by omega)).trans hf)
    rw [hev, LinearMap.comp_apply, hg, AlgHom.toLinearMap_apply, map_mul, pow_one, map_sub,
      map_one, aeval_X, sub_self, zero_mul]
  refine ⟨∑ j ∈ Finset.range ((∏ i, N i) / 2 + 1), monomial j (ev ((p2O_Wpoly N).coeff j)),
    ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rcases le_or_gt j r with hj | hj
    · exact (natDegree_monomial_le _).trans hj
    · rw [hev0 j _ hj (p2O_W_dvd N j), map_zero, natDegree_zero]
      exact Nat.zero_le r
  · -- both sides are obtained from `Q_V = Σ_j w_j t^j (1 + t)^{V - 2j}` coefficient by coefficient
    have hl : p2C_diag (p2A_TorusSite N) (p2C_yOne (p2A_TorusSite N)
        ((p2C_theta none ^ r) (p2O_Qmv N))) =
        ∑ S : Finset (p2A_TorusSite N), C (C ((p2O_ptot N S : ℤ) ^ r)) * X ^ S.card := by
      rw [p2O_Qmv_eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have h2 : (p2C_theta none ^ r) (MvPolynomial.monomial (p2C_vec S (p2O_ptot N S))
          (1 : ℤ)) = _ := p2C_Eig_pow (p2C_Eig_theta none _ 1) r
      rw [h2, map_zsmul, map_zsmul, p2C_vec_none, p2C_yOne_monomial, p2C_diag_monomial,
        zsmul_eq_mul]
      simp
    have hQ : p2O_Qiso N = ∑ S : Finset (p2A_TorusSite N),
        C ((X : ℤ[X]) ^ p2O_ptot N S) * X ^ S.card := by
      rw [p2O_Qiso, p2N_QT, p2N_Q, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum, C_pow, mul_comm]
      rfl
    have hc : ∀ k, ev ((p2O_Qiso N).coeff k) = ∑ S : Finset (p2A_TorusSite N),
        if k = S.card then (p2O_ptot N S : ℤ) ^ r else 0 := by
      intro k
      rw [hQ, finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs
      · rw [mul_one, hevX]
      · rw [mul_zero, map_zero]
    have hR : ∀ k, (exAH_recSum (∏ i, N i) (∑ j ∈ Finset.range ((∏ i, N i) / 2 + 1),
        monomial j (ev ((p2O_Wpoly N).coeff j)))).coeff k = ev ((p2O_Qiso N).coeff k) := by
      intro k
      conv_rhs => rw [← (p2O_Wpoly_spec N).2.2]
      rw [exAH_recSum, exAH_recSum, finsetSum_coeff, finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h1 : ((X : (ℤ[X])[X]) ^ j * (1 + X) ^ (∏ i, N i - 2 * j)).coeff k =
          C ((X ^ j * (1 + X) ^ (∏ i, N i - 2 * j) : ℤ[X]).coeff k) := by
        rw [← coeff_map]
        simp
      rw [mul_assoc, coeff_C_mul, mul_assoc, coeff_C_mul, h1, mul_comm _ (C _), ← smul_eq_C_mul,
        map_smul, smul_eq_mul, mul_comm, finsetSum_coeff, Finset.sum_eq_single j]
      · rw [coeff_monomial_same]
      · intro i _ hi
        exact coeff_monomial_of_ne _ hi.symm
      · exact fun h ↦ absurd hj h
    rw [hl]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [coeff_map, hR k, hc k, finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, map_zero]

/-- `H_n[W]` is divisible by `(1 - y)^n`, `n ≥ 0`: `W(η, y) = U((1 - y) η, y)` with `U ∈ ℤ[y][ξ]`.
-/
theorem p2O_HW_dvd (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) :
    (1 - X : ℤ[X]) ^ n ∣ p2B_H (p2O_Wpoly N) n := by
  choose g hg using p2O_W_dvd N
  set W := p2O_Wpoly N with hWdef
  have hg0 : g 0 = 1 := by
    have h := hg 0
    rw [pow_zero, one_mul, (p2O_Wpoly_spec N).2.1] at h
    exact h.symm
  set U : (ℤ[X])[X] := ∑ j ∈ Finset.range (W.natDegree + 1), monomial j (g j) with hU
  have hUc : ∀ j ≤ W.natDegree, U.coeff j = g j := fun j hj ↦ by
    rw [hU, finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_monomial_same]
    · intro i _ hi
      exact coeff_monomial_of_ne _ hi.symm
    · exact fun h ↦ absurd (Finset.mem_range.2 (by omega)) h
  have hWU : W = U.comp (C (1 - X) * X) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rw [comp_C_mul_X_coeff]
    rcases le_or_gt j W.natDegree with hj | hj
    · rw [hUc j hj, hg j, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt hj, hU, finsetSum_coeff, Finset.sum_eq_zero, zero_mul]
      intro i hi
      exact coeff_monomial_of_ne _ (by have := Finset.mem_range.1 hi; omega)
  have hU0 : U.coeff 0 = 1 := by rw [hUc 0 (Nat.zero_le _), hg0]
  rw [hWU, p2B_H_comp_C_mul_X U hU0]
  exact dvd_mul_right _ _

/-- **(Appendix H l.203-206)** "The bound passes to the Taylor coefficients of the logarithm of
`Q_V^{(4)}(t, y, y, y, y)/(1 + t)^V`": the coefficient of `η^n` of `log W` is divisible by `(1 -
y)^n` in `ℚ[y]`, so that its Taylor coefficients at `y = 1` of order `r < n` vanish: the coefficient
of `(y - 1)^r` of the logarithm has degree at most `r` in `η`. -/
theorem p2O_log_dvd (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) :
    (1 - X : ℚ[X]) ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf
        (((p2O_Wpoly N).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : ℚ[X]⟦X⟧)) ∧
      ∀ r < n, (taylor 1 (PowerSeries.coeff n (PowerSeries.logOf
        (((p2O_Wpoly N).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) :
          ℚ[X]⟦X⟧)))).coeff r = 0 := by
  have h : (1 - X : ℚ[X]) ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf
      (((p2O_Wpoly N).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : ℚ[X]⟦X⟧)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      exact one_dvd _
    have hW0 := (p2O_Wpoly_spec N).2.1
    have h0 : ((p2O_Wpoly N).map (mapRingHom (Int.castRingHom ℚ))).coeff 0 = 1 := by
      rw [coeff_map, hW0, map_one]
    have h1 := p2B_coeff_log _ h0 n
    rw [p2B_H_map _ _ hW0] at h1
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have h2 : PowerSeries.coeff n (PowerSeries.logOf
        (((p2O_Wpoly N).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : ℚ[X]⟦X⟧)) =
        (n : ℚ)⁻¹ • (mapRingHom (Int.castRingHom ℚ)) (p2B_H (p2O_Wpoly N) n) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    rw [h2]
    refine dvd_smul_of_dvd _ ?_
    have h3 := map_dvd (mapRingHom (Int.castRingHom ℚ)) (p2O_HW_dvd N n)
    simpa using h3
  exact ⟨h, fun r hr ↦ p2O_taylor_zero n r _ h hr⟩

/-! ### The divisibility of `C_n^{(d)}` on the diagonal (H.20) -/

/-- (eq:directional-C) without denominators: `V C_n^{(d)} = -H_n[W_V]` in `ℤ[𝐲]` for a torus with
sides at least `2n`. -/
theorem p2O_C_eq_H (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) (hn : 1 ≤ n)
    (hN : ∀ i, 2 * n ≤ N i) :
    ((∏ i, N i : ℕ) : MvPolynomial (Fin d) ℤ) * p2N_C d n = -p2B_H (p2N_W N) n := by
  have hinj : Function.Injective (p2N_toQ d) :=
    MvPolynomial.map_injective _ Int.cast_injective
  have h0 : (p2N_W N).coeff 0 = 1 := by
    obtain ⟨h1, h2, h3⟩ := p2O_glue_reciprocal N
      fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ)
    have h := (exAH_recW_spec (∏ i, N i) (p2N_QTX N) h1.le h3).2.1
    rw [p2N_W, h]
    exact h2
  have h0' : ((p2N_W N).map (p2N_toQ d)).coeff 0 = 1 := by rw [coeff_map, h0, map_one]
  have hV : ((∏ i, N i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (N i))
  apply hinj
  rw [map_mul, map_natCast, map_neg, ← p2B_H_map _ _ h0, ← p2B_coeff_log _ h0' n,
    p2O_glue_C N n hn hN, mul_neg]
  congr 1
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_div_cancel₀ _ hV]

/-- An integer constant can be cancelled in a divisibility by `(1 - y)^n`. -/
theorem p2O_dvd_cancel (n : ℕ) (c : ℤ) (hc : c ≠ 0) (f : ℤ[X])
    (h : (1 - X : ℤ[X]) ^ n ∣ C c * f) : (1 - X : ℤ[X]) ^ n ∣ f := by
  have hmonic : ((X - 1 : ℤ[X]) ^ n).Monic := by
    have h := (monic_X_sub_C (1 : ℤ)).pow n
    rwa [C_1] at h
  have h4 : (1 - X : ℤ[X]) ^ n = (-1) ^ n * (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hu : IsUnit ((-1 : ℤ[X]) ^ n) := (isUnit_one.neg).pow n
  rw [h4, hu.mul_left_dvd] at h ⊢
  rw [← modByMonic_eq_zero_iff_dvd hmonic] at h ⊢
  rw [← smul_eq_C_mul, smul_modByMonic] at h
  exact (smul_eq_zero.1 h).resolve_left hc

/-- **(Appendix H l.205-208)** "(eq:directional-C) gives `(1 - y)^n ∣ C_n^{(4)}(y, y, y, y)`", in
`ℤ[y]` and in every dimension `d`, `n ≥ 1`. -/
theorem p2O_C_dvd (d n : ℕ) (hn : 1 ≤ n) :
    (1 - X : ℤ[X]) ^ n ∣ p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])) (p2N_C d n) := by
  set N : Fin d → ℕ := fun _ ↦ 2 * n + 1 with hNdef
  have hV : ((∏ i, N i : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (N i))
  refine p2O_dvd_cancel n _ hV _ ?_
  have h1 := congrArg (p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])))
    (p2O_C_eq_H N n hn fun i ↦ by rw [hNdef]; dsimp only; omega)
  have h0 : (p2N_W N).coeff 0 = 1 := by
    obtain ⟨h1, h2, h3⟩ := p2O_glue_reciprocal N
      fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ)
    have h := (exAH_recW_spec (∏ i, N i) (p2N_QTX N) h1.le h3).2.1
    rw [p2N_W, h]
    exact h2
  have hW : (p2N_W N).map (MvPolynomial.aeval (fun _ : Fin d ↦ (X : ℤ[X])) :
      MvPolynomial (Fin d) ℤ →ₐ[ℤ] ℤ[X]).toRingHom = p2O_Wpoly N := by
    have h := p2O_QTX_map N fun _ : Fin d ↦ (X : ℤ[X])
    rw [p2N_W, ← exAH_recW_map]
    exact congrArg (exAH_recW (∏ i, N i)) h
  have h2 : p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])) (p2B_H (p2N_W N) n) = p2B_H (p2O_Wpoly N) n := by
    rw [← hW, p2B_H_map _ _ h0]
    rfl
  simp only [p2N_ev, map_mul, map_natCast, map_neg] at h1 h2
  have h3 : C (((∏ i, N i : ℕ) : ℤ)) * p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])) (p2N_C d n) =
      -p2B_H (p2O_Wpoly N) n := by
    rw [← h2, ← h1, p2N_ev]
    simp
  rw [h3]
  exact (p2O_HW_dvd N n).neg_right

/-! ### The polynomials `B_n^{(4)}` (H.21) -/

/-- "The numerator has degree at most `4n`" (Appendix H l.209); in dimension `d`, at most `d n`. -/
theorem p2O_diag_natDegree (d n : ℕ) :
    (p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])) (p2N_C d n)).natDegree ≤ d * n := by
  rw [p2O_C_expansion_eval]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, ← eq_intCast (C : ℤ →+* ℤ[X])]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have h1 : ∀ i ∈ Finset.univ, k i ≤ n := fun i _ ↦ by
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)
    omega
  have h2 := Finset.sum_le_sum h1
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2

/-- **(Appendix H l.209-213)** For `n ≥ 1`: `C_n^{(4)}(y, y, y, y) = (1 - y)^n B_n^{(4)}(y)` with
`B_n^{(4)} ∈ ℤ[y]` of degree at most `3n`, that is
`B_n^{(4)}(y) = Σ_{k=0}^{3n} a^{(4)}_{n,k} y^k`; and `B_n^{(4)}` is the only polynomial with this
property. -/
theorem p2O_B_spec (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n) = (1 - X) ^ n * p2O_B n ∧
      (p2O_B n).natDegree ≤ 3 * n ∧
      p2O_B n = ∑ k ∈ Finset.range (3 * n + 1), C (p2O_a n k) * X ^ k ∧
      ∀ P : ℤ[X], p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n) = (1 - X) ^ n * P →
        P = p2O_B n := by
  set f : ℤ[X] := p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n) with hf
  have hmonic : ((X - 1 : ℤ[X]) ^ n).Monic := by
    have h := (monic_X_sub_C (1 : ℤ)).pow n
    rwa [C_1] at h
  have h4 : (1 - X : ℤ[X]) ^ n = (-1) ^ n * (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have h5 : ((-1 : ℤ[X]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hu : IsUnit ((-1 : ℤ[X]) ^ n) := (isUnit_one.neg).pow n
  have hdvd : (X - 1 : ℤ[X]) ^ n ∣ f := by
    have h := p2O_C_dvd 4 n hn
    rwa [h4, hu.mul_left_dvd] at h
  have h1 : f = (1 - X) ^ n * p2O_B n := by
    have h3 : (X - 1 : ℤ[X]) ^ n * (f /ₘ (X - 1) ^ n) = f := by
      have h := modByMonic_add_div f ((X - 1 : ℤ[X]) ^ n)
      rwa [(modByMonic_eq_zero_iff_dvd hmonic).2 hdvd, zero_add] at h
    rw [p2O_B, ← hf, h4]
    linear_combination -h3 - (X - 1 : ℤ[X]) ^ n * (f /ₘ (X - 1) ^ n) * h5
  have hne : (1 - X : ℤ[X]) ^ n ≠ 0 := by
    rw [h4]
    exact mul_ne_zero hu.ne_zero hmonic.ne_zero
  have hdeg : (p2O_B n).natDegree ≤ 3 * n := by
    rw [p2O_B, ← hf]
    have h2 : (((-1 : ℤ[X]) ^ n) * (f /ₘ (X - 1) ^ n)).natDegree ≤
        (f /ₘ (X - 1) ^ n).natDegree := by
      refine natDegree_mul_le.trans ?_
      have h3 : ((-1 : ℤ[X]) ^ n).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    refine h2.trans ?_
    rw [natDegree_divByMonic f hmonic]
    have h3 : ((X - 1 : ℤ[X]) ^ n).natDegree = n := by
      have h := natDegree_pow (X - C (1 : ℤ)) n
      rwa [natDegree_X_sub_C, mul_one, C_1] at h
    have h6 := p2O_diag_natDegree 4 n
    rw [← hf] at h6
    omega
  refine ⟨h1, hdeg, ?_, fun P hP ↦ mul_left_cancel₀ hne (hP.symm.trans h1)⟩
  exact as_sum_range_C_mul_X_pow' (p2O_B n) (Nat.lt_succ_of_le hdeg)

end Ising3D
