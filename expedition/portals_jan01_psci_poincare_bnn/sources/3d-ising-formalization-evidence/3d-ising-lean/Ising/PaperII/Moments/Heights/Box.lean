import Ising.PaperII.Moments.Heights.Basic
import Ising.PaperII.Moments.Heights.LogDeriv
import Ising.Shared.HighField.LatticeGas.MayerBulkLimit
import Ising.Shared.HighField.LatticeGas.GasClusterBound
import Ising.PaperII.Cubic.Coefficients.Newton

/-!
# Stage ExAE: formal free-boundary lattice-gas series of a finite region

Tools for the divisibility `(1 - y)^n ∣ C_n` of Theorem ons:height of `cubic_ising_onsager.tex`
(tex 563-570). The paper works on tori (tex 527-538, 3910-3916); the formal proof uses finite
regions `Λ ⊂ ℤ³` with free boundary, in the variable `w = e^{-2K}` (one factor `w` per cut bond
of `Λ`), and passes to the limit over cubes at the end.

* `exAE_boxQ Λ = Σ_{S ⊆ Λ} w^{cut_Λ(S)} ζ^{|S|}`, the formal lattice-gas series over `ℚ[w]`
  (the analogue of `Q_L^mag` of (ons:field-partition));
* `exAE_boxRho Λ = (ζ/N) ∂_ζ log Q_Λ` and `exAE_boxq Λ m = -[ζ^m] ρ_Λ`, the finite-volume
  analogue of the power sums `q_{L,m}` of (ons:power-sums);
* `exAE_boxC Λ n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_{Λ,m}`, the analogue of
  (ons:moment-poly);
* `exAE_boxq_natDegree_le`, `exAE_boxC_natDegree_le`: degrees at most `6m`, `6n` in `w`;
* `exAE_boxQ_map`: at `w = e^{-2K}` the series is the lattice-gas polynomial of the library;
* `exAE_boxq_eval`: `q_{Λ,m}(e^{-2K}) = -m [z^m] log Ξ_Λ / |Λ|`;
* `exAE_boxq_tendsto`, `exAE_boxC_tendsto`: along the cubes `[0, L]³` these values converge to
  `q_m(e^{-4K})` and `C_n(e^{-4K})`, for every real `K`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries Filter Topology

/-- The formal free-boundary lattice-gas series of a finite region `Λ` over `ℚ[w]`:
`Q_Λ(w, ζ) = Σ_{S ⊆ Λ} w^{cut_Λ(S)} ζ^{|S|}`, with one factor `w` per bond of `Λ` with exactly one
end in the set `S` of minus spins. -/
def exAE_boxQ (Λ : Finset Site) : PowerSeries (Polynomial ℚ) :=
  ∑ S ∈ Λ.powerset, C (Polynomial.X ^ cutCount Λ S) * X ^ S.card

/-- The normalised logarithmic derivative `ρ_Λ = (ζ/N) ∂_ζ log Q_Λ`, `N = |Λ|`, as
`N⁻¹ ζ Q_Λ' Q_Λ⁻¹`. -/
def exAE_boxRho (Λ : Finset Site) : PowerSeries (Polynomial ℚ) :=
  C (Polynomial.C ((Λ.card : ℚ)⁻¹)) * (X * d⁄dX (exAE_boxQ Λ) * invOfUnit (exAE_boxQ Λ) 1)

/-- The finite-volume power sums `q_{Λ,m}(w) = -[ζ^m] (ζ/N) ∂_ζ log Q_Λ ∈ ℚ[w]`, the analogue of
(ons:power-sums) for the region `Λ` with free boundary. -/
def exAE_boxq (Λ : Finset Site) (m : ℕ) : Polynomial ℚ := -coeff m (exAE_boxRho Λ)

/-- The finite-volume moment polynomial
`C_{Λ,n} = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_{Λ,m} ∈ ℚ[w]`, the analogue of
(ons:moment-poly). -/
def exAE_boxC (Λ : Finset Site) (n : ℕ) : Polynomial ℚ :=
  ((n.centralBinom / 2 : ℕ) : Polynomial ℚ) +
    ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : Polynomial ℚ) * exAE_boxq Λ m

/-- The coefficient of `ζ^k` in `Q_Λ` is `Σ_{S ⊆ Λ, |S| = k} w^{cut_Λ(S)}`. -/
theorem exAE_boxQ_coeff (Λ : Finset Site) (k : ℕ) :
    coeff k (exAE_boxQ Λ) =
      ∑ S ∈ Λ.powerset, if k = S.card then Polynomial.X ^ cutCount Λ S else 0 := by
  rw [exAE_boxQ, map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ coeff_C_mul_X_pow _ _ _

/-- `Q_Λ` has constant coefficient `1` (the empty set of minus spins). -/
theorem exAE_boxQ_constantCoeff (Λ : Finset Site) : constantCoeff (exAE_boxQ Λ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, exAE_boxQ_coeff,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset Λ)]
  · simp [cutCount_empty]
  · intro S _ hS
    have h : ¬(0 = S.card) := fun h ↦ hS (Finset.card_eq_zero.1 h.symm)
    simp only [h, ↓reduceIte]

/-- The coefficient of `ζ^k` in `Q_Λ` has degree at most `6k` in `w`: a set of `k` sites has at
most `6k` cut bonds. -/
theorem exAE_boxQ_natDegree_le (Λ : Finset Site) (k : ℕ) :
    (coeff k (exAE_boxQ Λ)).natDegree ≤ 6 * k := by
  rw [exAE_boxQ_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
  split_ifs with h
  · rw [Polynomial.natDegree_X_pow, h]
    exact cutCount_le_six_mul_card Λ S
  · simp

/-- `Q_Λ · Q_Λ⁻¹ = 1`. -/
theorem exAE_boxQ_mul_inv (Λ : Finset Site) :
    exAE_boxQ Λ * invOfUnit (exAE_boxQ Λ) 1 = 1 :=
  mul_invOfUnit _ _ (by rw [exAE_boxQ_constantCoeff, Units.val_one])

/-- The defining relation of `ρ_Λ` without logarithm: `N ρ_Λ Q_Λ = ζ Q_Λ'`, for nonempty `Λ`. -/
theorem exAE_boxRho_spec (Λ : Finset Site) (hΛ : Λ.Nonempty) :
    (Λ.card : PowerSeries (Polynomial ℚ)) * (exAE_boxRho Λ * exAE_boxQ Λ) =
      X * d⁄dX (exAE_boxQ Λ) := by
  have hN : (Λ.card : ℚ) ≠ 0 := by exact_mod_cast hΛ.card_pos.ne'
  have hc : (Λ.card : PowerSeries (Polynomial ℚ)) * C (Polynomial.C ((Λ.card : ℚ)⁻¹)) = 1 := by
    rw [← map_natCast (C (R := Polynomial ℚ)), ← map_natCast (Polynomial.C (R := ℚ)),
      ← map_mul, ← map_mul, mul_inv_cancel₀ hN, map_one, map_one]
  rw [exAE_boxRho]
  linear_combination (X * d⁄dX (exAE_boxQ Λ) * invOfUnit (exAE_boxQ Λ) 1 * exAE_boxQ Λ) * hc +
    (X * d⁄dX (exAE_boxQ Λ)) * exAE_boxQ_mul_inv Λ

/-- `ρ_Λ` has constant coefficient `0`. -/
theorem exAE_boxRho_coeff_zero (Λ : Finset Site) : coeff 0 (exAE_boxRho Λ) = 0 := by
  rw [exAE_boxRho, coeff_C_mul, mul_assoc, coeff_zero_X_mul, mul_zero]

/-- `deg q_{Λ,m} ≤ 6m` in the variable `w`. -/
theorem exAE_boxq_natDegree_le (Λ : Finset Site) (m : ℕ) :
    (exAE_boxq Λ m).natDegree ≤ 6 * m := by
  have h := exAE_ld_natDegree 6 (exAE_boxQ Λ)
    (X * d⁄dX (exAE_boxQ Λ) * invOfUnit (exAE_boxQ Λ) 1) (exAE_boxQ_constantCoeff Λ)
    (exAE_boxQ_natDegree_le Λ) (by
      linear_combination (X * d⁄dX (exAE_boxQ Λ)) * exAE_boxQ_mul_inv Λ) m
  rw [exAE_boxq, Polynomial.natDegree_neg, exAE_boxRho, coeff_C_mul]
  exact (Polynomial.natDegree_C_mul_le _ _).trans h

/-- `deg C_{Λ,n} ≤ 6n` in the variable `w`. -/
theorem exAE_boxC_natDegree_le (Λ : Finset Site) (n : ℕ) :
    (exAE_boxC Λ n).natDegree ≤ 6 * n := by
  rw [exAE_boxC]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_natCast]
    exact Nat.zero_le _
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    rw [← Polynomial.C_eq_natCast]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((exAE_boxq_natDegree_le Λ m).trans ?_)
    have := (Finset.mem_Icc.1 hm).2
    omega

/-! ### Evaluation at `w = e^{-2K}` -/

/-- The evaluation `w ↦ e^{-2K}` as a ring homomorphism `ℚ[w] → ℝ`. -/
def exAE_boxEv (K : ℝ) : Polynomial ℚ →+* ℝ :=
  (Polynomial.aeval (Real.exp (-2 * K)) : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom

/-- `exAE_boxEv K p = p(e^{-2K})`. -/
theorem exAE_boxEv_apply (K : ℝ) (p : Polynomial ℚ) :
    exAE_boxEv K p = Polynomial.aeval (Real.exp (-2 * K)) p := rfl

/-- At `w = e^{-2K}` the formal series `Q_Λ` is the lattice-gas polynomial `Ξ_Λ` of the
library. -/
theorem exAE_boxQ_map (Λ : Finset Site) (K : ℝ) :
    (exAE_boxQ Λ).map (exAE_boxEv K) = ((latticeGasPoly Λ K : Polynomial ℝ) : PowerSeries ℝ) := by
  ext k
  rw [coeff_map, exAE_boxQ_coeff, map_sum, ← subGasPoly_self, coeff_subGasPoly]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [exAE_boxEv_apply, map_pow, Polynomial.aeval_X, ← Real.exp_natCast_mul]
    congr 1
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact map_zero _

/-- `q_{Λ,m}(e^{-2K}) = -m [z^m] log Ξ_Λ / |Λ|` for every real `K` and nonempty `Λ`: the formal
logarithmic derivative evaluates to the logarithmic derivative of the lattice-gas polynomial. -/
theorem exAE_boxq_eval (Λ : Finset Site) (hΛ : Λ.Nonempty) (K : ℝ) (m : ℕ) :
    Polynomial.aeval (Real.exp (-2 * K)) (exAE_boxq Λ m) =
      -(m : ℝ) * gasLogCoeff Λ K m / Λ.card := by
  set F : PowerSeries ℝ := ((latticeGasPoly Λ K : Polynomial ℝ) : PowerSeries ℝ) with hF
  have hF1 : constantCoeff F = 1 := by
    rw [hF, ← exAE_boxQ_map, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, exAE_boxQ_constantCoeff, map_one]
  have hF0 : F ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hF1
    exact zero_ne_one hF1
  have hspec := congrArg (PowerSeries.map (exAE_boxEv K)) (exAE_boxRho_spec Λ hΛ)
  rw [map_mul, map_mul, map_mul, map_natCast, exAE_boxQ_map, ← hF, PowerSeries.map_X,
    ← exAE_ld_derivative_map, exAE_boxQ_map, ← hF, ← cubAG_nw_deriv_log_mul F hF1] at hspec
  have hkey : (Λ.card : PowerSeries ℝ) * (exAE_boxRho Λ).map (exAE_boxEv K) =
      X * d⁄dX ((PowerSeries.log ℝ).subst (F - 1) : PowerSeries ℝ) := by
    refine mul_right_cancel₀ hF0 ?_
    linear_combination hspec
  have hk := congrArg (coeff m) hkey
  rw [← map_natCast (C (R := ℝ)), coeff_C_mul, coeff_map, exAE_ld_coeff_X_mul_derivative] at hk
  have hN : (Λ.card : ℝ) ≠ 0 := by exact_mod_cast hΛ.card_pos.ne'
  rw [exAE_boxq, map_neg, ← exAE_boxEv_apply, gasLogCoeff, ← hF]
  field_simp
  linear_combination -hk

/-! ### The limit over cubes -/

/-- The cubes `[0, L]³` exhaust the lattice: `L ↦ (L+1, L+1, L+1)` tends to infinity. -/
theorem exAE_cube_tendsto :
    Tendsto (fun L : ℕ ↦ (fun _ : Fin 3 ↦ L + 1)) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.sup b)] with L hL d
  exact (Finset.le_sup (Finset.mem_univ d)).trans (hL.trans (Nat.le_succ L))

/-- The cube `[0, L]³` is nonempty. -/
theorem exAE_cube_nonempty (L : ℕ) : (box fun _ : Fin 3 ↦ L + 1).Nonempty := by
  rw [← Finset.card_pos, card_box]
  positivity

/-- For every real `K`, `q_{Λ,m}(e^{-2K}) → q_m(e^{-4K})` along the cubes `Λ = [0, L]³`. -/
theorem exAE_boxq_tendsto (K : ℝ) (m : ℕ) :
    Tendsto (fun L : ℕ ↦ Polynomial.aeval (Real.exp (-2 * K))
        (exAE_boxq (box fun _ : Fin 3 ↦ L + 1) m)) atTop
      (𝓝 (Polynomial.aeval (Real.exp (-4 * K)) (exAE_q m))) := by
  have h1 := tendsto_gasLogCoeff_box_div K m
  have hβ : mayerCoeff m K = ∑ T ∈ normClusters m, PowerSeries.coeff m (bulkWeight K T) :=
    h1.limUnder_eq
  rw [← hβ] at h1
  have h2 := (h1.comp exAE_cube_tendsto).const_mul (-(m : ℝ))
  rw [← exAE_q_eval] at h2
  refine h2.congr fun L ↦ ?_
  rw [exAE_boxq_eval _ (exAE_cube_nonempty L), card_box]
  simp only [Function.comp_apply]
  ring

/-- For every real `K`, `C_{Λ,n}(e^{-2K}) → C_n(e^{-4K})` along the cubes `Λ = [0, L]³`. -/
theorem exAE_boxC_tendsto (K : ℝ) (n : ℕ) :
    Tendsto (fun L : ℕ ↦ Polynomial.aeval (Real.exp (-2 * K))
        (exAE_boxC (box fun _ : Fin 3 ↦ L + 1) n)) atTop
      (𝓝 (Polynomial.aeval (Real.exp (-4 * K)) (exAE_C n))) := by
  have h : Tendsto (fun L : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ℝ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) *
        Polynomial.aeval (Real.exp (-2 * K)) (exAE_boxq (box fun _ : Fin 3 ↦ L + 1) m)) atTop
      (𝓝 (((n.centralBinom / 2 : ℕ) : ℝ) + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) *
          Polynomial.aeval (Real.exp (-4 * K)) (exAE_q m))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun m _ ↦ (exAE_boxq_tendsto K m).const_mul _)
  have hlim : Polynomial.aeval (Real.exp (-4 * K)) (exAE_C n) =
      ((n.centralBinom / 2 : ℕ) : ℝ) + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) *
          Polynomial.aeval (Real.exp (-4 * K)) (exAE_q m) := by
    have hc : ∀ k : ℕ, Polynomial.aeval (Real.exp (-4 * K)) (Polynomial.C ((k : ℕ) : ℤ)) =
        (k : ℝ) := fun k ↦ by
      rw [Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    rw [exAE_C, map_add, map_sum, hc]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hc])
  rw [hlim]
  refine h.congr fun L ↦ ?_
  simp [exAE_boxC]

end

end Ising3D
