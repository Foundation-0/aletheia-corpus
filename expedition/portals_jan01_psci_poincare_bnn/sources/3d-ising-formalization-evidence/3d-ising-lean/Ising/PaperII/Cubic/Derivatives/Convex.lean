import Ising.PaperII.Cubic.Derivatives.Parity

/-!
# Convexity and the coordinate Lipschitz bound of the real pressure (stage AH)

`manuscript/cubic_ising_ams.tex`, proof of Theorem 9.1 (`bulk:derivative-enclosure`),
tex 1843-1884. Write `Z_{C_N}(K) = Σ_σ exp(Σ_i K_i B_i(σ))` with the directional bond sums
`B_i(σ)` (`cubAH_B`).

* `cubAH_convexOn_logZ`: every finite-volume pressure `K ↦ N⁻³ log Z_{C_N}(K)` is convex on `ℝ³`.
  The paper differentiates twice and obtains a variance; the Lean proof uses the equivalent
  integrated form, Hölder's inequality `Σ_σ e^{a x_σ + b y_σ} ≤ (Σ_σ e^{x_σ})^a (Σ_σ e^{y_σ})^b`
  for `a + b = 1` (`cubAH_log_sum_exp_le`, from the convexity of `exp`).
* `cubAH_convexOn_p3`: the pointwise limit `p₃` is convex on `ℝ³`.
* `cubAH_abs_B_le`: `|B_i(σ)| ≤ N²(N - 1)`.
* `cubAH_abs_logZ_shift_le`: the finite-volume Lipschitz inequality
  `|N⁻³ log Z_{C_N}(K + s e_i) - N⁻³ log Z_{C_N}(K)| ≤ |s|`; the paper bounds the derivative by
  `(N - 1)/N ≤ 1` and integrates, the Lean proof compares the Boltzmann weights directly
  (`e^{-|s| N²(N-1)} ≤ e^{s B_i(σ)} ≤ e^{|s| N²(N-1)}`).
* `cubAH_abs_p3_shift_le`: the limit `|p₃(K + s e_i) - p₃(K)| ≤ |s|`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### Two inequalities for finite sums of exponentials -/

/-- Hölder's inequality in logarithmic form (convexity of log-sum-exp): for `a, b ≥ 0`,
`a + b = 1`, `log Σ e^{a x + b y} ≤ a log Σ e^x + b log Σ e^y`. -/
theorem cubAH_log_sum_exp_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.log (∑ T ∈ s, Real.exp (a * x T + b * y T)) ≤
      a * Real.log (∑ T ∈ s, Real.exp (x T)) + b * Real.log (∑ T ∈ s, Real.exp (y T)) := by
  set X := ∑ T ∈ s, Real.exp (x T) with hXdef
  set Y := ∑ T ∈ s, Real.exp (y T) with hYdef
  have hX : 0 < X := Finset.sum_pos (fun T _ ↦ Real.exp_pos _) hs
  have hY : 0 < Y := Finset.sum_pos (fun T _ ↦ Real.exp_pos _) hs
  have hpos : 0 < ∑ T ∈ s, Real.exp (a * x T + b * y T) :=
    Finset.sum_pos (fun T _ ↦ Real.exp_pos _) hs
  have hX1 : ∑ T ∈ s, Real.exp (x T - Real.log X) = 1 := by
    simp_rw [Real.exp_sub, Real.exp_log hX]
    rw [← Finset.sum_div, div_self hX.ne']
  have hY1 : ∑ T ∈ s, Real.exp (y T - Real.log Y) = 1 := by
    simp_rw [Real.exp_sub, Real.exp_log hY]
    rw [← Finset.sum_div, div_self hY.ne']
  have key : (∑ T ∈ s, Real.exp (a * x T + b * y T)) *
      Real.exp (-(a * Real.log X + b * Real.log Y)) ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ T ∈ s, Real.exp (a * x T + b * y T) * Real.exp (-(a * Real.log X + b * Real.log Y))
        = ∑ T ∈ s, Real.exp (a * (x T - Real.log X) + b * (y T - Real.log Y)) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ ∑ T ∈ s, (a * Real.exp (x T - Real.log X) + b * Real.exp (y T - Real.log Y)) :=
          Finset.sum_le_sum fun T _ ↦ by
            have h := convexOn_exp.2 (Set.mem_univ (x T - Real.log X))
              (Set.mem_univ (y T - Real.log Y)) ha hb hab
            simpa only [smul_eq_mul] using h
      _ = a + b := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hX1, hY1, mul_one,
            mul_one]
      _ = 1 := hab
  have h2 : ∑ T ∈ s, Real.exp (a * x T + b * y T) ≤
      Real.exp (a * Real.log X + b * Real.log Y) := by
    have he : Real.exp (-(a * Real.log X + b * Real.log Y)) *
        Real.exp (a * Real.log X + b * Real.log Y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ∑ T ∈ s, Real.exp (a * x T + b * y T)
        = (∑ T ∈ s, Real.exp (a * x T + b * y T)) *
            Real.exp (-(a * Real.log X + b * Real.log Y)) *
              Real.exp (a * Real.log X + b * Real.log Y) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ 1 * Real.exp (a * Real.log X + b * Real.log Y) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = Real.exp (a * Real.log X + b * Real.log Y) := one_mul _
  calc Real.log (∑ T ∈ s, Real.exp (a * x T + b * y T))
      ≤ Real.log (Real.exp (a * Real.log X + b * Real.log Y)) := Real.log_le_log hpos h2
    _ = a * Real.log X + b * Real.log Y := Real.log_exp _

/-- If the exponents differ by at most `c` termwise, the logarithms of the sums of exponentials
differ by at most `c`. -/
theorem cubAH_abs_log_sum_exp_sub_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x y : ι → ℝ) {c : ℝ} (h : ∀ T ∈ s, |y T - x T| ≤ c) :
    |Real.log (∑ T ∈ s, Real.exp (y T)) - Real.log (∑ T ∈ s, Real.exp (x T))| ≤ c := by
  have hX : 0 < ∑ T ∈ s, Real.exp (x T) := Finset.sum_pos (fun T _ ↦ Real.exp_pos _) hs
  have hY : 0 < ∑ T ∈ s, Real.exp (y T) := Finset.sum_pos (fun T _ ↦ Real.exp_pos _) hs
  have hup : ∑ T ∈ s, Real.exp (y T) ≤ Real.exp c * ∑ T ∈ s, Real.exp (x T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h T hT)).2])
  have hlo : Real.exp (-c) * ∑ T ∈ s, Real.exp (x T) ≤ ∑ T ∈ s, Real.exp (y T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h T hT)).1])
  have h1 := Real.log_le_log hY hup
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hX) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' hX.ne', Real.log_exp] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Finite-volume convexity -/

/-- The cube partition function as a sum of Boltzmann weights:
`Z_{C_N}(K) = Σ_{T ⊆ C_N} exp(Σ_{e ∈ E(C_N)} K_{dir e} σ_e)`. -/
theorem cubAH_Zcube_eq_sum (N : ℕ) (K : Fin 3 → ℝ) :
    cubAD_Zcube N K = ∑ T ∈ (cubAD_cube N).powerset,
      Real.exp (∑ e ∈ latticeEdges (cubAD_cube N), K (cubAA_dir e) * pairSpin T e) := rfl

/-- **Finite-volume convexity** (tex 1854-1868): every finite-volume pressure
`K ↦ N⁻³ log Z_{C_N}(K)` is convex on `ℝ³`. -/
theorem cubAH_convexOn_logZ (N : ℕ) :
    ConvexOn ℝ Set.univ fun K : Fin 3 → ℝ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3 := by
  refine ⟨convex_univ, fun K _ K' _ a b ha hb hab ↦ ?_⟩
  have hne : (cubAD_cube N).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  show Real.log (cubAD_Zcube N (a • K + b • K')) / (N : ℝ) ^ 3 ≤
    a * (Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) + b * (Real.log (cubAD_Zcube N K') / (N : ℝ) ^ 3)
  rw [cubAH_Zcube_eq_sum, cubAH_Zcube_eq_sum, cubAH_Zcube_eq_sum]
  set E := latticeEdges (cubAD_cube N)
  have hlin : ∀ T : Finset Site, ∑ e ∈ E, (a • K + b • K') (cubAA_dir e) * pairSpin T e =
      a * (∑ e ∈ E, K (cubAA_dir e) * pairSpin T e) +
        b * (∑ e ∈ E, K' (cubAA_dir e) * pairSpin T e) := by
    intro T
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have h := cubAH_log_sum_exp_le _ hne (fun T ↦ ∑ e ∈ E, K (cubAA_dir e) * pairSpin T e)
    (fun T ↦ ∑ e ∈ E, K' (cubAA_dir e) * pairSpin T e) ha hb hab
  simp only [hlin]
  calc Real.log (∑ T ∈ (cubAD_cube N).powerset, Real.exp
          (a * ∑ e ∈ E, K (cubAA_dir e) * pairSpin T e +
            b * ∑ e ∈ E, K' (cubAA_dir e) * pairSpin T e)) / (N : ℝ) ^ 3
      ≤ (a * Real.log (∑ T ∈ (cubAD_cube N).powerset,
            Real.exp (∑ e ∈ E, K (cubAA_dir e) * pairSpin T e)) +
          b * Real.log (∑ T ∈ (cubAD_cube N).powerset,
            Real.exp (∑ e ∈ E, K' (cubAA_dir e) * pairSpin T e))) / (N : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- A pointwise limit of convex functions on a real vector space is convex. -/
theorem cubAH_convexOn_of_tendsto {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → E → ℝ} {f : E → ℝ} (hF : ∀ n, ConvexOn ℝ Set.univ (F n))
    (h : ∀ x, Tendsto (fun n ↦ F n x) l (𝓝 (f x))) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' (h _) (((h x).const_smul a).add ((h y).const_smul b))
    fun n ↦ (hF n).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- **Convexity of the real pressure** (tex 1867-1869): `p₃` is convex on `ℝ³`. -/
theorem cubAH_convexOn_p3 : ConvexOn ℝ Set.univ cubAH_p3 :=
  cubAH_convexOn_of_tendsto cubAH_convexOn_logZ cubAH_tendsto_p3

/-! ### The coordinate Lipschitz bound -/

/-- `|σ_u σ_v| = 1`. -/
theorem cubAH_abs_pairSpin (T : Finset Site) (e : Sym2 Site) : |pairSpin T e| = 1 := by
  induction e using Sym2.ind with
  | h u v =>
    simp only [pairSpin, Sym2.lift_mk]
    rw [abs_mul, cubAD_pr_abs_spin, cubAD_pr_abs_spin, mul_one]

/-- `|B_i(σ)| ≤ N²(N - 1)`, the number of edges of `C_N` in direction `i` (tex 1870). -/
theorem cubAH_abs_B_le (N : ℕ) (i : Fin 3) (T : Finset Site) :
    |cubAH_B N i T| ≤ ((N ^ 2 * (N - 1) : ℕ) : ℝ) := by
  unfold cubAH_B
  calc |∑ e ∈ (latticeEdges (cubAD_cube N)).filter (fun e ↦ cubAA_dir e = i), pairSpin T e|
      ≤ ∑ e ∈ (latticeEdges (cubAD_cube N)).filter (fun e ↦ cubAA_dir e = i),
          |pairSpin T e| := Finset.abs_sum_le_sum_abs _ _
    _ = (((latticeEdges (cubAD_cube N)).filter (fun e ↦ cubAA_dir e = i)).card : ℝ) := by
        simp [cubAH_abs_pairSpin]
    _ = ((N ^ 2 * (N - 1) : ℕ) : ℝ) := by rw [cubAD_card_latticeEdges_dir]

/-- Moving the coupling of direction `i` by `s` adds `s B_i(σ)` to the energy:
`Σ_e (K + s e_i)_{dir e} σ_e = Σ_e K_{dir e} σ_e + s B_i(σ)`. -/
theorem cubAH_energy_shift (N : ℕ) (K : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) (T : Finset Site) :
    ∑ e ∈ latticeEdges (cubAD_cube N),
        (K + s • (Pi.single i 1 : Fin 3 → ℝ)) (cubAA_dir e) * pairSpin T e =
      ∑ e ∈ latticeEdges (cubAD_cube N), K (cubAA_dir e) * pairSpin T e +
        s * cubAH_B N i T := by
  rw [cubAH_B, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

/-- **Finite-volume Lipschitz bound** (tex 1870-1875):
`|N⁻³ log Z_{C_N}(K + s e_i) - N⁻³ log Z_{C_N}(K)| ≤ |s|`. -/
theorem cubAH_abs_logZ_shift_le (N : ℕ) (K : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    |Real.log (cubAD_Zcube N (K + s • Pi.single i 1)) / (N : ℝ) ^ 3 -
      Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3| ≤ |s| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hne : (cubAD_cube N).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  set E := latticeEdges (cubAD_cube N)
  have hM : ∀ T ∈ (cubAD_cube N).powerset,
      |(∑ e ∈ E, (K + s • (Pi.single i 1 : Fin 3 → ℝ)) (cubAA_dir e) * pairSpin T e) -
        ∑ e ∈ E, K (cubAA_dir e) * pairSpin T e| ≤ |s| * ((N ^ 2 * (N - 1) : ℕ) : ℝ) := by
    intro T _
    rw [cubAH_energy_shift, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (cubAH_abs_B_le N i T) (abs_nonneg s)
  have h := cubAH_abs_log_sum_exp_sub_le _ hne
    (fun T ↦ ∑ e ∈ E, K (cubAA_dir e) * pairSpin T e)
    (fun T ↦ ∑ e ∈ E, (K + s • (Pi.single i 1 : Fin 3 → ℝ)) (cubAA_dir e) * pairSpin T e) hM
  rw [cubAH_Zcube_eq_sum, cubAH_Zcube_eq_sum]
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  have hcount : ((N ^ 2 * (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
    have h1 : N ^ 2 * (N - 1) ≤ N ^ 3 := by
      calc N ^ 2 * (N - 1) ≤ N ^ 2 * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
        _ = N ^ 3 := by ring
    exact_mod_cast h1
  rw [← sub_div, abs_div, abs_of_pos hN3, div_le_iff₀ hN3]
  calc _ ≤ |s| * ((N ^ 2 * (N - 1) : ℕ) : ℝ) := h
    _ ≤ |s| * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcount (abs_nonneg s)

/-- **Lipschitz bound of the real pressure** (tex 1875-1879):
`|p₃(K + s e_i) - p₃(K)| ≤ |s|` for every real `K`, direction `i` and `s`. -/
theorem cubAH_abs_p3_shift_le (K : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    |cubAH_p3 (K + s • Pi.single i 1) - cubAH_p3 K| ≤ |s| :=
  le_of_tendsto' ((cubAH_tendsto_p3 _).sub (cubAH_tendsto_p3 K)).abs
    fun N ↦ cubAH_abs_logZ_shift_le N K i s

end

end Ising3D
