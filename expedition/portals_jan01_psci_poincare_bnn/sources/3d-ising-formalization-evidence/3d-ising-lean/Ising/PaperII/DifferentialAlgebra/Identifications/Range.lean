import Ising.PaperII.DifferentialAlgebra.Identifications.Fields
import Ising.PaperII.Arithmetic.SpinReversal.Reduce
import Ising.PaperII.DifferentialAlgebra.Closure.Analytic

set_option autoImplicit false

/-!
# Paper II: one letter, one object (the remaining range of four identifications)

Four identifications that the library had only on a part of the paper's range: the germ at `ξ = 0`
of the analytic functions `𝓕(·, y₀)`, `𝓑(·, y₀)` and the formal series; `∂_ξ` on rational
functions of `ξ`; the partition functions in every dimension as sums over spin configurations; the
product `Φ_G` of the actual nearest-neighbour graph.
Statements and proofs by the second symbol audit of
2026-12-17.
-/

open Filter Topology Polynomial MeasureTheory Metric
open scoped TensorProduct PowerSeries ENNReal

namespace Ising3D

universe u v

/-- The coefficients of `𝓕(·, y₀)` and `𝓑(·, y₀)` at any complex `y₀` grow at most geometrically. -/
theorem p2I_aux_bound (y₀ : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ G ∈ ({p2Q_calF ℂ y₀, p2Q_calB ℂ y₀} : Set ℂ⟦X⟧),
      ∀ n, ‖PowerSeries.coeff n G‖ ≤ ρ ^ n := by
  set M : ℝ := max 1 (2 * ‖y₀‖ / 3) with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h3 : ∀ n : ℕ, (2 * n + 1 : ℝ) ≤ 3 ^ n := by
    intro n
    have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
    norm_num at h
    linarith
  have hB : ∀ n, ‖aeval y₀ (exAE_B n)‖ ≤ (3 * 227 * M ^ 2) ^ n := by
    intro n
    refine (p2K_B_norm_all n y₀).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h3 n) (by positivity)) (by positivity)
  refine ⟨3 * 227 * M ^ 2, by positivity, ?_⟩
  rintro G (rfl | rfl) n
  · rw [p2Q_calF, PowerSeries.coeff_mk, norm_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((one_mul _).le.trans (hB n))
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    exact Nat.cast_inv_le_one n
  · rw [p2Q_calB, PowerSeries.coeff_mk]
    exact hB n

/-- (Appendix I, l.309-315, I.37; Appendix I, l.341-354, I.41; Appendix I, l.473-497, I.49,
I.51) for a complex number `y₀` the function `𝓕(·, y₀)` (or `𝓑(·, y₀)`), the sum of the series
near `ξ = 0`, with its germ at `ξ = 0`, is identified with the formal series to which Theorems A
and B are applied; so a function that equals one of them near `ξ = 0` has its germ in none of
the classes `𝒪`, `𝒢_H`, `𝒢_DA`. That the functions built by the operations of `𝒢_DA` do have
their germs in the class is `p2I_analytic_exclusion`. -/
theorem p2I_germ_of_sum (y₀ : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ G ∈ ({p2Q_calF ℂ y₀, p2Q_calB ℂ y₀} : Set ℂ⟦X⟧),
    AnalyticOnNhd ℂ (p2R_sum G) (ball 0 r) ∧
    (∀ ξ ∈ ball (0 : ℂ) r,
      HasSum (fun n ↦ PowerSeries.coeff n G * ξ ^ n) (p2R_sum G ξ)) ∧
    p2R_germAt 0 (p2R_sum G) = p2R_ser G ∧
    ∀ R : ℂ → ℂ, (∀ᶠ ξ in 𝓝 (0 : ℂ), R ξ = p2R_sum G ξ) →
      p2R_germAt 0 R = p2R_ser G ∧
      (Transcendental ℚ y₀ → p2R_germAt 0 R ∉ p2R_classO (p2R_laurent ℂ 0) ∧
        p2R_germAt 0 R ∉ p2R_classGH (p2R_laurent ℂ 0) ∧
        ¬ p2R_GDA (p2R_laurent ℂ 0) (p2R_germAt 0 R)) := by
  obtain ⟨ρ, hρ, hb⟩ := p2I_aux_bound y₀
  refine ⟨ρ⁻¹, inv_pos.2 hρ, fun G hG ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := p2R_sum_analytic G ρ hρ (hb G hG)
  have h4 : p2R_germAt 0 (p2R_sum G) = p2R_ser G := by
    rw [p2R_germAt, h2]
    rfl
  refine ⟨h1, h3, h4, fun R hR ↦ ?_⟩
  have h5 : p2R_germAt 0 R = p2R_ser G := by
    rw [← h4, p2R_germAt, p2R_germAt, p2R_taylor_congr hR]
  refine ⟨h5, fun hy ↦ ?_⟩
  rw [h5]
  have hA := p2R_thmA_fixed y₀ hy
  have hB := p2R_thmB_fixed y₀ hy
  rcases hG with rfl | rfl
  · exact ⟨hA.1, hB.1⟩
  · exact ⟨hA.2, hB.2⟩

/-- `∂_ξ` of a polynomial quotient in `ξ`: the derivation of `E(t)` and the one of `E(ξ)`. -/
theorem p2I_aux_dxi (φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ))
    (hφ : φ RatFunc.X = p2B_xi p2B_yc) (r : RatFunc (RatFunc ℚ)) :
    p2B_dxi p2B_yc (φ r) = φ (cubAX_abs_ratDeriv (RatFunc ℚ) r) := by
  have hp : ∀ p : (RatFunc ℚ)[X], φ (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) p) =
      aeval (p2B_xi p2B_yc) p := fun p ↦ by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, hφ]
  induction r using RatFunc.induction_on with
  | f p q hq =>
    set P := algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) p with hP
    set Q := algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) q with hQ
    have hQ0 : Q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have h1 : P / Q * Q = P := div_mul_cancel₀ P hQ0
    have h2 := congrArg (fun a ↦ p2B_dxi p2B_yc (φ a)) h1
    have h3 := congrArg (fun a ↦ φ (cubAX_abs_ratDeriv (RatFunc ℚ) a)) h1
    simp only [map_mul, p2F_der_mul, cubAX_abs_ratDeriv_mul, map_add] at h2 h3
    have h4 : ∀ a : (RatFunc ℚ)[X],
        p2B_dxi p2B_yc (φ (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) a)) =
        φ (cubAX_abs_ratDeriv (RatFunc ℚ)
          (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) a)) := fun a ↦ by
      rw [hp, p2F_dxi_aeval, cubAX_abs_ratDeriv_algebraMap, hp]
    have hφQ : φ Q ≠ 0 := (map_ne_zero_iff φ φ.toRingHom.injective).2 hQ0
    rw [hP, h4] at h2
    rw [← hP] at h2
    rw [hQ, h4, ← hQ] at h2
    refine mul_right_cancel₀ hφQ ?_
    linear_combination h2 - h3

/-- (Section 4, l.90-108, S4.11; Section 4, l.203-208, S4.22; Section 5, l.251-263, S5.24; Section
6, l.56-67, S6.06; Appendix I, l.212-221, I.25) the derivation `∂_ξ` of `E(t)` in the theorem on
the magnetic fixed field is identified, on the fixed field, with `d/dξ` on rational functions of
`ξ` (the derivation used for `𝓑_V/ξ` in appendix I) and with the termwise derivative in
`E((ξ))`; the fixed field is the field of rational functions of `ξ`, and `∂_ξ 𝒯_V = 2 ∂_ξ 𝓑_V`.
-/
theorem p2I_xi_derivations :
    (∀ φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ),
      φ RatFunc.X = RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2 →
      φ.fieldRange = p2B_xiField p2B_yc ∧
      (∀ r : RatFunc (RatFunc ℚ),
        p2B_dxi p2B_yc (φ r) = φ (cubAX_abs_ratDeriv (RatFunc ℚ) r)) ∧
      ∀ (L : ℕ) [NeZero L], p2E_TE L = φ (1 + 2 * p2S_calBV L) ∧
        p2B_dxi p2B_yc (p2E_TE L) = 2 * φ (cubAX_abs_ratDeriv (RatFunc ℚ) (p2S_calBV L))) ∧
    (∀ r : RatFunc (RatFunc ℚ),
      p2S_expand (cubAX_abs_ratDeriv (RatFunc ℚ) r) =
        (p2R_laurent (RatFunc ℚ) 0).d (p2S_expand r)) ∧
    ∀ (L : ℕ) [NeZero L], p2S_expand (1 + 2 * p2S_calBV L) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (p2C_TV L) := by
  refine ⟨fun φ hφ ↦ ?_, fun r ↦ ?_, fun L _ ↦ ?_⟩
  · have hφ1 : φ RatFunc.X = p2B_xi p2B_yc := by
      rw [hφ, p2B_xi, p2B_s, p2B_yc, mul_div_assoc]
    have hd := p2I_aux_dxi φ hφ1
    have hT : ∀ (L : ℕ) [NeZero L], p2E_TE L = φ (1 + 2 * p2S_calBV L) := fun L _ ↦ by
      rw [(p2I_resolvent_forms L).2.1 φ hφ, map_add, map_one, map_mul, map_ofNat]
    refine ⟨?_, hd, fun L _ ↦ ⟨hT L, ?_⟩⟩
    · have h1 : (⊤ : IntermediateField (RatFunc ℚ) (RatFunc (RatFunc ℚ))) =
          IntermediateField.adjoin (RatFunc ℚ) {RatFunc.X} := RatFunc.adjoin_X.symm
      rw [← IntermediateField.map_top φ] 
      rw [h1, IntermediateField.adjoin_map, Set.image_singleton, hφ1]
    · rw [hT L, hd]
      have h2 : cubAX_abs_ratDeriv (RatFunc ℚ) (1 + 2 * p2S_calBV L) =
          2 * cubAX_abs_ratDeriv (RatFunc ℚ) (p2S_calBV L) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, two_mul, map_add, two_mul]
      rw [h2, map_mul, map_ofNat]
  · rw [(p2I_embedding_rational _).1, (p2I_embedding_rational r).1]
    exact p2R_expandAt_deriv 0 r
  · rw [map_add, map_one, map_mul, map_ofNat, (p2S_expansion_calBV L).2, two_mul, ← map_add,
      ← map_one (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)), ← map_add, (p2C_response_trace L).1]
    congr 1
    rw [two_smul]


/-- A sum over the sets of minus spins is a sum over the spin configurations `σ : Λ → {±1}`. -/
theorem p2I_aux_univ {α : Type*} [Fintype α] [DecidableEq α] (f : (α → ℝ) → ℝ) :
    ∑ S : Finset α, f (spin S) = ∑ σ : α → ℤˣ, f fun x ↦ ((σ x : ℤ) : ℝ) := by
  classical
  have hs : ∀ (S : Finset α) x, (((if x ∈ S then -1 else 1 : ℤˣ) : ℤ) : ℝ) = spin S x := by
    intro S x; unfold spin; split_ifs <;> simp
  refine Finset.sum_bij' (fun S _ ↦ fun x ↦ if x ∈ S then -1 else 1)
    (fun σ _ ↦ Finset.univ.filter fun x ↦ σ x = -1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun S _ ↦ ?_) (fun σ _ ↦ ?_) (fun S _ ↦ ?_)
  · ext x; by_cases hx : x ∈ S <;> simp [hx]
  · funext x
    rcases Int.units_eq_one_or (σ x) with h1 | h1 <;> simp [h1]
  · simp only [hs]

/-- The same for the configurations on a finite region `V`, continued by `+1` outside `V`. -/
theorem p2I_aux_region {H : Type*} [DecidableEq H] (V : Finset H) (f : (H → ℝ) → ℝ) :
    ∑ S ∈ V.powerset, f (spin S) = ∑ σ : {x // x ∈ V} → ℤˣ,
      f fun x ↦ if hx : x ∈ V then ((σ ⟨x, hx⟩ : ℤ) : ℝ) else 1 := by
  classical
  rw [← p2I_aux_univ fun s : {x // x ∈ V} → ℝ ↦ f fun x ↦ if hx : x ∈ V then s ⟨x, hx⟩ else 1]
  refine Finset.sum_bij' (fun S _ ↦ S.subtype (· ∈ V))
    (fun T _ ↦ T.map (Function.Embedding.subtype _)) (fun _ _ ↦ Finset.mem_univ _)
    (fun T _ ↦ ?_) (fun S hS ↦ ?_) (fun T _ ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · exact Finset.subtype_map_of_mem fun x hx ↦ Finset.mem_powerset.1 hS hx
  · ext x
    simp
  · congr 1
    funext x
    by_cases hx : x ∈ V
    · simp [spin, hx]
    · have : x ∉ S := fun h ↦ hx (Finset.mem_powerset.1 hS h)
      simp [spin, hx, this]

/-- On a torus with all sides at least three no two of the steps `±e_i` are equal. -/
theorem p2I_aux_tu {d : ℕ} (N : Fin d → ℕ) (hN : ∀ i, 3 ≤ N i) :
    Function.Injective (p2N_tu N) ∧ ∀ i j, p2N_tu N i + p2N_tu N j ≠ 0 := by
  have h1 : ∀ i, (1 : ZMod (N i)) ≠ 0 := fun i h ↦ by
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos h2
    have := hN i
    omega
  have h2 : ∀ i, (1 : ZMod (N i)) + 1 ≠ 0 := fun i h ↦ by
    have h2 := (ZMod.natCast_eq_zero_iff 2 (N i)).1 (by push_cast; rw [← h]; norm_num)
    have := Nat.le_of_dvd two_pos h2
    have := hN i
    omega
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩
  · by_contra hij
    have h3 := congrFun h i
    rw [p2N_tu, p2N_tu, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h3
    exact h1 i h3
  · have h3 := congrFun h i
    by_cases hij : i = j
    · subst hij
      rw [Pi.add_apply, p2N_tu, Pi.single_eq_same] at h3
      exact h2 i h3
    · rw [Pi.add_apply, p2N_tu, p2N_tu, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        add_zero] at h3
      exact h1 i h3

/-- In `ℤ^d` no two of the steps `±e_i` are equal. -/
theorem p2I_aux_lu (d : ℕ) :
    Function.Injective (p2N_lu d) ∧ ∀ i j, p2N_lu d i + p2N_lu d j ≠ 0 := by
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩
  · by_contra hij
    have h3 := congrFun h i
    rw [p2N_lu, p2N_lu, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h3
    exact one_ne_zero h3
  · have h3 := congrFun h i
    by_cases hij : i = j
    · subst hij
      rw [Pi.add_apply, p2N_lu, Pi.single_eq_same] at h3
      norm_num at h3
    · rw [Pi.add_apply, p2N_lu, p2N_lu, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        add_zero] at h3
      exact one_ne_zero h3

/-- When no two of the steps `±u_i` are equal, the edge `{x, x + u_i}` determines `x` and `i`. -/
theorem p2I_aux_step_inj {H ι : Type*} [AddCommGroup H] (u : ι → H) (hinj : Function.Injective u)
    (hopp : ∀ i j, u i + u j ≠ 0) (x x' : H) (i i' : ι)
    (h : s(x, x + u i) = s(x', x' + u i')) : x = x' ∧ i = i' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · exact ⟨rfl, hinj (add_left_cancel h2)⟩
  · refine absurd ?_ (hopp i i')
    rw [h1, add_assoc] at h2
    rw [add_comm]
    simpa using h2

/-- (Appendix G, l.27-42, G.03, G.04; Appendix G, l.273-296, G.35, G.37; Appendix H, l.11-22, H.01;
Appendix H, l.177-186, H.18; Section 2, l.51-62, S2.06; Section 2, l.142-147, S2.16; Section 5,
l.413-426, S5.39, S5.40; Appendix A, l.10-14) the partition functions of the anisotropic model
in `d` dimensions, with periodic, free and plus boundary conditions, which the library writes as
sums over the set of minus spins, are the sums over the spin configurations `σ : Λ → {±1}`; the
energy along the axis `i` is the sum over the set `E_i` of edges; and `ψ_{dD}` is the limit of
these sums. -/
theorem p2I_spin_configurations {d : ℕ} (K : Fin d → ℝ) (h : ℝ) :
    (∀ (N : Fin d → ℕ) [∀ i, NeZero (N i)], p2N_ZT N K h =
      ∑ σ : p2A_TorusSite N → ℤˣ, Real.exp (∑ b : p2A_TorusSite N × Fin d,
        K b.2 * (((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + p2N_tu N b.2) : ℤ) : ℝ)) +
          h * ∑ x, ((σ x : ℤ) : ℝ))) ∧
    (∀ (N : Fin d → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
      ∀ (σ : p2A_TorusSite N → ℤˣ) (i : Fin d), open Classical in
        ∑ e ∈ (p2G_stepGraph (p2N_tu N)).edgeFinset.filter
            (fun e ↦ ∃ x, e = s(x, x + p2N_tu N i)),
          Sym2.lift ⟨fun a b : p2A_TorusSite N ↦ ((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ),
            fun _ _ ↦ mul_comm _ _⟩ e =
        ∑ x, ((σ x : ℤ) : ℝ) * ((σ (x + p2N_tu N i) : ℤ) : ℝ)) ∧
    (∀ V : Finset (Fin d → ℤ),
      let s : ({x // x ∈ V} → ℤˣ) → (Fin d → ℤ) → ℝ :=
        fun σ x ↦ if hx : x ∈ V then ((σ ⟨x, hx⟩ : ℤ) : ℝ) else 1
      p2N_ZF V K h = ∑ σ : {x // x ∈ V} → ℤˣ, Real.exp (∑ b ∈ p2A_latBonds V,
        K b.2 * (s σ b.1 * s σ (b.1 + p2N_lu d b.2)) + h * ∑ x, ((σ x : ℤ) : ℝ)) ∧
      p2N_ZP V K h = ∑ σ : {x // x ∈ V} → ℤˣ, Real.exp (∑ b ∈ p2N_touch V,
        K b.2 * (s σ b.1 * s σ (b.1 + p2N_lu d b.2)) + h * ∑ x, ((σ x : ℤ) : ℝ))) ∧
    ((∀ i, 0 ≤ K i) →
      Tendsto (fun L : Fin d → ℕ ↦ Real.log (∑ σ : p2A_TorusSite (fun i ↦ L i + 1) → ℤˣ,
        Real.exp (∑ b : p2A_TorusSite (fun i ↦ L i + 1) × Fin d, K b.2 *
          (((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + p2N_tu (fun i ↦ L i + 1) b.2) : ℤ) : ℝ)) +
            h * ∑ x, ((σ x : ℤ) : ℝ))) / ((∏ i, (L i + 1) : ℕ) : ℝ))
        atTop (𝓝 (p2N_psi K h))) := by
  have hT : ∀ (N : Fin d → ℕ) [∀ i, NeZero (N i)], p2N_ZT N K h =
      ∑ σ : p2A_TorusSite N → ℤˣ, Real.exp (∑ b : p2A_TorusSite N × Fin d,
        K b.2 * (((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + p2N_tu N b.2) : ℤ) : ℝ)) +
          h * ∑ x, ((σ x : ℤ) : ℝ)) := fun N _ ↦
    p2I_aux_univ fun s : p2A_TorusSite N → ℝ ↦ Real.exp (∑ b : p2A_TorusSite N × Fin d,
      K b.2 * (s b.1 * s (b.1 + p2N_tu N b.2)) + h * ∑ x, s x)
  refine ⟨hT, fun N _ hN σ i ↦ ?_, fun V ↦ ?_, fun hK ↦ ?_⟩
  · classical
    obtain ⟨h1, h2⟩ := p2I_aux_tu N hN
    have h3 : (p2G_stepGraph (p2N_tu N)).edgeFinset.filter
        (fun e ↦ ∃ x, e = s(x, x + p2N_tu N i)) =
        Finset.univ.image fun x ↦ s(x, x + p2N_tu N i) := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨⟨fun h ↦ h2 i i ?_, i, Or.inl rfl⟩, x, rfl⟩
        have h4 : p2N_tu N i = 0 := by simpa using h.symm
        rw [h4, add_zero]
    rw [h3, Finset.sum_image fun x _ y _ hxy ↦ (p2I_aux_step_inj _ h1 h2 x y i i hxy).1]
    rfl
  · intro s
    have hx : ∀ σ : {x // x ∈ V} → ℤˣ, ∑ x ∈ V, s σ x = ∑ x, ((σ x : ℤ) : ℝ) := fun σ ↦ by
      rw [← Finset.sum_coe_sort V]
      exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.2
    constructor
    · refine (p2I_aux_region V fun s : (Fin d → ℤ) → ℝ ↦ Real.exp (∑ b ∈ p2A_latBonds V,
        K b.2 * (s b.1 * s (b.1 + p2N_lu d b.2)) + h * ∑ x ∈ V, s x)).trans ?_
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [← hx σ]
    · refine (p2I_aux_region V fun s : (Fin d → ℤ) → ℝ ↦ Real.exp (∑ b ∈ p2N_touch V,
        K b.2 * (s b.1 * s (b.1 + p2N_lu d b.2)) + h * ∑ x ∈ V, s x)).trans ?_
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [← hx σ]
  · refine (p2N_psiT_tendsto K hK h).congr fun L ↦ ?_
    rw [p2N_psiT, hT]

/-- A bond family whose bonds are the edges of `G`, each once, gives the product `Φ_G` and the
polynomial `Q_G` of the graph `G`, and its degrees. -/
theorem p2I_aux_graph {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] (G : SimpleGraph Λ)
    [DecidableRel G.Adj] (src dst : B → Λ)
    (hinj : Function.Injective fun b ↦ s(src b, dst b))
    (hsurj : ∀ e, e ∈ G.edgeSet ↔ ∃ b, s(src b, dst b) = e) :
    (∀ v, G.degree v = p2A_deg src dst v) ∧
    ∀ {k : Type*} [Field k] (a : Λ → k) (w : Sym2 Λ → k) (w' : B → k),
      (∀ b, w s(src b, dst b) = w' b) →
      p2A_PhiGraph G a w = p2A_Phi src dst a w' ∧ p2A_QGraph G a w = p2A_QG src dst a w' := by
  classical
  have hE : G.edgeFinset = Finset.univ.image fun b ↦ s(src b, dst b) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, hsurj, Finset.mem_image, Finset.mem_univ, true_and]
  have hne : ∀ b, src b ≠ dst b := fun b ↦ ((hsurj _).2 ⟨b, rfl⟩ : G.Adj _ _).ne
  have hdeg : ∀ v, G.degree v = p2A_deg src dst v := by
    intro v
    rw [p2A_deg, ← SimpleGraph.card_incidenceFinset_eq_degree,
      SimpleGraph.incidenceFinset_eq_filter, hE, Finset.filter_image,
      Finset.card_image_of_injective _ hinj, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
      exact or_congr eq_comm eq_comm
    · rw [Finset.disjoint_filter]
      intro b _ h1 h2
      exact hne b (h1.trans h2.symm)
  refine ⟨hdeg, fun {k} _ a w w' hw ↦ ⟨?_, ?_⟩⟩
  · rw [p2A_PhiGraph, p2A_Phi, hE, Finset.prod_image fun b _ b' _ h ↦ hinj h]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by rw [hdeg]
    · exact Finset.prod_congr rfl fun b _ ↦ by rw [hw b]; rfl
  · rw [p2A_QGraph, p2A_QG]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    rw [hE, Finset.filter_image, Finset.prod_image fun b _ b' _ h ↦ hinj h]
    refine Finset.prod_congr ?_ fun b _ ↦ hw b
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p2A_inner, Finset.subset_iff,
      Sym2.mem_toFinset, Sym2.mem_iff]
    constructor
    · exact fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x (rfl | rfl) <;> assumption

/-- (Section 3, l.158-184, 230-246, S3.15, S3.22, S3.23; Appendix G, l.45-60, G.05; Appendix H,
l.14-32, H.01, H.02) the product `Φ_G`, the degrees `d_v` and the polynomial `Q_G` of the
nearest-neighbour graph `G = (Λ, E_G)` with the edge sets `E_i` are identified with the products
over the bonds `(x, x + e_i)` used in the library's Kummer traces, for tori in every dimension
with couplings depending on the axis and for the induced graph of a box in `ℤ^d`; for `ℤ³` with
one coupling the latter is `p2A_PhiSite`. -/
theorem p2I_graph_products {k : Type u} [Field k] (t : k) :
    (∀ {d : ℕ} (y : Fin d → k) (N : Fin d → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
      let G := p2G_stepGraph (p2N_tu N)
      let w := p2G_stepW (p2N_tu N) fun i ↦ (y i)⁻¹
      (∀ v, G.degree v = p2A_deg (p2A_torusdSrc N) (p2A_torusdDst N) v) ∧
      p2A_PhiGraph G (fun _ ↦ t * ∏ i, y i) w =
        p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y ∧
      ((∀ i, y i ≠ 0) → p2A_QGraph G (fun _ ↦ t * ∏ i, y i) w = p2N_QT N t y)) ∧
    (∀ {d : ℕ} (y : Fin d → k) (V : Finset (Fin d → ℤ)),
      let G := (p2G_stepGraph (p2N_lu d)).comap (Subtype.val : {x // x ∈ V} → Fin d → ℤ)
      let w := fun e : Sym2 {x // x ∈ V} ↦
        p2G_stepW (p2N_lu d) (fun i ↦ (y i)⁻¹) (e.map Subtype.val)
      (∀ v, G.degree v = p2A_deg (p2A_latSrc V) (p2A_latDst V) v) ∧
      p2A_PhiGraph G (fun _ ↦ t * ∏ i, y i) w =
        p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y ∧
      ((∀ i, y i ≠ 0) → p2A_QGraph G (fun _ ↦ t * ∏ i, y i) w = p2N_QB V t y)) ∧
    ∀ (y : k) (V : Finset Site),
      let G := p2G_siteGraph.comap (Subtype.val : {x // x ∈ V} → Site)
      (∀ v, G.degree v = bondDegree (bonds V) v) ∧
      p2A_PhiGraph G (fun _ ↦ t * y ^ 3) (fun _ ↦ y⁻¹) = p2A_PhiSite V t y ∧
      (y ≠ 0 → p2A_QGraph G (fun _ ↦ t * y ^ 3) (fun _ ↦ y⁻¹) = p2A_ev t y (exAH_QV V)) := by
  have hbox : ∀ {d : ℕ} (V : Finset (Fin d → ℤ)),
      (Function.Injective fun b : {b // b ∈ p2A_latBonds V} ↦
        s(p2A_latSrc V b, p2A_latDst V b)) ∧
      ∀ e : Sym2 {x // x ∈ V},
        e ∈ ((p2G_stepGraph (p2N_lu d)).comap
          (Subtype.val : {x // x ∈ V} → Fin d → ℤ)).edgeSet ↔
        ∃ b, s(p2A_latSrc V b, p2A_latDst V b) = e := by
    intro d V
    obtain ⟨h1, h2⟩ := p2I_aux_lu d
    refine ⟨fun b b' h ↦ ?_, fun e ↦ ?_⟩
    · have h3 := congrArg (Sym2.map Subtype.val) h
      obtain ⟨h4, h5⟩ := p2I_aux_step_inj _ h1 h2 b.1.1 b'.1.1 b.1.2 b'.1.2 h3
      exact Subtype.ext (Prod.ext h4 h5)
    · induction e using Sym2.ind with
      | _ x x' =>
        constructor
        · rintro ⟨-, i, h | h⟩
          · refine ⟨⟨(x.1, i), Finset.mem_filter.2
              ⟨Finset.mem_product.2 ⟨x.2, Finset.mem_univ _⟩, ?_⟩⟩, ?_⟩
            · exact (show x'.1 = _ from h) ▸ x'.2
            · exact Sym2.eq_iff.2 (Or.inl ⟨rfl, Subtype.ext h.symm⟩)
          · refine ⟨⟨(x'.1, i), Finset.mem_filter.2
              ⟨Finset.mem_product.2 ⟨x'.2, Finset.mem_univ _⟩, ?_⟩⟩, ?_⟩
            · exact (show x.1 = _ from h) ▸ x.2
            · exact Sym2.eq_iff.2 (Or.inr ⟨rfl, Subtype.ext h.symm⟩)
        · rintro ⟨b, h⟩
          rw [← h]
          refine ⟨fun h ↦ h2 b.1.2 b.1.2 ?_, b.1.2, Or.inl rfl⟩
          have h4 : p2N_lu d b.1.2 = 0 := by simpa [p2A_latSrc, p2A_latDst, p2N_lu] using h.symm
          rw [h4, add_zero]
  refine ⟨fun {d} y N _ hN ↦ ?_, fun {d} y V ↦ ?_, fun y V ↦ ?_⟩
  · intro G w
    obtain ⟨h1, h2⟩ := p2I_aux_tu N hN
    obtain ⟨h3, h4⟩ := p2I_aux_graph G (p2A_torusdSrc N) (p2A_torusdDst N)
      (fun b b' h ↦ Prod.ext (p2I_aux_step_inj _ h1 h2 b.1 b'.1 b.2 b'.2 h).1
        (p2I_aux_step_inj _ h1 h2 b.1 b'.1 b.2 b'.2 h).2) (fun e ↦ by
        induction e using Sym2.ind with
        | _ x x' =>
          constructor
          · rintro ⟨-, i, h | h⟩
            · exact ⟨(x, i), Sym2.eq_iff.2 (Or.inl ⟨rfl, h.symm⟩)⟩
            · exact ⟨(x', i), Sym2.eq_iff.2 (Or.inr ⟨rfl, h.symm⟩)⟩
          · rintro ⟨b, h⟩
            rw [← h]
            refine ⟨fun h ↦ h2 b.2 b.2 ?_, b.2, Or.inl rfl⟩
            have h4 : p2N_tu N b.2 = 0 := by
              simpa [p2A_torusdSrc, p2A_torusdDst, p2N_tu] using h.symm
            rw [h4, add_zero])
    obtain ⟨h5, h6⟩ := h4 (fun _ ↦ t * ∏ i, y i) w (p2A_dirW (p2A_torusdDir N) y)
      fun b ↦ p2G_stepW_step _ h1 h2 _ b.1 b.2
    refine ⟨h3, h5, fun hy ↦ ?_⟩
    rw [h6, p2N_QT_eq_QDir]
    exact p2A_QG_dir _ _ _ (fun b b' h h' ↦ Prod.ext h' h) t y hy
  · intro G w
    obtain ⟨h1, h2⟩ := p2I_aux_lu d
    obtain ⟨h3, h4⟩ := p2I_aux_graph G (p2A_latSrc V) (p2A_latDst V) (hbox V).1 (hbox V).2
    obtain ⟨h5, h6⟩ := h4 (fun _ ↦ t * ∏ i, y i) w (p2A_dirW (p2A_latDir V) y)
      fun b ↦ p2G_stepW_step _ h1 h2 _ b.1.1 b.1.2
    refine ⟨h3, h5, fun hy ↦ ?_⟩
    rw [h6, p2N_QB_eq_QDir]
    exact p2A_QG_dir _ _ _ (fun b b' h h' ↦ Subtype.ext
      (Prod.ext (congrArg Subtype.val h') h)) t y hy
  · intro G
    obtain ⟨h3, h4⟩ := p2I_aux_graph G (p2A_siteSrc V) (p2A_siteDst V) (hbox V).1 (hbox V).2
    obtain ⟨h5, h6⟩ := h4 (fun _ ↦ t * y ^ 3) (fun _ ↦ y⁻¹) (fun _ ↦ y⁻¹) fun _ ↦ rfl
    refine ⟨fun v ↦ (h3 v).trans (p2A_site_deg V v), h5, fun hy ↦ ?_⟩
    rw [h6, p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (p2A_site_deg_le V)) t y hy, p2A_site_QZ]

end Ising3D
