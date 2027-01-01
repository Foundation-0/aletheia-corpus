import Ising.Shared.Isotropic.Extraction.Point

/-!
# Ramification of the theta fields at finite places (`lem:diff`) and the gauge in `y`

The finite-place clauses of Lemma `lem:diff` of `ising_obstructions_combined.tex`, in the form
available with the library's objects for `L_d = artTower_Ly n` over `F₂(y)` (`d = 2ⁿ`):

* `combI2_diff_infty_aux`: the library's valuation `V = -deg N` at `y = ∞` (one place, `e = d`,
  `f = 1`), from `artTowerC3_level` and `combI_V_y`;
* `combI2_diff_AS_y_aux`: `L_{2d} = L_d ⊕ L_d w_n`, `w_n ∉ L_d`, `w_n² + w_n = A_n`, and the
  Artin–Schreier parameter `A_n = b^{4ⁿ} ((g_{n+1} + g_n)/g_{n+1})²` lies in `R`, the integral
  closure of `F₂[y, 1/(y(1+y))]` (the theta generators `g_k` are units of `R`);
* `combI2_diff_split_zero_aux`: the number of `F₂(y)`-embeddings of `L_d` into `F₂((y))` (the
  completion at `y = 0`) is `d` (`L_d/F₂(y)` is Galois, `artTowerC4I_isGalois`);
* `combI2_diff_split_one_aux`: the twist `τ` (`y ↦ 1 + y`, `artTowerC4I_tau`) composed with the `d`
  automorphisms gives `d` distinct ring homomorphisms `L_d → F₂((t))` over `y ↦ 1 + t`;
* `combI2_gauge_y_aux`: the gauge factors at the `b`- and `a`-points are units of `R`
  (`artTowerC4I_V_good`), the base change of the divisor clause of `lem:gauge`;
* `combI2_diff_AS_x_aux`: in the coordinate `x`, the quadratic step `u_{n+1,1}` of `K_{2d}/K_d` has
  coefficients integral over `F₂[x]` and derivative `u_{n,1}`, a unit of the integral closure of
  `F₂[x, x⁻¹]`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- **The place at infinity of `L_d`**: the library's statement `artTowerC3_level` together with
`V(y) = -d`. -/
theorem combI2_diff_infty_aux (n : ℕ) :
    artTowerC3_Ultra (artTower_Ly n) ∧
      (∀ k : ℤ, ∃ c ∈ artTower_Ly n, c ≠ 0 ∧ artTowerC3_V (artTower_Ly n) c = k) ∧
      (∀ u ∈ artTower_Ly n, u ≠ 0 → artTowerC3_V (artTower_Ly n) u = 0 →
        u + 1 = 0 ∨ 0 < artTowerC3_V (artTower_Ly n) (u + 1)) ∧
      artTowerC3_V (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n := by
  obtain ⟨η, hU, hsurj, hres, -⟩ := artTowerC3_level n
  exact ⟨hU, hsurj, hres, combI_V_y n⟩

/-- The theta generators `g_k` of the tower in `y` lie in `R`. -/
theorem combI2_g_mem_R (k : ℕ) : artTowerC4I_g k ∈ artTowerC4I_R := by
  rcases k with _ | k
  · rw [artTowerC4I_g_zero]
    exact zero_mem _
  · rw [artTowerC4I_g_succ]
    exact artTowerC4I_HR_le (artTowerC4I_U_good _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero
      (by rw [artTowerC4I_delta_b]; exact artTowerC4I_good_b) k 1 odd_one).1

/-- The theta generators `g_{k+1}` are units of `R`. -/
theorem combI2_g_inv_mem_R (k : ℕ) : (artTowerC4I_g (k + 1))⁻¹ ∈ artTowerC4I_R := by
  rw [artTowerC4I_g_succ]
  exact (artTowerC4I_U_good _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero
    (by rw [artTowerC4I_delta_b]; exact artTowerC4I_good_b) k 1 odd_one).2.2

/-- **Each step of the tower in `y` is Artin–Schreier with a parameter integral away from
`y = 0, 1, ∞`.** -/
theorem combI2_diff_AS_y_aux (n : ℕ) :
    artTowerC4I_w n ∈ artTower_Ly (n + 1) ∧ artTowerC4I_w n ∉ artTower_Ly n ∧
      (∀ x ∈ artTower_Ly (n + 1), ∃ a ∈ artTower_Ly n, ∃ b ∈ artTower_Ly n,
        x = a + b * artTowerC4I_w n) ∧
      artTowerC4I_w n ^ 2 + artTowerC4I_w n = artTowerC4I_A n ∧
      artTowerC4I_A n ∈ artTowerC4I_R := by
  refine ⟨artTowerC4I_w_mem n, fun hw ↦ ?_, fun x hx ↦ artTowerC4I_repr n hx,
    artTowerC4I_w_sq n, ?_⟩
  · have h := artTowerC4I_repr_unique n (neg_mem hw) (one_mem _)
      (by rw [one_mul, neg_add_cancel])
    exact one_ne_zero h.2
  · rw [artTowerC4I_A_eq, div_eq_mul_inv]
    exact mul_mem (pow_mem (artTowerC4I_HR_le artTowerC4I_good_b.1) _)
      (pow_mem (mul_mem (add_mem (combI2_g_mem_R _) (combI2_g_mem_R _)) (combI2_g_inv_mem_R n)) 2)

/-- **Complete splitting at `y = 0`**: `L_d` has exactly `d` embeddings over `F₂(y)` into
`F₂((y))`. -/
theorem combI2_diff_split_zero_aux (n : ℕ) : Nat.card (artTower_Ly n →ₐ[𝔽] Ω) = 2 ^ n := by
  have hG := artTowerC4I_isGalois n
  rw [← Field.finSepDegree_eq_of_adjoin_splits 𝔽 (artTower_Ly n) Ω
    (IntermediateField.adjoin_univ 𝔽 (artTower_Ly n)), Field.finSepDegree_eq_finrank_of_isSeparable,
    (artIndep_S_basis n).1]
  intro s _
  refine ⟨Algebra.IsIntegral.isIntegral s, ?_⟩
  have hN : Normal 𝔽 (artTower_Ly n) := hG.to_normal
  have h := (Normal.splits hN s).map (algebraMap (artTower_Ly n) Ω)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h

/-- The twist `τ : L_d → F₂((y))` (`y ↦ 1 + y`) as a ring homomorphism. -/
noncomputable def combI2_tauHom (n : ℕ) : artTower_Ly n →+* Ω where
  toFun x := artTowerC4I_tau n x
  map_one' := (artTowerC4I_tau_homOn n).1
  map_mul' x y := (artTowerC4I_tau_homOn n).2.2 x x.2 y y.2
  map_zero' := artTowerC4I_HomOn_zero (artTowerC4I_tau_homOn n)
  map_add' x y := (artTowerC4I_tau_homOn n).2.1 x x.2 y y.2

/-- **Complete splitting at `y = 1`**: `τ ∘ σ`, `σ ∈ Gal(L_d/F₂(y))`, are `d` distinct ring
homomorphisms `L_d → F₂((t))` extending `r(y) ↦ r(1 + t)`. -/
theorem combI2_diff_split_one_aux (n : ℕ) :
    Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) = 2 ^ n ∧
      ∃ f : (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) → (artTower_Ly n →+* Ω), Function.Injective f ∧
        ∀ σ (r : 𝔽), f σ (algebraMap 𝔽 (artTower_Ly n) r) =
          algebraMap 𝔽 Ω (artTowerC4I_alpha r) := by
  refine ⟨artTowerC4I_card_gal n, fun σ ↦ (combI2_tauHom n).comp σ.toAlgHom.toRingHom, ?_, ?_⟩
  · intro σ σ' h
    refine AlgEquiv.ext fun x ↦ ?_
    have h1 := congrArg (fun f : artTower_Ly n →+* Ω ↦ f x) h
    exact (combI2_tauHom n).injective h1
  · intro σ r
    show artTowerC4I_tau n ((σ (algebraMap 𝔽 (artTower_Ly n) r) : artTower_Ly n) : Ω) = _
    rw [AlgEquiv.commutes]
    exact artTowerC4I_tau_bot n r

/-- **`lem:gauge`, divisor clause after base change to `y`**: `V_d(b)`, `V_d(a)` are good. -/
theorem combI2_gauge_y_aux (n : ℕ) :
    artTowerC4I_Good (((modTwoComp (thetaTowerV n) artTowerC4_s : (ZMod 2)⟦X⟧) : Ω)) ∧
      artTowerC4I_Good (((modTwoComp (thetaTowerV n) (artTowerC4_s ^ 3) : (ZMod 2)⟦X⟧) : Ω)) :=
  ⟨artTowerC4I_V_good _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero
      (by rw [artTowerC4I_delta_b]; exact artTowerC4I_good_b) n,
    artTowerC4I_V_good _ artTowerC4I_s3_constantCoeff artTowerC4I_s3_ne_zero
      (by rw [artTowerC4I_delta_a, artTowerC4I_a]; exact artTowerC4I_good_a) n⟩

/-- **The quadratic steps in the coordinate `x`**. -/
theorem combI2_diff_AS_x_aux (n : ℕ) :
    thetaTowerU combI2_q0 (n + 1) 1 ^ 2 +
        thetaTowerU combI2_q0 n 1 * thetaTowerU combI2_q0 (n + 1) 1 +
        combI2_x ^ 4 ^ n * thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) ^ 2 = 0 ∧
      IsIntegral 𝔸 (thetaTowerU combI2_q0 n 1) ∧
      IsIntegral 𝔸 (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1)) ∧
      (thetaTowerU combI2_q0 n 1)⁻¹ ∈ combI2_Rx := by
  have hodd : Odd ((2 : ℤ) ^ (n + 1) - 1) :=
    Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) odd_one
  have hq := thetaTowerField_U_quadratic _ combI2_q0_spec_aux.1 n 1 odd_one
  rw [combI2_Delta_q0] at hq
  exact ⟨hq, (combI2_U_int n odd_one).1, (combI2_U_int n hodd).1, (combI2_U_int n odd_one).2.2⟩

end Ising3D
