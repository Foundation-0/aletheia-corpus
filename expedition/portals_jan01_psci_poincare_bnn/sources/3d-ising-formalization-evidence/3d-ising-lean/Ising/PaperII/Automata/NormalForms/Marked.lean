import Ising.PaperII.Automata.NormalForms.Basic

/-!
# Stage AN: the marked expansion of `z P_{T_L}'/P_{T_L}` modulo `2^p`

Let `L = 2n + 3`, `W = W_L(z)` (`cubAN_W`), `ε = cubAK_eps L`, `A = A_L(z)` (`cubAN_A`, the
signed matrix of `W`), `G = A⁻¹ = cubAK_GL L`, and `A = A₀ + z A₁` with `A₁ = cubAN_A1 n`.

* `cubAN_lhs_decomp`: Prop. `mod:prop-euler` (stage AJ, `cubAJ_euler_formula`) applied on the
  decorated torus, with `Haf W = P_{T_L}` (stage AK, `cubAK_main_I61`). The marked series
  `B_p = ∑_{1 ≤ k < p} Ỹ_k` is grouped by the cardinality of the mark sets, the product
  `(z B_p') ∑_{ℓ<p} (-B_p)^ℓ` is expanded into ordered products `z Ỹ_{k₀}' ∏_{i ≥ 1} Ỹ_{k_i}`,
  and the terms with `k₀ + ⋯ + k_ℓ ≥ p` vanish modulo `2^p` since `Ỹ_k ∈ (-2)^k ℤ⟦z⟧`.
* `cubAN_energy_coeff`: the Euler form `E_n = L^{-3} [zⁿ] z P_{T_L}'/P_{T_L}` of stage AC
  (`cubAC_euler`), read over `ℤ` with the ring inverse of `P_{T_L} ∈ ℤ⟦z⟧`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Generic expansion lemmas -/

/-- Expansion of `(z B') ∑_{ℓ<p} (-B)^ℓ` for `B = ∑_{k ∈ K} Y_k`: it equals
`∑_{ℓ<p} ∑_{x ∈ K^{ℓ+1}} (-1)^ℓ z Y_{x₀}' ∏_{i<ℓ} Y_{x_{i+1}}`. -/
theorem cubAN_mk_expand (Y : ℕ → PowerSeries ℤ) (K : Finset ℕ) (p : ℕ) :
    PowerSeries.X * PowerSeries.derivative (∑ k ∈ K, Y k) *
        ∑ ℓ ∈ range p, (-(∑ k ∈ K, Y k)) ^ ℓ =
      ∑ ℓ ∈ range p, ∑ x ∈ Fintype.piFinset (fun _ : Fin (ℓ + 1) ↦ K),
        (-1) ^ ℓ * (PowerSeries.X * PowerSeries.derivative (Y (x 0)) *
          ∏ i : Fin ℓ, Y (x i.succ)) := by
  rw [mul_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have h := prod_univ_sum (fun _ : Fin (ℓ + 1) ↦ K)
    (fun i k ↦ (Fin.cons (fun k ↦ PowerSeries.X * PowerSeries.derivative (Y k))
      (fun _ k ↦ Y k) : Fin (ℓ + 1) → ℕ → PowerSeries ℤ) i k)
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, prod_const, card_univ, Fintype.card_fin] at h
  rw [neg_pow, ← mul_sum, map_sum, mul_sum, mul_left_comm, h]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- If `Y_k = (-2)^k Z_k` for every `k`, then
`z Y_{x₀}' ∏_{i<ℓ} Y_{x_{i+1}} = (-2)^{x₀ + ⋯ + x_ℓ} z Z_{x₀}' ∏_{i<ℓ} Z_{x_{i+1}}`. -/
theorem cubAN_mk_pull (Y Z : ℕ → PowerSeries ℤ) (hY : ∀ k, Y k = (-2) ^ k * Z k) (ℓ : ℕ)
    (x : Fin (ℓ + 1) → ℕ) :
    PowerSeries.X * PowerSeries.derivative (Y (x 0)) * ∏ i : Fin ℓ, Y (x i.succ) =
      (-2) ^ (∑ i, x i) *
        (PowerSeries.X * PowerSeries.derivative (Z (x 0)) * ∏ i : Fin ℓ, Z (x i.succ)) := by
  simp only [hY, cubAJ_derivative_neg_two_pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum,
    Fin.sum_univ_succ, pow_add]
  ring

/-! ### The decorated torus `𝒟_L`, `L = 2n + 3` -/

/-- The marked series of cardinality `k` is divisible by `(-2)^k`:
`Ỹ_k = (-2)^k ∑_{D ⊆ 𝓜, |D| = k} J_A(D)`. -/
theorem cubAN_mk_Ytil (n k : ℕ) :
    cubAN_Ytil n k = (-2) ^ k *
      ∑ D ∈ (cubAJ_markSet (cubAN_W n) (cubAK_eps (2 * n + 3))).powerset.filter
        (fun D ↦ D.card = k), cubAJ_J (cubAN_A n) D := by
  rw [cubAN_Ytil, mul_sum]
  refine sum_congr rfl fun D hD ↦ ?_
  rw [(mem_filter.mp hD).2]

/-- Grouping the mark sets by cardinality: `B_p = ∑_{1 ≤ k ≤ p - 1} Ỹ_k` on the decorated torus
of size `L = 2n + 3`. -/
theorem cubAN_mk_B (n p : ℕ) :
    cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) p = ∑ k ∈ Icc 1 (p - 1), cubAN_Ytil n k := by
  unfold cubAJ_B cubAN_Ytil
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 (p - 1))]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [filter_filter]
    refine sum_congr (filter_congr fun D _ ↦ ?_) fun D _ ↦ rfl
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨by omega, h⟩
  · intro D hD
    rw [mem_filter] at hD
    rw [mem_Icc]
    omega

/-- The signed matrix of `W_L(z)`, `L = 2n + 3`, is `A₀ + z A₁` entrywise, with
`A₀ = A_L(0)` and `A₁ = cubAN_A1 n`. -/
theorem cubAN_mk_A (n : ℕ) (u v : cubAK_Vtx (2 * n + 3)) :
    cubAI_signMat (cubAN_W n) (cubAK_eps (2 * n + 3)) u v =
      PowerSeries.C (cubAK_AL ℤ (2 * n + 3) 0 u v) +
        PowerSeries.X * PowerSeries.C (cubAN_A1 n u v) := by
  have h := congrFun (congrFun (cubAK_pd_AL_X (2 * n + 3)) u) v
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    smul_eq_mul] at h
  exact h

/-- The Pfaffian term of eq. `mod:eq-euler` on the decorated torus is `z` times the first term:
`-∑_{{u,v} ∈ 𝓔, u<v} z (A₁)_{uv} G_{uv} = z · first`. -/
theorem cubAN_mk_first (n : ℕ) :
    -(∑ e ∈ cubAI_graph (cubAN_W n), PowerSeries.X * PowerSeries.C (cubAN_A1 n e.inf e.sup) *
        (cubAI_signMat (cubAN_W n) (cubAK_eps (2 * n + 3)))⁻¹ e.inf e.sup) =
      PowerSeries.X * cubAN_first n := by
  rw [cubAN_first, mul_neg, mul_sum]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  rw [cubAK_GL, cubAK_AL, cubAN_W, mul_assoc]

/-- The torus polynomial has constant coefficient `1`: `P_{T_L}(0) = 1`. -/
theorem cubAN_mk_constantCoeff_torusHtPoly (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (torusHtPoly L : PowerSeries ℤ) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (torusHt_map_poly L)
  rw [torusHt_constantCoeff_graphSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rwa [eq_intCast, Int.cast_eq_one] at h

/-! ### The marked expansion and the Euler form of `E_n` -/

/-- **The marked expansion of `z P'/P` modulo `2^p`** (Prop. `mod:prop-euler` on the decorated
torus of size `L = 2n + 3`, grouped by the cardinalities of the mark sets and truncated at total
cardinality `< p`). -/
theorem cubAN_lhs_decomp (p n : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
          Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ)) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * cubAN_first n +
          ∑ c ∈ (range p).sigma (cubAN_kset p),
            (-1) ^ c.1 * (PowerSeries.X * PowerSeries.derivative (cubAN_Ytil n (c.2 0)) *
              ∏ i : Fin c.1, cubAN_Ytil n (c.2 i.succ))) := by
  have hI : cubAI_Haf (cubAN_W n) = (torusHtPoly (2 * n + 3) : PowerSeries ℤ) :=
    (cubAK_main_I61 (2 * n + 3) (by omega)).1
  have hH : PowerSeries.constantCoeff (cubAI_Haf (cubAN_W n)) = 1 := by
    rw [hI]
    exact cubAN_mk_constantCoeff_torusHtPoly _
  have h0 : PowerSeries.constantCoeff
      (cubAI_Pf (cubAI_signMat (cubAN_W n) (cubAK_eps (2 * n + 3)))) = 1 :=
    cubAK_constantCoeff_Pf_AL (2 * n + 3)
  rw [← hI, cubAJ_euler_formula (cubAN_W n) (cubAK_eps (2 * n + 3)) (cubAK_AL ℤ (2 * n + 3) 0)
    (cubAN_A1 n) (cubAN_mk_A n) hH h0 p, map_add, map_add, cubAN_mk_first, cubAN_mk_B,
    cubAN_mk_expand]
  congr 1
  rw [sum_sigma, map_sum, map_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_sum, map_sum]
  symm
  refine sum_subset (fun x hx ↦ ?_) (fun x hx hxk ↦ ?_)
  · unfold cubAN_kset at hx
    rw [mem_filter, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := hx.1 i
    have h2 : x i ≤ ∑ j, x j := single_le_sum (fun j _ ↦ Nat.zero_le _) (mem_univ i)
    rw [mem_Icc] at h1 ⊢
    omega
  · have hge : p ≤ ∑ i, x i := by
      unfold cubAN_kset at hxk
      rw [mem_filter, Fintype.mem_piFinset] at hxk
      rw [Fintype.mem_piFinset] at hx
      by_contra hlt
      apply hxk
      refine ⟨fun i ↦ ?_, by omega⟩
      have := hx i
      rw [mem_Icc] at this ⊢
      omega
    rw [cubAN_mk_pull _ _ (cubAN_mk_Ytil n) ℓ x, mul_left_comm]
    exact cubAJ_map_neg_two_pow_mul hge _

/-- **The Euler form of `E_n` over `ℤ`**: if `E_n = k ∈ ℤ`, then
`k (2n + 3)³ = [zⁿ] z P_{T_L}'/P_{T_L}`, `L = 2n + 3` (eq. `mod:eq-bulk-torus`). -/
theorem cubAN_energy_coeff (n : ℕ) (k : ℤ) (hk : cubAB_E n = k) :
    k * (2 * n + 3 : ℤ) ^ 3 =
      PowerSeries.coeff n
        (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
          Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ)) := by
  have hE := cubAC_euler (L := 2 * n + 3) (by omega) n (by omega)
  set P : PowerSeries ℤ := (torusHtPoly (2 * n + 3) : PowerSeries ℤ) with hPdef
  have hP1 : PowerSeries.constantCoeff P = 1 := cubAN_mk_constantCoeff_torusHtPoly _
  have hPu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP1]; exact isUnit_one)
  set φ := PowerSeries.map (Int.castRingHom ℚ)
  have hS : cubAC_torusSeries 3 (2 * n + 3) = φ P := by
    rw [cubAC_torusSeries, cubAC_torusIso_three]
  have hφ1 : PowerSeries.constantCoeff (φ P) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hP1, map_one]
  have hinv : (φ P)⁻¹ = φ (Ring.inverse P) := by
    rw [cubAJ_map_inverse _ hPu]
    symm
    apply cubAJ_inverse_eq_of_mul_eq_one
    exact PowerSeries.mul_inv_cancel _ (by rw [hφ1]; exact one_ne_zero)
  rw [hS, hinv, cubAJ_derivative_map, ← PowerSeries.map_X (Int.castRingHom ℚ), ← map_mul,
    ← map_mul, PowerSeries.coeff_map] at hE
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, ← hk, hE]
  simp only [eq_intCast, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hL : ((2 * n + 3 : ℕ) : ℚ) ^ 3 ≠ 0 := by positivity
  push_cast at hL ⊢
  field_simp

end Ising3D
