import Ising.Shared.Analyticity.Pressure.FieldPolymer

/-!
# Zero-freeness of the partition function in a polydisc of coupling and field

The Ott expansion with a complex magnetic field. The local factor of the coarse block `v` is
`exp (z H_v + w M_v) - 1`, with `H_v` the block energy (`ottExp_energy`) and `M_v` the block
magnetisation (`ottField_mag`), so that

  `Z_Λ(β + z, w) / Z_Λ(β, 0) = E[∏_v (1 + exp (z H_v + w M_v) - 1)]`.

These factors are local and, for `‖z‖, ‖w‖ ≤ ε_z / 2`, bounded by `e^{-a_L}`; the general stage G
of `OttFieldPolymer.lean` gives

* `ottField_partitionFn_ne_zero`: `Z_{Λ_N}(β + z, w) ≠ 0` for admissible constants;
* `ottField_zeroFree`: if `0 < β₀` and the two-point function at `β₀` is summable, there are
  `ε > 0` and `s ≥ 1` such that the partition function of every cube of side `N s` has no zero
  in the polydisc `‖z‖ < ε`, `‖w‖ < ε` (coupling `β₀ + z`, field `w`).

Only summability AT `β₀` is used (`ottField_blockOK_of_summable`), not `β₀ < β_c`.
-/

namespace Ising3D

/-- The total magnetisation `Σ_{x ∈ Λ} σ_x` of the configuration with set of minus spins `S`. -/
noncomputable def ottField_totalMag (Λ S : Finset Site) : ℝ := ∑ x ∈ Λ, spin S x

/-- The block magnetisation `M_j(σ) = Σ σ_x` over the sites `x` of `Λ_N` in the coarse block
`j`. -/
noncomputable def ottField_mag (L N : ℕ) (j : Site) (σ : Finset Site) : ℝ :=
  ∑ x ∈ (ottBox_region L N).filter (fun x ↦ ottBox_index L x = j), spin σ x

/-- The local factor `exp (z H_j(σ) + w M_j(σ)) - 1` of the expansion in the coupling and the
field. -/
noncomputable def ottField_factor (L N : ℕ) (z w : ℂ) (j : Site) (σ : Finset Site) : ℂ :=
  Complex.exp (z * (ottExp_energy L N j σ : ℂ) + w * (ottField_mag L N j σ : ℂ)) - 1

/-- The magnetisation is bounded by the number of sites. -/
theorem ottField_abs_totalMag_le (Λ S : Finset Site) : |ottField_totalMag Λ S| ≤ Λ.card := by
  unfold ottField_totalMag
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_spin]

/-- On the isotropic line, the complex partition function in a field is
`Σ_S exp (K · bondSum S + w · mag S)`. -/
theorem ottField_partitionFn_iso (Λ : Finset Site) (K w : ℂ) :
    ottLimitPartitionFn Λ (fun _ ↦ K) w = ∑ S ∈ Λ.powerset,
      Complex.exp (K * (ottLimitBondSum Λ S : ℂ) + w * (ottField_totalMag Λ S : ℂ)) := by
  unfold ottLimitPartitionFn ottLimitBondSum ottField_totalMag
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  push_cast
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The block magnetisations sum to the magnetisation of the cube `Λ_N`. -/
theorem ottField_sum_mag (L N : ℕ) (σ : Finset Site) :
    ∑ v ∈ ottBox_coarse N, ottField_mag L N v σ = ottField_totalMag (ottBox_region L N) σ := by
  unfold ottField_mag ottField_totalMag
  exact Finset.sum_fiberwise_of_maps_to (fun x hx ↦ ottExp_index_mem_coarse hx) _

/-- `∏_{v ∈ LL} (1 + f_v(σ)) = exp (z · bondSum σ + w · mag σ)`. -/
theorem ottField_prod_one_add_factor (L N : ℕ) (z w : ℂ) (σ : Finset Site) :
    ∏ v ∈ ottBox_coarse N, (1 + ottField_factor L N z w v σ) =
      Complex.exp (z * (ottLimitBondSum (ottBox_region L N) σ : ℂ) +
        w * (ottField_totalMag (ottBox_region L N) σ : ℂ)) := by
  simp only [ottField_factor, add_sub_cancel]
  rw [← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← ottExp_sum_energy, ← ottField_sum_mag, Complex.ofReal_sum, Complex.ofReal_sum]

/-- The block magnetisation `M_v` only depends on the configuration on the enlarged block
`{v}⁺`. -/
theorem ottField_mag_congr {L N : ℕ} {v : Site} {σ σ' : Finset Site}
    (h : ∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) :
    ottField_mag L N v σ = ottField_mag L N v σ' := by
  unfold ottField_mag
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hxΛ, rfl⟩ := Finset.mem_filter.1 hx
  unfold spin
  simp only [h x (ottExp_mem_plusRegion hxΛ fun i ↦ ⟨le_rfl, by omega⟩)]

/-- The local factors of the expansion in the coupling and the field are local. -/
theorem ottField_factor_congr {L N : ℕ} (z w : ℂ) (v : Site) (σ σ' : Finset Site)
    (h : ∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) :
    ottField_factor L N z w v σ = ottField_factor L N z w v σ' := by
  unfold ottField_factor
  rw [ottExp_energy_congr h, ottField_mag_congr h]

/-- **Expansion of the ratio of partition functions in the coupling and the field.** For all
complex `z`, `w`: `Z_Λ(β + z, w) = Z_Λ(β, 0) · E[∏_{v ∈ LL} (1 + f_v(s_T))]` on the cube
`Λ = Λ_N`, with `f_v = exp (z H_v + w M_v) - 1`. -/
theorem ottField_partitionFn_eq_expect (β : ℝ) (l S L K N M : ℕ) (z w : ℂ) :
    ottLimitPartitionFn (ottBox_region L N) (fun _ ↦ (β : ℂ) + z) w =
      (partitionFn (ottBox_region L N) (fun _ ↦ β) 0 : ℂ) *
        ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
          ∏ v ∈ ottBox_coarse N,
            (1 + ottField_factor L N z w v (ottEnc_final l S L K N M ω))) := by
  have h := ottExp_expect_global β (ottConst_q l) (ottBox_region L N) l S (M * K) le_rfl
    (fun σ ↦ Complex.exp (z * (ottLimitBondSum (ottBox_region L N) σ : ℂ) +
      w * (ottField_totalMag (ottBox_region L N) σ : ℂ)))
  simp only [ottField_prod_one_add_factor]
  unfold ottEnc_final
  rw [h, ottField_partitionFn_iso]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [ottExp_boltzmann_iso, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A coarse block contains at most `(2 L + 1)³` sites of `Λ_N`: a site with block index `j` is
determined by the residues of its coordinates modulo `2 L + 1`. -/
theorem ottField_card_index_le (L N : ℕ) (j : Site) :
    ((ottBox_region L N).filter (fun x ↦ ottBox_index L x = j)).card ≤ (2 * L + 1) ^ 3 := by
  have hs0 : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  calc _ ≤ (box ![2 * L + 1, 2 * L + 1, 2 * L + 1]).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ fun i ↦ x i % (2 * (L : ℤ) + 1)) ?_ ?_
        · intro x _
          simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico]
          intro i
          refine ⟨Int.emod_nonneg _ hs0.ne', ?_⟩
          have h := Int.emod_lt_of_pos (x i) hs0
          fin_cases i <;> simpa using h
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
          funext i
          have ha' := congrFun ha.2 i
          have hb' := congrFun hb.2 i
          have h1' := congrFun hab i
          simp only [ottBox_index] at ha' hb' h1'
          rw [← Int.mul_ediv_add_emod (a i) (2 * (L : ℤ) + 1),
            ← Int.mul_ediv_add_emod (b i) (2 * (L : ℤ) + 1), ha', hb', h1']
    _ = (2 * L + 1) ^ 3 := by
        rw [card_box]
        show (2 * L + 1) * (2 * L + 1) * (2 * L + 1) = _
        ring

/-- The block magnetisation is bounded by the number of sites of a block: `|M_v| ≤ (2L+1)³`. -/
theorem ottField_abs_mag_le (L N : ℕ) (j : Site) (σ : Finset Site) :
    |ottField_mag L N j σ| ≤ (2 * (L : ℝ) + 1) ^ 3 := by
  unfold ottField_mag
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_spin, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast ottField_card_index_le L N j

/-- For `‖z‖, ‖w‖ ≤ ε_z / 2` the local factors are small: `‖f_v(σ)‖ ≤ e^{-a_L}`. -/
theorem ottField_norm_factor_le {l L K : ℕ} (N : ℕ) {z w : ℂ}
    (hz : ‖z‖ ≤ ottConst_epsz l L K / 2) (hw : ‖w‖ ≤ ottConst_epsz l L K / 2)
    (j : Site) (σ : Finset Site) :
    ‖ottField_factor L N z w j σ‖ ≤ Real.exp (-ottConst_aL l L K) := by
  have hb : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ 3 := by positivity
  have hε := ottConst_epsz_pos l L K
  have hu : ‖z * (ottExp_energy L N j σ : ℂ) + w * (ottField_mag L N j σ : ℂ)‖ ≤
      Real.log (1 + Real.exp (-ottConst_aL l L K)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 : ‖z‖ * |ottExp_energy L N j σ| ≤
        ottConst_epsz l L K / 2 * (3 * (2 * (L : ℝ) + 1) ^ 3) :=
      mul_le_mul hz (ottExp_abs_energy_le L N j σ) (abs_nonneg _) (by positivity)
    have h2 : ‖w‖ * |ottField_mag L N j σ| ≤
        ottConst_epsz l L K / 2 * (2 * (L : ℝ) + 1) ^ 3 :=
      mul_le_mul hw (ottField_abs_mag_le L N j σ) (abs_nonneg _) (by positivity)
    have h3 : ottConst_epsz l L K * (3 * (2 * (L : ℝ) + 1) ^ 3) =
        Real.log (1 + Real.exp (-ottConst_aL l L K)) := by
      unfold ottConst_epsz
      field_simp
    have h4 : 0 ≤ ottConst_epsz l L K * (2 * (L : ℝ) + 1) ^ 3 := by positivity
    linarith
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum
    (z * (ottExp_energy L N j σ : ℂ) + w * (ottField_mag L N j σ : ℂ)) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  unfold ottField_factor
  refine h.trans ?_
  calc Real.exp ‖z * (ottExp_energy L N j σ : ℂ) + w * (ottField_mag L N j σ : ℂ)‖ - 1
      ≤ Real.exp (Real.log (1 + Real.exp (-ottConst_aL l L K))) - 1 := by
        gcongr
    _ = Real.exp (-ottConst_aL l L K) := by
        rw [Real.exp_log (by positivity)]
        ring

/-- **Zero-freeness of the partition function of a cube in the coupling and the field.** For
admissible constants, `K ≥ 1` and `‖z‖, ‖w‖ ≤ ε_z / 2`: `Z_{Λ_N}(β + z, w) ≠ 0`. -/
theorem ottField_partitionFn_ne_zero {β : ℝ} {l S L K N M : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) (hL : 3 * l + 1 ≤ L) (hK : 1 ≤ K)
    (hc : Real.log 2 ≤ ottConst_c l L K)
    (hsmall : 2 * Real.exp (-ottConst_cL l L K) * 26 ^ 2 * Real.exp 27 ≤ 1 / 2)
    (hM : N ^ 3 + 3 ≤ M) {z w : ℂ} (hz : ‖z‖ ≤ ottConst_epsz l L K / 2)
    (hw : ‖w‖ ≤ ottConst_epsz l L K / 2) :
    ottLimitPartitionFn (ottBox_region L N) (fun _ ↦ (β : ℂ) + z) w ≠ 0 := by
  rw [ottField_partitionFn_eq_expect β l S L K N M z w]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (partitionFn_pos _ _ 0).ne')
    (ottField_expect_ne_zero hB hS hL hK hc hsmall hM (ottField_factor_congr z w)
      (ottField_norm_factor_le N hz hw))

/-- **The block radius from summability.** If `0 < β` and the two-point function at `β` is
summable, then `l = ottConst_l β` satisfies `ottConst_blockOK` (no comparison with the critical
coupling is needed). -/
theorem ottField_blockOK_of_summable {β : ℝ} (hβ : 0 < β) (hχ : Summable (twoPoint β)) :
    ottConst_blockOK β (ottConst_l β) := by
  refine ⟨hβ, hχ, ?_⟩
  have h := Nat.le_ceil (24 * ottConst_chi β)
  unfold ottConst_l
  linarith

/-- **Zero-free polydisc, uniformly in the volume.** If `0 < β₀` and the two-point function at
`β₀` is summable, there are `ε > 0` and `s ≥ 1` such that the partition function of every cube
of side `N s`, `N ≥ 1`, at the complex coupling `β₀ + z` and the complex field `w`, has no zero
in the polydisc `‖z‖ < ε`, `‖w‖ < ε`. -/
theorem ottField_zeroFree {β₀ : ℝ} (hβ : 0 < β₀) (hχ : Summable (twoPoint β₀)) :
    ∃ (ε : ℝ) (s : ℕ), 0 < ε ∧ 1 ≤ s ∧ ∀ N : ℕ, 1 ≤ N → ∀ z w : ℂ, ‖z‖ < ε → ‖w‖ < ε →
      ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ) + z) w ≠ 0 := by
  obtain ⟨hL, hc, hsmall⟩ := ottConst_scaleOK_L β₀
  refine ⟨ottConst_epsz (ottConst_l β₀) (ottConst_L β₀)
      (ottConst_K (ottConst_l β₀) (ottConst_L β₀)) / 2,
    2 * ottConst_L β₀ + 1, half_pos (ottConst_epsz_pos _ _ _), by omega, fun N _ z w hz hw ↦ ?_⟩
  exact ottField_partitionFn_ne_zero (S := ottConst_S β₀ (ottConst_l β₀)) (M := ottConst_M N)
    (ottField_blockOK_of_summable hβ hχ) (ottConst_sweepOK_S β₀ _) (by omega)
    (ottConst_K_pos _ _) hc hsmall le_rfl hz.le hw.le

end Ising3D
