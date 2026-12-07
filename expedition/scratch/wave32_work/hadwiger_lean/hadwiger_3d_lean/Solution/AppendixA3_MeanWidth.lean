import Solution.AppendixA2_John

open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-!
# Appendix A.3: Proof of Mean-Width Rigidity in John's Position (`03/`, Theorem 3.6, pp. 10 & 19–20)

Formalizes the complete proof of **Theorem 3.6** (`\thmlab{mean-width-rigidity}`) following
**Appendix A.3** (lines 1183–1251) of Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`):
1. Support-function bound `h_Δ(u) ≤ ∑_{s=1}^r c_s |⟨v_s, u⟩|` from Theorem 3.5(i)–(ii),
   `O₃(ℝ)`-invariance `𝔼_u[|⟨v_s, u⟩|] = 𝔼_u[|u₃|] = 1/2`, and `w̄(Δ) ≤ 3`.
2. Equality `w̄(Δ) = 3 ⟹ Δ = Qᵀ([-1, 1]³)` (`Q ∈ O₃(ℝ)`):
   - Pointwise vanishing of `g(u) = ∑ c_s |⟨v_s, u⟩| - h_Δ(u) ≥ 0` on `S²` proved explicitly via
     spherical cap positivity **Equation (2.2)** (`σSphere_cap_pos`: if `g(u₀) > 0`, continuity
     gives `δ ∈ (0, 2)` and `η₀ > 0` with `g ≥ η₀` on `S² ∩ B̄(u₀, δ)`, forcing
     `𝔼_u[g(u)] ≥ η₀ (δ² / 4) > 0`).
   - Evaluating at `u = v_t` (`h_Δ(v_t) = 1 = ∑ c_s ⟨v_s, v_t⟩²`) gives
     `∑ c_s |⟨v_s, v_t⟩|(1 - |⟨v_s, v_t⟩|) = 0`, whence `Orthonormal ℝ v`, `r = 3`, `c_t = 1`.
   - Orthogonal map `Q ∈ O₃(ℝ)` (`R3 ≃ₗᵢ[ℝ] R3`) with rows `v₁ᵀ, v₂ᵀ, v₃ᵀ` gives
     `h_Z(u) = h_Δ(u)` for `Z = Qᵀ([-1, 1]³)`, and Lemma 2.14(i) (`eq_of_supportFn_eq`) yields
     `Δ = Qᵀ([-1, 1]³)`.
3. Converse (`Δ = M([-1, 1]³)` in John's position `⟹ T = M⁻¹ ∈ O₃(ℝ)`, `Δ = Tᵀ([-1, 1]³)`,
   and `w̄(Δ) = 3`):
   - `B³ ⊆ [-1, 1]³ ⟹ M(B³) ⊆ Δ ⟹ |det M| ≤ 1 ⟹ |det T| ≥ 1` (`T = M⁻¹`).
   - Row bounds `‖r_i‖₂ ≤ 1` (`i ∈ {1, 2, 3}`) from `T(B³) ⊆ [-1, 1]³` by testing `u = r_i / ‖r_i‖₂`.
   - **Lagrange's cross-product identity** `1 ≤ |det T|² = ⟨r₁, r₂ × r₃⟩² ≤ ‖r₁‖₂²(‖r₂‖₂²‖r₃‖₂² - ⟨r₂, r₃⟩²) ≤ ‖r₁‖₂²‖r₂‖₂²‖r₃‖₂² ≤ 1`
     across all cyclic row orderings forces `‖r_i‖₂ = 1` and `⟨r_i, r_j⟩ = 0` (`i ≠ j`), hence
     `T ∈ O₃(ℝ)`, `Δ = Tᵀ([-1, 1]³)`, and `w̄(Δ) = 2 𝔼_u[|u₁| + |u₂| + |u₃|] = 3`.
-/

/-! ### Orthogonal Transformation Built from `3` Orthonormal Row Vectors -/

/-- Orthogonal transformation `Q ∈ O₃(ℝ)` (`R3 ≃ₗᵢ[ℝ] R3`) whose rows are `w₀ᵀ, w₁ᵀ, w₂ᵀ` for an
orthonormal triple `w : Fin 3 → R3`: `(Q y)_i = ⟨w_i, y⟩` and `Qᵀ x = Q.symm x = ∑_i x_i w_i`. -/
def orthoEquivOfRows (w : Fin 3 → R3) (hw : Orthonormal ℝ w) : R3 ≃ₗᵢ[ℝ] R3 :=
  (linearIsometryEquivOfOrthonormal hw).symm

@[simp] lemma orthoEquivOfRows_apply_coord (w : Fin 3 → R3) (hw : Orthonormal ℝ w)
    (y : R3) (i : Fin 3) :
    (orthoEquivOfRows w hw y) i = inner ℝ (w i) y := by
  unfold orthoEquivOfRows
  rw [← inner_stdBasisVec i ((linearIsometryEquivOfOrthonormal hw).symm y),
    ← (linearIsometryEquivOfOrthonormal hw).inner_map_map,
    linearIsometryEquivOfOrthonormal_apply hw i,
    LinearIsometryEquiv.apply_symm_apply]

/-- Support function of an orthogonal cube `Qᵀ([-1, 1]³)`:
`h_{Qᵀ([-1, 1]³)}(u) = ∑_{i=1}^3 |(Q u)_i|`. -/
lemma supportFn_ortho_unitCube (Q : R3 ≃ₗᵢ[ℝ] R3) (u : R3) :
    supportFn (Q.symm '' unitCube) u = ∑ i : Fin 3, |(Q u) i| := by
  have hcomp : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hne : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    rintro _ ⟨x, hx, rfl⟩
    have hadj : inner ℝ (Q.symm x) u = inner ℝ x (Q u) := by
      rw [← Q.inner_map_map (Q.symm x) u, Q.apply_symm_apply]
    rw [hadj, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Q u) i * x i ≤ |(Q u) i|
    calc (Q u) i * x i ≤ |(Q u) i * x i| := le_abs_self _
      _ = |(Q u) i| * |x i| := abs_mul _ _
      _ ≤ |(Q u) i| * 1 := by gcongr; exact hx i
      _ = |(Q u) i| := mul_one _
  · let x₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ (Q u) i then (1 : ℝ) else -1)
    have hx₀ : x₀ ∈ unitCube := fun i => by
      change |if 0 ≤ (Q u) i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have hval : inner ℝ (Q.symm x₀) u = ∑ i : Fin 3, |(Q u) i| := by
      rw [← Q.inner_map_map (Q.symm x₀) u, Q.apply_symm_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Q u) i * (if 0 ≤ (Q u) i then (1 : ℝ) else -1) = |(Q u) i|
      split_ifs with hge
      · rw [mul_one, abs_of_nonneg hge]
      · push Not at hge
        rw [mul_neg_one, abs_of_neg hge]
    rw [← hval]
    exact inner_le_supportFn hcomp ⟨x₀, hx₀, rfl⟩ u

/-- Mean width of any orthogonal cube `Qᵀ([-1, 1]³)` (`Q ∈ O₃(ℝ)`):
`w̄(Qᵀ([-1, 1]³)) = 2 𝔼_u[|u₁| + |u₂| + |u₃|] = 3` (`03/`, lines 1249–1250). -/
theorem meanWidth_ortho_unitCube (Q : R3 ≃ₗᵢ[ℝ] R3) :
    meanWidth (Q.symm '' unitCube) = 3 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hcomp : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hne : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  rw [meanWidth_eq_two_expect_supportFn hcomp hne]
  have hsupp : ∀ u : S2,
      supportFn (Q.symm '' unitCube) u.1 = ∑ i : Fin 3, |(sphereMap Q u).1 i| :=
    fun u => supportFn_ortho_unitCube Q u.1
  simp_rw [hsupp]
  rw [integral_comp_sphereMap Q (fun u : S2 => ∑ i : Fin 3, |u.1 i|)]
  have hint : ∀ i : Fin 3, Integrable (fun u : S2 => |u.1 i|) σSphere := fun i =>
    (continuous_abs.comp ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => hint i]
  have hcoord_int : ∀ i : Fin 3, ∫ u : S2, |u.1 i| ∂σSphere = 1 / 2 := by
    intro i
    let ei : R3 := stdBasisVec i
    have hei : ‖ei‖ = 1 := norm_stdBasisVec i
    have heq : (fun u : S2 => |u.1 i|) = fun u : S2 => |inner ℝ ei u.1| := by
      funext u
      rw [inner_stdBasisVec]
    rw [heq, integral_abs_inner_σSphere hei]
  simp_rw [hcoord_int]
  norm_num

/-! ### Explicit Spherical-Cap Positivity Lemma (`03/`, lines 1205–1211) -/

/-- **Spherical-cap vanishing lemma (`03/`, lines 1205–1211, via Eq. (2.2))**:
If `g : S² → ℝ` is continuous and nonnegative (`g ≥ 0`) with `𝔼_u[g(u)] = 0`, then `g = 0`
everywhere on `S²`: if `g(u₀) > 0` at some `u₀ ∈ S²`, continuity gives `δ ∈ (0, 2)` and
`η₀ > 0` with `g ≥ η₀` on `S² ∩ B̄(u₀, δ)`, forcing `𝔼_u[g(u)] ≥ η₀ (δ² / 4) > 0` by Eq. (2.2)
(`σSphere_cap_pos`). -/
theorem eq_zero_on_S2_of_nonneg_integral_eq_zero {g : S2 → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ u : S2, 0 ≤ g u)
    (hg_int_zero : ∫ u : S2, g u ∂σSphere = 0) :
    ∀ u : S2, g u = 0 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hg_int : Integrable g σSphere :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro u₀
  by_contra hne0
  have hpos : 0 < g u₀ := lt_of_le_of_ne (hg_nonneg u₀) (Ne.symm hne0)
  let η₀ : ℝ := g u₀ / 2
  have hη₀_pos : 0 < η₀ := half_pos hpos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuous_iff.mp hg_cont u₀ η₀ hη₀_pos
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_lt2 : δ < 2 := (min_le_right _ _).trans_lt one_lt_two
  let Cap : Set S2 := {u : S2 | dist u.1 u₀.1 ≤ δ}
  have hCap_meas : MeasurableSet Cap :=
    (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hg_ge_on_Cap : ∀ u ∈ Cap, η₀ ≤ g u := by
    intro u hu
    have hdist_lt : dist u u₀ < δ₀ := by
      have h1 : dist u u₀ = dist u.1 u₀.1 := rfl
      rw [h1]
      exact lt_of_le_of_lt hu (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
    have hlt := hδ₀_ball u hdist_lt
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp only [η₀] at hlt ⊢
    linarith
  have hind_le : ∀ u : S2, Cap.indicator (fun _ : S2 => η₀) u ≤ g u := by
    intro u
    by_cases hu : u ∈ Cap
    · rw [Set.indicator_of_mem hu]; exact hg_ge_on_Cap u hu
    · rw [Set.indicator_of_notMem hu]; exact hg_nonneg u
  have hind_int : Integrable (Cap.indicator (fun _ : S2 => η₀)) σSphere :=
    (integrable_const η₀).indicator hCap_meas
  have hint_ind : ∫ u : S2, Cap.indicator (fun _ : S2 => η₀) u ∂σSphere = η₀ * (δ ^ 2 / 4) := by
    obtain ⟨hcap_eq, _⟩ := σSphere_cap_pos u₀ hδ_pos hδ_lt2.le
    rw [integral_indicator hCap_meas, setIntegral_const, smul_eq_mul,
      Measure.real, hcap_eq, ENNReal.toReal_ofReal (by positivity : 0 ≤ δ ^ 2 / 4), mul_comm]
  have hle_int : η₀ * (δ ^ 2 / 4) ≤ ∫ u : S2, g u ∂σSphere := by
    rw [← hint_ind]
    exact integral_mono hind_int hg_int hind_le
  have hprod_pos : 0 < η₀ * (δ ^ 2 / 4) := mul_pos hη₀_pos (by positivity)
  linarith

/-! ### Matrix Representation Helper for `R3 ≃L[ℝ] R3` -/

/-- Matrix in `Mat3` representing a continuous linear map `L : R3 →L[ℝ] R3` in standard coordinates. -/
private def cleToMat3 (L : R3 →L[ℝ] R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => (L (stdBasisVec p.2)) p.1)

private lemma matApply_cleToMat3 (L : R3 →L[ℝ] R3) (x : R3) :
    matApply (cleToMat3 L) x = L x := by
  have hx_sum : x = x 0 • stdBasisVec 0 + x 1 • stdBasisVec 1 + x 2 • stdBasisVec 2 := by
    ext j
    fin_cases j <;> simp [stdBasisVec]
  conv_rhs => rw [hx_sum]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  ext i
  rw [matApply_apply_coord, Fin.sum_univ_three]
  simp only [cleToMat3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (L (stdBasisVec 0)) i * x 0 + (L (stdBasisVec 1)) i * x 1 +
      (L (stdBasisVec 2)) i * x 2 =
    x 0 * (L (stdBasisVec 0)) i + x 1 * (L (stdBasisVec 1)) i + x 2 * (L (stdBasisVec 2)) i
  ring

private lemma toMat_cleToMat3_mul_symm (M : R3 ≃L[ℝ] R3) :
    toMat (cleToMat3 M.toContinuousLinearMap) *
      toMat (cleToMat3 M.symm.toContinuousLinearMap) = 1 := by
  ext i j
  have hvec : matApply (ofMat (toMat (cleToMat3 M.toContinuousLinearMap) *
      toMat (cleToMat3 M.symm.toContinuousLinearMap))) (stdBasisVec j) = stdBasisVec j := by
    rw [matApply_mul, matApply_cleToMat3, matApply_cleToMat3]
    exact M.apply_symm_apply (stdBasisVec j)
  have h := congrArg (fun v : R3 => v i) hvec
  rw [matApply_apply_coord, Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;>
    simp [ofMat, stdBasisVec] at h ⊢ <;>
    exact h

/-! ### Appendix A.3 Main Theorems (`03/`, lines 1183–1251) -/

/-- **Appendix A.3, Part 1 & Forward Equality (lines 1185–1229)**:
For any centrally symmetric convex body `Δ ⊂ ℝ³` in John's position:
1. `meanWidth Δ ≤ 3`, and
2. `meanWidth Δ = 3` implies `Δ = Qᵀ([-1, 1]³)` for some `Q ∈ O₃(ℝ)` (`R3 ≃ₗᵢ[ℝ] R3`). -/
theorem appendix_a3_meanWidth_le_three_and_eq_orthoCube {Δ : Set R3}
    (hΔ : IsConvexBody Δ)
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ)
    (hJohn : IsInJohnPosition Δ) :
    meanWidth Δ ≤ 3 ∧
    (meanWidth Δ = 3 → ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨r, v, c, hr_ge3, _, hv_spec, hv_noncol, hc_pos, hc_sum, _, _, hinner_decomp, hsupport⟩ :=
    appendix_a2_john_decomposition hΔ hΔ_symm hJohn
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  -- Support-function bound `h_Δ(u) ≤ ∑_{s=1}^r c_s |⟨v_s, u⟩|`.
  have hsupp_le_F : ∀ u : R3, supportFn Δ u ≤ F u := by
    intro u
    rw [supportFn_le_iff hΔ.isCompact hΔ.nonempty]
    intro x hx
    rw [hinner_decomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left hcs (hc_pos s).le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hsupport s x hx) (abs_nonneg _)) (hc_pos s).le
      _ = c s * |inner ℝ (v s) u| := by ring
  have hcont_h : Continuous (fun u : S2 => supportFn Δ u.1) :=
    (supportFn_continuous hΔ.isCompact hΔ.nonempty).comp continuous_subtype_val
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hint_h : Integrable (fun u : S2 => supportFn Δ u.1) σSphere :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ)
          continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Expectation `𝔼_u[F(u)] = ∑ c_s (1/2) = 3/2`.
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_spec s).1]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  have hInt_le : ∫ u : S2, supportFn Δ u.1 ∂σSphere ≤ 3 / 2 :=
    (integral_mono hint_h hint_F fun u => hsupp_le_F u.1).trans_eq hInt_F
  have hmw_eq : meanWidth Δ = 2 * ∫ u : S2, supportFn Δ u.1 ∂σSphere :=
    meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty
  have hmw_le3 : meanWidth Δ ≤ 3 := by linarith
  refine ⟨hmw_le3, fun hmw_eq3 => ?_⟩
  -- Equality `w̄(Δ) = 3` gives `𝔼_u[g(u)] = 0` for `g(u) = F(u) - h_Δ(u) ≥ 0`.
  have hInt_h_eq : ∫ u : S2, supportFn Δ u.1 ∂σSphere = 3 / 2 := by linarith
  let g : S2 → ℝ := fun u => F u.1 - supportFn Δ u.1
  have hg_zero : ∀ u : S2, g u = 0 :=
    eq_zero_on_S2_of_nonneg_integral_eq_zero (hcont_F.sub hcont_h)
      (fun u => sub_nonneg.mpr (hsupp_le_F u.1))
      (by dsimp only [g]; rw [integral_sub hint_F hint_h, hInt_F, hInt_h_eq, sub_self])
  have hEq_S2 : ∀ u : S2, supportFn Δ u.1 = F u.1 := fun u => by
    have := hg_zero u; dsimp only [g] at this; linarith
  have hEq_R3 : ∀ u : R3, supportFn Δ u = F u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; rw [supportFn_zero hΔ.nonempty]; simp [F]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hu_eq, supportFn_smul_nonneg hΔ.isCompact hΔ.nonempty hpos.le, hEq_S2 u0]
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [inner_smul_right, abs_mul, abs_of_pos hpos]
      ring
  -- Evaluate at `u = v_t` to deduce `Orthonormal ℝ v`, `r = 3`, and `c_t = 1`.
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun t => (hv_spec t).1, fun {t s} hts => ?_⟩
    have hvt_supp : supportFn Δ (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hΔ.isCompact hΔ.nonempty]
        intro x hx; rw [real_inner_comm]; exact (le_abs_self _).trans (hsupport t x hx)
      · have hvt_mem : v t ∈ Δ :=
          hJohn.1 (by rw [unitBall, Metric.mem_closedBall, dist_zero_right, (hv_spec t).1])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by
                rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow]
          _ ≤ supportFn Δ (v t) := inner_le_supportFn hΔ.isCompact hvt_mem (v t)
    have hF_vt : F (v t) = 1 := (hEq_R3 (v t)).symm.trans hvt_supp
    have hsq_vt : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hinner_decomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) :=
              Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsum_zero : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = 0 := by
      have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
          F (v t) - ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 := by
        dsimp only [F]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF_vt, hsq_vt, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      intro i _
      have habs_le : |inner ℝ (v i) (v t)| ≤ 1 := by
        calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm (v i) (v t)
          _ = 1 := by rw [(hv_spec i).1, (hv_spec t).1, mul_one]
      exact mul_nonneg (mul_nonneg (hc_pos i).le (abs_nonneg _)) (sub_nonneg.mpr habs_le)
    have hterm_s : c s * |inner ℝ (v s) (v t)| * (1 - |inner ℝ (v s) (v t)|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s (Finset.mem_univ s)
    have hne1 : 1 - |inner ℝ (v s) (v t)| ≠ 0 := by
      intro h0
      have habs1 : |inner ℝ (v s) (v t)| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hp | hm
      · have hsq : ‖v s - v t‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, (hv_spec s).1, (hv_spec t).1, hp]; ring
        exact (hv_noncol s t hts.symm).1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      · have hsq : ‖v s + v t‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, (hv_spec s).1, (hv_spec t).1, hm]; ring
        exact (hv_noncol s t hts.symm).2
          (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    have habs0 : |inner ℝ (v s) (v t)| = 0 := by
      rcases mul_eq_zero.mp hterm_s with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact absurd h1a (hc_pos s).ne'
        · exact h1b
      · exact absurd h2 hne1
    dsimp only
    rw [real_inner_comm]
    exact abs_eq_zero.mp habs0
  have hr_le3 : r ≤ 3 := by
    have hcard := hv_ortho.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  have hr_eq : r = 3 := le_antisymm hr_le3 hr_ge3
  have hc_one : ∀ t : Fin r, c t = 1 := by
    intro t
    have h1 := hinner_decomp (v t) (v t)
    rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow, Finset.sum_eq_single t] at h1
    · rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow, mul_one, mul_one] at h1
      exact h1.symm
    · intro s _ hst; simp [hv_ortho.2 hst]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  -- Construct `Q ∈ O₃(ℝ)` with rows `v₁ᵀ, v₂ᵀ, v₃ᵀ` and invoke Lemma 2.14(i) (`eq_of_supportFn_eq`).
  let e : Fin 3 ≃ Fin r := finCongr hr_eq.symm
  let w : Fin 3 → R3 := fun i => v (e i)
  have hw_ortho : Orthonormal ℝ w := hv_ortho.comp e e.injective
  let Q : R3 ≃ₗᵢ[ℝ] R3 := orthoEquivOfRows w hw_ortho
  have hSupp_eq : ∀ u : R3, supportFn Δ u = supportFn (Q.symm '' unitCube) u := by
    intro u
    rw [hEq_R3 u, supportFn_ortho_unitCube Q u]
    dsimp only [F]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Q, w, hc_one (e i)]
  have hcompQ : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hneQ : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  have hconvQ : Convex ℝ (Q.symm '' unitCube) := convex_unitCube.linear_image Q.symm.toLinearMap
  exact ⟨Q, eq_of_supportFn_eq hΔ.isCompact hΔ.nonempty hΔ.convex hcompQ hneQ hconvQ hSupp_eq⟩

/-- **Appendix A.3, Converse (lines 1231–1250)**:
If `Δ = M([-1, 1]³)` (`M ∈ GL₃(ℝ)`) is in John's position, then `T = M⁻¹` belongs to `O₃(ℝ)`
(proved via row norms `‖r_i‖₂ ≤ 1` and **Lagrange's cross-product identity**
`1 ≤ |det T|² = ⟨r₁, r₂ × r₃⟩² ≤ ‖r₁‖₂²(‖r₂‖₂²‖r₃‖₂² - ⟨r₂, r₃⟩²) ≤ ‖r₁‖₂²‖r₂‖₂²‖r₃‖₂² ≤ 1`),
so `Δ = Tᵀ([-1, 1]³)` for an orthogonal transformation `T ∈ O₃(ℝ)` and `w̄(Δ) = 3`. -/
theorem appendix_a3_converse_john_affineCube {Δ : Set R3}
    (hJohn : IsInJohnPosition Δ) (M : R3 ≃L[ℝ] R3) (hΔ_eq : Δ = M '' unitCube) :
    (∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ∧ meanWidth Δ = 3 := by
  let M_mat : Mat3 := cleToMat3 M.toContinuousLinearMap
  let T_mat : Mat3 := cleToMat3 M.symm.toContinuousLinearMap
  -- `B³ ⊆ [-1, 1]³ ⟹ M(B³) ⊆ Δ ⟹ |det M| ≤ 1`.
  have hMB_sub : matApply M_mat '' unitBall ⊆ Δ := by
    rw [hΔ_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, closedBall_subset_unitCube hx, (matApply_cleToMat3 M.toContinuousLinearMap x).symm⟩
  have hdetM_le1 : |matDet M_mat| ≤ 1 := hJohn.2 M_mat hMB_sub
  -- `T = M⁻¹` satisfies `det M · det T = 1`, hence `|det T| ≥ 1` and `(det T)² ≥ 1`.
  have hdet_prod : matDet M_mat * matDet T_mat = 1 := by
    unfold matDet
    rw [← Matrix.det_mul, toMat_cleToMat3_mul_symm M, Matrix.det_one]
  have hdetT_abs_ge1 : 1 ≤ |matDet T_mat| := by
    have hprod_abs : |matDet M_mat| * |matDet T_mat| = 1 := by
      rw [← abs_mul, hdet_prod, abs_one]
    nlinarith [abs_nonneg (matDet T_mat)]
  let T : Matrix (Fin 3) (Fin 3) ℝ := toMat T_mat
  have hdetT_sq_ge1 : 1 ≤ T.det ^ 2 := by
    have h1 : 1 ≤ |T.det| := hdetT_abs_ge1
    nlinarith [h1, sq_abs T.det]
  -- Rows `r_i` of `T = M⁻¹` satisfy `‖r_i‖₂ ≤ 1` because `T(B³) ⊆ [-1, 1]³`.
  let r : Fin 3 → R3 := fun i => rowVec T i
  have hTB_cube : ∀ u ∈ unitBall, ∀ i : Fin 3, |inner ℝ (r i) u| ≤ 1 := by
    intro u hu i
    have hTu_mem : M.symm u ∈ unitCube := by
      have huΔ : u ∈ Δ := hJohn.1 hu
      rw [hΔ_eq] at huΔ
      rcases huΔ with ⟨x, hx, rfl⟩
      rwa [M.symm_apply_apply]
    have hbound_i : |(M.symm u) i| ≤ 1 := hTu_mem i
    have hcoord : (M.symm u) i = inner ℝ (r i) u :=
      (congrArg (fun v : R3 => v i) (matApply_cleToMat3 M.symm.toContinuousLinearMap u).symm).trans
        (matApply_coord_eq_inner_rowVec T_mat u i)
    rwa [hcoord] at hbound_i
  have hr_norm_le1 : ∀ i : Fin 3, ‖r i‖ ≤ 1 := by
    intro i
    by_cases hri0 : r i = 0
    · rw [hri0, norm_zero]; exact zero_le_one
    · have hpos : 0 < ‖r i‖ := norm_pos_iff.mpr hri0
      let u : R3 := ‖r i‖⁻¹ • r i
      have hu_ball : u ∈ unitBall := by
        rw [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hbound := hTB_cube u hu_ball i
      dsimp only [u] at hbound
      rw [inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖r i‖⁻¹ * ‖r i‖ ^ 2 = ‖r i‖ by field_simp,
        abs_of_pos hpos] at hbound
      exact hbound
  have hr_sq_le1 : ∀ i : Fin 3, ‖r i‖ ^ 2 ≤ 1 := fun i => by
    nlinarith [norm_nonneg (r i), hr_norm_le1 i]
  -- Lagrange's cross-product identity across cyclic row orderings forces `Orthonormal ℝ r`.
  have hlagrange_step : ∀ (i j k : Fin 3),
      T.det = inner ℝ (r i) (cross3 (r j) (r k)) →
      ‖r i‖ = 1 ∧ inner ℝ (r j) (r k) = 0 := by
    intro i j k hdet_eq
    have hcs_sq : (inner ℝ (r i) (cross3 (r j) (r k))) ^ 2 ≤
        ‖r i‖ ^ 2 * ‖cross3 (r j) (r k)‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (r i) (cross3 (r j) (r k))
      nlinarith [hcs, abs_nonneg (inner ℝ (r i) (cross3 (r j) (r k))),
        sq_abs (inner ℝ (r i) (cross3 (r j) (r k)))]
    have hchain1 : 1 ≤ ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) := by
      calc (1 : ℝ) ≤ T.det ^ 2 := hdetT_sq_ge1
        _ = (inner ℝ (r i) (cross3 (r j) (r k))) ^ 2 := by rw [hdet_eq]
        _ ≤ ‖r i‖ ^ 2 * ‖cross3 (r j) (r k)‖ ^ 2 := hcs_sq
        _ = ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) := by
            rw [norm_cross3_sq]
    have hri_sq : 0 ≤ ‖r i‖ ^ 2 := sq_nonneg _
    have hrj_sq : 0 ≤ ‖r j‖ ^ 2 := sq_nonneg _
    have hrk_sq : 0 ≤ ‖r k‖ ^ 2 := sq_nonneg _
    have hjk_le1 : ‖r j‖ ^ 2 * ‖r k‖ ^ 2 ≤ 1 := by
      nlinarith [hr_sq_le1 j, hr_sq_le1 k]
    have hchain2 : ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) ≤
        ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (inner ℝ (r j) (r k))]) hri_sq
    have hchain3 : ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2) ≤ 1 := by
      nlinarith [hr_sq_le1 i, hjk_le1]
    have hri_sq_eq1 : ‖r i‖ ^ 2 = 1 := by nlinarith [hr_sq_le1 i]
    have hri_eq1 : ‖r i‖ = 1 := by nlinarith [norm_nonneg (r i)]
    have hjk_orth_sq : (inner ℝ (r j) (r k)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (inner ℝ (r j) (r k))]
    exact ⟨hri_eq1, sq_eq_zero_iff.mp hjk_orth_sq⟩
  obtain ⟨hr0_norm, h12_orth⟩ := hlagrange_step 0 1 2 (det_eq_inner_row0_cross T)
  obtain ⟨hr1_norm, h20_orth⟩ := hlagrange_step 1 2 0 (det_eq_inner_row1_cross T)
  obtain ⟨hr2_norm, h01_orth⟩ := hlagrange_step 2 0 1 (det_eq_inner_row2_cross T)
  have hr_ortho : Orthonormal ℝ r := by
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · fin_cases i
      · exact hr0_norm
      · exact hr1_norm
      · exact hr2_norm
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h01_orth
      · rw [real_inner_comm]; exact h20_orth
      · rw [real_inner_comm]; exact h01_orth
      · exact (hij rfl).elim
      · exact h12_orth
      · exact h20_orth
      · rw [real_inner_comm]; exact h12_orth
      · exact (hij rfl).elim
  -- `T ∈ O₃(ℝ)` coincides with `orthoEquivOfRows r hr_ortho`, so `M = T⁻¹ = Tᵀ`.
  let Q : R3 ≃ₗᵢ[ℝ] R3 := orthoEquivOfRows r hr_ortho
  have hQ_eq_Msymm : ∀ y : R3, Q y = M.symm y := by
    intro y
    ext i
    rw [orthoEquivOfRows_apply_coord, ← matApply_coord_eq_inner_rowVec, matApply_cleToMat3]
    rfl
  have hM_eq_Qsymm : ∀ x : R3, M x = Q.symm x := by
    intro x
    apply Q.injective
    rw [Q.apply_symm_apply, hQ_eq_Msymm, M.symm_apply_apply]
  have hΔ_ortho : Δ = Q.symm '' unitCube := by
    rw [hΔ_eq]
    ext y
    simp only [Set.mem_image, hM_eq_Qsymm]
  exact ⟨⟨Q, hΔ_ortho⟩, hΔ_ortho ▸ meanWidth_ortho_unitCube Q⟩

end

end Hadwiger3D
