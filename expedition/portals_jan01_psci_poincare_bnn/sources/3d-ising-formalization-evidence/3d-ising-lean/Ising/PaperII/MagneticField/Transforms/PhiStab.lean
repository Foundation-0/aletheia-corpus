import Ising.PaperII.MagneticField.Transforms.PhiSpec
import Ising.PaperII.MagneticField.Transforms.PhiPlace
import Ising.PaperII.MagneticField.Transforms.PhiFormal
import Ising.PaperII.MagneticField.Transforms.PhiNorm
import Ising.PaperII.Cubic.Lattices.Bridge

/-!
# Stage ExAI (first part): exact stabilisation of `L^{-3} log P_L(v, q)`

`cubic_ising_onsager.tex`, equation `field:local-phi` (tex l.774-777, inventory J64) and the
locality argument of the appendix (tex l.4000, inventory J116).

* `exAI_P_eq_rename`: `P_L(v, q)` is the polynomial `exAI_edgeP (infraEdges L)` with independent
  edge activities, specialised at `x_e = v`;
* `exAI_coeff_logP_eq_sum`: `[v^m q^k] log P_L = ∑ exAI_edgeLam μ k` over the edge
  multiplicities `μ` of total degree `m` on the torus;
* `exAI_phiCoeff m k`: the class sum over the infinite lattice, the sum of the connected
  coefficients `exAI_edgeLam ρ k` over the normal representatives `ρ` (one for each translation
  class) of the edge multiplicities of total degree `m` of `𝕃_3`;
* `exAI_coeff_logP_eq_phiCoeff`: for `L ≥ 3` and `m < L`,
  `[v^m q^k] log P_L = L³ · exAI_phiCoeff m k` ("rooted connected supports lift uniquely");
* `exAI_coeff_Phi`, `exAI_coeff_logP_stable`: `[v^m q^k] Φ = exAI_phiCoeff m k`, and
  `[v^m q^k] log P_L = L³ [v^m q^k] Φ` for `L ≥ 3`, `m < L` (exact stabilisation);
* `exAI_coeff_logP_qdeg`, `exAI_coeff_Phi_qdeg`: the coefficients with `k > m` vanish;
* `exAI_coeff_logP_q0`, `exAI_coeff_Phi_q0`: at `q = 0`, `log P_L(v, 0)` is the logarithm of the
  even-subgraph polynomial of the torus and `Φ(v, 0) = F₃(v)`;
* `exAI_coeff_Phi_v0`: `Φ(0, q) = 0`.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

noncomputable section

/-! ### The torus polynomial as a specialisation -/

/-- `P_L(v, q)` is the polynomial with independent edge activities of the torus graph,
specialised at `x_e = v`. -/
theorem exAI_P_eq_rename (L : ℕ) [NeZero L] :
    exAI_P L = MvPolynomial.rename exAI_spec (exAI_edgeP (infraEdges L)) := by
  rw [exAI_P, exAI_edgeP, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have h1 : ∀ x : Sym2 (InfraSite L), exAI_spec (some x) = 0 := fun _ ↦ rfl
  have h2 : exAI_spec (none : Option (Sym2 (InfraSite L))) = 1 := rfl
  rw [map_mul, map_prod, map_pow, exAI_odd_eq_bdry]
  simp only [MvPolynomial.rename_X, h1, h2, Finset.prod_const]

/-- `P_L(0, 0) = 1`. -/
theorem exAI_constantCoeff_P (L : ℕ) [NeZero L] :
    MvPolynomial.constantCoeff (exAI_P L) = 1 := by
  rw [exAI_P_eq_rename, MvPolynomial.constantCoeff_rename, exAI_constantCoeff_edgeP]

/-- Every exponent of two variables is `v^{e 0} q^{e 1}`. -/
theorem exAI_fin2_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i
  fin_cases i <;> simp

/-- `[v^m q^k] log P_L` is the sum of the connected coefficients of `x^μ q^k` over the edge
multiplicities `μ` of total degree `m` on the torus `T_L`: a coefficient of thermal degree `m`
uses at most `m` distinct edges. -/
theorem exAI_coeff_logP_eq_sum (L : ℕ) [NeZero L] (m k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
      ∑ μ ∈ (infraEdges L).finsuppAntidiag m, exAI_edgeLam μ k := by
  rw [exAI_logP, exAI_P_eq_rename]
  exact exAI_coeff_log_spec (infraEdges L) m k

/-! ### Lifting to the infinite lattice -/

/-- The class sum `∑_{[ρ]} exAI_edgeLam ρ k` over the translation classes of the edge
multiplicities `ρ` of total degree `m` of the cubic lattice `𝕃_3`, taken over the normal
representatives (`cubAB_normReps`) of all directional degrees `α` with `|α| = m`; only
connected supports contribute. It is the stable value of `L^{-3} [v^m q^k] log P_L`
(`exAI_coeff_logP_eq_phiCoeff`), hence `[v^m q^k] Φ` (`exAI_coeff_Phi`). -/
def exAI_phiCoeff (m k : ℕ) : ℚ :=
  ∑ α ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag m,
    ∑ ρ ∈ cubAB_normReps 3 α, exAI_edgeLam (cubAB_toEdge ρ) k

/-- The edges of the lattice `𝕃_d` are not loops. -/
theorem exAI_latEdge_not_isDiag {d : ℕ} (b : cubAB_Bond d) : ¬ (cubAB_edge b).IsDiag := by
  rw [cubAB_edge, Sym2.mk_isDiag_iff]
  intro h
  have h1 := congrFun h b.2
  simp only [Pi.add_apply, cubAB_unit_apply, ↓reduceIte] at h1
  omega

/-- A lattice multiplicity with nonzero connected coefficient is nonzero and connected. -/
theorem exAI_conn_of_edgeLam_ne_zero {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {k : ℕ}
    (h : exAI_edgeLam (cubAB_toEdge ν) k ≠ 0) : ν ≠ 0 ∧ cubAB_IsConn ν := by
  refine ⟨fun h0 ↦ h ?_, exAI_isConn_of_edgeLam_ne_zero (fun e he ↦ ?_) h⟩
  · rw [h0, cubAB_toEdge, Finsupp.mapDomain_zero, exAI_edgeLam_zero]
  · rw [cubAB_support_toEdge] at he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
    exact exAI_latEdge_not_isDiag b

/-- **Lifting** (tex l.4000: "rooted connected supports lift uniquely to the infinite cubic
lattice"): for `L ≥ 3` and `m < L`, `[v^m q^k] log P_L = L³ · exAI_phiCoeff m k`. -/
theorem exAI_coeff_logP_eq_phiCoeff {L : ℕ} [NeZero L] (hL : 3 ≤ L) {m : ℕ} (hm : m < L)
    (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
      (L : ℚ) ^ 3 * exAI_phiCoeff m k := by
  rw [exAI_coeff_logP_eq_sum, exAI_phiCoeff]
  exact exAI_pl_sum_infraEdges hL m hm (fun μ ↦ exAI_edgeLam μ k) (fun μ ↦ exAI_edgeLam μ k)
    (fun f hf μ ↦ exAI_edgeLam_mapDomain f hf μ k)
    (fun w μ ↦ exAI_edgeLam_mapDomain (· + w) (add_left_injective w) μ k)
    (fun _ h ↦ exAI_conn_of_edgeLam_ne_zero h)

/-! ### `Φ` -/

/-- The sequence defining `[v^m q^k] Φ` is constant from `L = m` on, with value
`exAI_phiCoeff m k`. -/
theorem exAI_tendsto_Phi (m k : ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
      (exAI_logP (L + 3)) / ((L + 3 : ℕ) : ℚ) ^ 3) atTop (𝓝 (exAI_phiCoeff m k)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := m) fun L hL ↦ ?_
  have h0 : (((L + 3 : ℕ) : ℚ)) ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  rw [exAI_coeff_logP_eq_phiCoeff (L := L + 3) (by omega) (by omega) k,
    mul_div_cancel_left₀ _ h0]

/-- `[v^m q^k] Φ` is the class sum `exAI_phiCoeff m k` over the infinite lattice. -/
theorem exAI_coeff_Phi (m k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi =
      exAI_phiCoeff m k :=
  (exAI_tendsto_Phi m k).limUnder_eq

/-- **Exact stabilisation, sharp form**: for `L ≥ 3` and `m < L`,
`[v^m q^k] log P_L = L³ [v^m q^k] Φ`. -/
theorem exAI_coeff_logP_stable {L : ℕ} [NeZero L] (hL : 3 ≤ L) {m : ℕ} (hm : m < L) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
      (L : ℚ) ^ 3 * MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi := by
  rw [exAI_coeff_Phi, exAI_coeff_logP_eq_phiCoeff hL hm]

/-- Exact stabilisation, normalised: for `L ≥ 3` and `m < L`,
`L^{-3} [v^m q^k] log P_L = [v^m q^k] Φ`. -/
theorem exAI_coeff_logP_div {L : ℕ} [NeZero L] (hL : 3 ≤ L) {m : ℕ} (hm : m < L) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) / (L : ℚ) ^ 3 =
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi := by
  have h0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show L ≠ 0 by omega))
  rw [exAI_coeff_logP_stable hL hm, mul_div_cancel_left₀ _ h0]

/-! ### The degree in `q` -/

/-- The odd boundary of an edge set `A` has at most `2 |A|` vertices. -/
theorem exAI_card_bdry_le {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) :
    (cubAA_bdry A).card ≤ 2 * A.card := by
  refine (Finset.card_le_card (cubAA_bdry_subset_verts A)).trans ?_
  rw [cubAA_verts]
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e.IsDiag
  · rw [Sym2.card_toFinset_of_isDiag e he]
    omega
  · rw [Sym2.card_toFinset_of_not_isDiag e he]

/-- Every monomial `v^a q^b` of `P_L` has `b ≤ a`: `|∂A|/2 ≤ |A|`. -/
theorem exAI_P_support_qdeg (L : ℕ) [NeZero L] : ∀ e ∈ (exAI_P L).support, e 1 ≤ e 0 := by
  intro e he
  rw [MvPolynomial.mem_support_iff, exAI_P, MvPolynomial.coeff_sum] at he
  obtain ⟨A, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hmono : (MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((exAI_odd L A).card / 2) :
      MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial
        (Finsupp.single 0 A.card + Finsupp.single 1 ((exAI_odd L A).card / 2)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmono, MvPolynomial.coeff_monomial] at hA
  split_ifs at hA with h
  · have hb := exAI_card_bdry_le A
    rw [← exAI_odd_eq_bdry] at hb
    rw [← h]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, one_ne_zero, add_zero, zero_add]
    omega
  · exact absurd rfl hA

/-- The coefficients of `log P_L` have degree at most `m` in `q` at thermal degree `m`:
`[v^m q^k] log P_L = 0` for `k > m`. -/
theorem exAI_coeff_logP_qdeg (L : ℕ) [NeZero L] {m k : ℕ} (h : m < k) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) = 0 := by
  refine exAI_fm_coeff_log_qdeg (exAI_P L) (exAI_constantCoeff_P L) (exAI_P_support_qdeg L) _ ?_
  simpa using h

/-- `[v^m q^k] Φ = 0` for `k > m`: the coefficient of `v^m` in `Φ` is a polynomial of degree at
most `m` in `q`. -/
theorem exAI_coeff_Phi_qdeg {m k : ℕ} (h : m < k) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi = 0 := by
  have h1 := exAI_coeff_logP_div (L := m + 3) (by omega) (m := m) (by omega) k
  rw [← h1, exAI_coeff_logP_qdeg (m + 3) h, zero_div]

/-! ### Zero field and zero activity -/

/-- At `q = 0` the logarithm of `P_L` is the logarithm of the even-subgraph series of the
torus: `[v^m q^0] log P_L = [z^m] log D_L(z)`. -/
theorem exAI_coeff_logP_q0 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m) (exAI_logP L) =
      PowerSeries.coeff m (torusHtGraphLog (infraEdges L)) := by
  rw [exAI_logP, exAI_fm_coeff_log_q0 (exAI_P L) (exAI_constantCoeff_P L) m, exAI_nm_q0 hL,
    torusHt_map_poly, torusHtGraphLog]

/-- **`Φ(v, 0) = F₃(v)`** (tex l.777): `[v^m q^0] Φ = [z^m] F₃`. -/
theorem exAI_coeff_Phi_q0 (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m) exAI_Phi = PowerSeries.coeff m cubAB_F3 := by
  have h1 := exAI_coeff_logP_div (L := m + 3) (by omega) (m := m) (by omega) 0
  rw [Finsupp.single_zero, add_zero] at h1
  have h0 : (((m + 3 : ℕ) : ℚ)) ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  rw [← h1, exAI_coeff_logP_q0 (by omega), torusHt_coeff_graphLog_eq (by omega) m (by omega),
    ← cubAB_F3_eq, map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ h0]

/-- **`Φ(0, q) = 0`** (tex l.777): `[v^0 q^k] Φ = 0`. -/
theorem exAI_coeff_Phi_v0 (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 1 k) exAI_Phi = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := exAI_coeff_logP_div (L := 3) le_rfl (m := 0) (by omega) 0
    simp only [Finsupp.single_zero, add_zero] at h1 ⊢
    rw [← h1, exAI_logP, exAI_fm_coeff_log_zero (exAI_P 3) (exAI_constantCoeff_P 3), zero_div]
  · have h := exAI_coeff_Phi_qdeg (m := 0) (k := k) hk
    rwa [Finsupp.single_zero, zero_add] at h

end

end Ising3D
