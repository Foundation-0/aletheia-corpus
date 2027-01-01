import Ising.PaperII.Arithmetic.Kernels.Dict
import Ising.PaperII.Arithmetic.Kernels.Series
import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Pressure.Truncation.Link
import Ising.PaperII.Supplements.Sections.ClausesB
import Ising.PaperII.Supplements.Sections.ClausesE
import Ising.PaperII.Supplements.Sections.ClausesF
import Ising.PaperII.Supplements.Connections.Glue

set_option autoImplicit false

/-!
# Paper II: clauses of sections 1-7 found by the second reading

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Filter Topology Polynomial MeasureTheory Metric
open scoped TensorProduct PowerSeries

namespace Ising3D

/-- `ξ(h) = (1-y)/(4 cosh² h)` tends to `0` through nonzero values as `h → +∞`. -/
theorem p2Y_aux_xi_tendsto {y : ℝ} (hy1 : y < 1) :
    Tendsto (fun h : ℝ ↦ (((1 - y) / (4 * Real.cosh h ^ 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun h ↦ ?_⟩
  · have h1 := (p2Y_w_monotone.2.2.2).const_mul ((1 - y) / 4)
    rw [mul_zero] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    refine h2.congr fun h ↦ ?_
    simp only [Function.comp]
    congr 1
    have := (Real.cosh_pos h).ne'
    field_simp
  · have h1 : 0 < (1 - y) / (4 * Real.cosh h ^ 2) :=
      div_pos (by linarith) (by have := Real.cosh_pos h; positivity)
    exact Complex.ofReal_ne_zero.2 h1.ne'

/-- The sum `𝓕(ξ, y)` of the formal series at `ξ = (1-y)/(4 cosh² h)` is
`log(2 cosh h) + 3K - ψ(y, h)`. -/
theorem p2Y_aux_calF_field {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (h : ℝ) :
    p2R_sum (p2Q_calF ℂ (y : ℂ)) (((1 - y) / (4 * Real.cosh h ^ 2) : ℝ) : ℂ) =
      ((Real.log (2 * Real.cosh h) + 3 * p2D_K y - p2D_psi y h : ℝ) : ℂ) := by
  rw [p2W_dict_calF.1, ← p2W_dict_calF.2.1, (p2W_dict_pressure.1 y h).1,
    (p2W_dict_field y h hy0 hy1.le).2, p2D_K]
  congr 1
  ring

/-- (Section 1, l.53-58, no clause id) "At fixed 0<y<1, expand log(2cosh h)+3K-ψ_3D(y,h) in ξ near
infinite positive field. The coefficient of ξ^n must be B_n(y)/n, whatever the original form of
the solution" (for a function of ξ analytic at 0, and for an arbitrary convergent expansion). -/
theorem p2Y_expansion_forced {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 →
      (∃ᶠ h : ℝ in atTop, G (((1 - y) / (4 * Real.cosh h ^ 2) : ℝ) : ℂ) =
        ((Real.log (2 * Real.cosh h) + 3 * p2D_K y - p2D_psi y h : ℝ) : ℂ)) →
      G 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
        iteratedDeriv n G 0 / (n.factorial : ℂ) = ((aeval y (exAE_B n) / n : ℝ) : ℂ)) ∧
    ∀ b : ℕ → ℝ,
      (∃ᶠ h : ℝ in atTop, HasSum (fun n : ℕ ↦ b n * ((1 - y) / (4 * Real.cosh h ^ 2)) ^ n)
        (Real.log (2 * Real.cosh h) + 3 * p2D_K y - p2D_psi y h)) →
      b 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → b n = aeval y (exAE_B n) / n := by
  have hco : ∀ n : ℕ, PowerSeries.coeff n (p2Q_calF ℂ (y : ℂ)) =
      ((aeval y (exAE_B n) / n : ℝ) : ℂ) := fun n ↦ by
    rw [p2Q_calF, PowerSeries.coeff_mk, p2W_B_ofReal, map_inv₀, map_natCast]
    push_cast
    ring
  obtain ⟨hS, hT, -⟩ := p2R_physical_holomorphic hy0 hy1 (p2Q_calF ℂ (y : ℂ)) (by simp)
  have hS0 : AnalyticAt ℂ (p2R_sum (p2Q_calF ℂ (y : ℂ))) 0 :=
    hS 0 (mem_ball_self (by linarith))
  have main : ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 →
      (∃ᶠ h : ℝ in atTop, G (((1 - y) / (4 * Real.cosh h ^ 2) : ℝ) : ℂ) =
        ((Real.log (2 * Real.cosh h) + 3 * p2D_K y - p2D_psi y h : ℝ) : ℂ)) →
      ∀ n : ℕ, iteratedDeriv n G 0 / (n.factorial : ℂ) =
        ((aeval y (exAE_B n) / n : ℝ) : ℂ) := by
    intro G hG hfr n
    have h1 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = p2R_sum (p2Q_calF ℂ (y : ℂ)) z :=
      (p2Y_aux_xi_tendsto hy1).frequently
        (hfr.mono fun h hh ↦ hh.trans (p2Y_aux_calF_field hy0 hy1 h).symm)
    have h2 := (hG.frequently_eq_iff_eventually_eq hS0).1 h1
    rw [Filter.EventuallyEq.iteratedDeriv_eq n h2, ← hco, ← congrArg (PowerSeries.coeff n) hT,
      p2R_taylor, PowerSeries.coeff_mk, div_eq_inv_mul]
  refine ⟨fun G hG hfr ↦ ⟨?_, fun n _ ↦ main G hG hfr n⟩, fun b hb ↦ ?_⟩
  · simpa using main G hG hfr 0
  · obtain ⟨h₁, hh₁⟩ := hb.exists
    have hx : 0 < (1 - y) / (4 * Real.cosh h₁ ^ 2) :=
      div_pos (by linarith) (by have := Real.cosh_pos h₁; positivity)
    set x := (1 - y) / (4 * Real.cosh h₁ ^ 2)
    have hsum : Summable fun n : ℕ ↦ ‖b n * x ^ n‖ := hh₁.summable.norm
    have hc : ∀ z : ℂ, ‖z‖ < x → Summable fun n : ℕ ↦ (b n : ℂ) * z ^ n := fun z hz ↦ by
      refine Summable.of_norm_bounded hsum fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)
    set G : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (b n : ℂ) * z ^ n
    have hG : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        PowerSeries.coeff n (PowerSeries.mk fun n ↦ (b n : ℂ))) 0 := by
      rw [p2W_fps_iff]
      filter_upwards [ball_mem_nhds (0 : ℂ) hx] with z hz
      rw [zero_add]
      simp only [PowerSeries.coeff_mk]
      exact (hc z (mem_ball_zero_iff.1 hz)).hasSum
    have h2 := main G hG.analyticAt (hb.mono fun h hh ↦ by
      have h3 := (Complex.hasSum_ofReal.2 hh).tsum_eq
      rw [← h3]
      exact tsum_congr fun n ↦ by push_cast; ring)
    have h4 : ∀ n, b n = aeval y (exAE_B n) / n := fun n ↦ by
      have h5 := h2 n
      rw [p2W_fps_coeff hG, PowerSeries.coeff_mk] at h5
      exact Complex.ofReal_injective h5
    exact ⟨by simpa using h4 0, fun n _ ↦ h4 n⟩

/-- For `L ≥ 3` the bonds `{x, x + e_i}` of the torus are the edges of the nearest-neighbour
graph. -/
theorem p2Y_aux_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    infraEdges L = (p2G_torusGraph L).edgeFinset := by
  have hne : ∀ (x : InfraSite L) (i : Fin 3), x ≠ x + infraUnit L i := by
    intro x i h
    have h1 := congrFun (left_eq_add.1 h) i
    have : Fact (1 < L) := ⟨by omega⟩
    simp [infraUnit] at h1
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, infraEdges, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, i⟩, -, h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne z i, i, Or.inl rfl⟩
      · exact ⟨(hne z i).symm, i, Or.inr rfl⟩
    · rintro ⟨-, i, h | h⟩
      · exact ⟨(x, i), Finset.mem_univ _, by rw [h]⟩
      · exact ⟨(y, i), Finset.mem_univ _, by rw [h, Sym2.eq_swap]⟩

/-- (Section 2, l.32-63, S2.03, S2.04, S2.06) "𝓗(σ) = -J Σ_{{i,j}∈E_G} σ_iσ_j - H Σ_i σ_i" and the
partition function as sums over the edge set E_G of the nearest-neighbour graph G. -/
theorem p2Y_edge_set_hamiltonian (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ σ : InfraSite L → ℤˣ,
      ∑ e ∈ (p2G_torusGraph L).edgeFinset, Sym2.lift ⟨fun i j : InfraSite L ↦
          ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e =
        ∑ b : InfraSite L × Fin 3,
          ((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + infraUnit L b.2) : ℤ) : ℝ)) ∧
    (∀ J H kB T : ℝ, 0 < kB → 0 < T →
      exAH_Z L (J / (kB * T)) (H / (kB * T)) = ∑ σ : InfraSite L → ℤˣ,
        Real.exp (-(-J * ∑ e ∈ (p2G_torusGraph L).edgeFinset, Sym2.lift
            ⟨fun i j : InfraSite L ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e -
          H * ∑ x : InfraSite L, ((σ x : ℤ) : ℝ)) / (kB * T))) := by
  have h : ∀ σ : InfraSite L → ℤˣ,
      ∑ e ∈ (p2G_torusGraph L).edgeFinset, Sym2.lift ⟨fun i j : InfraSite L ↦
          ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e =
        ∑ b : InfraSite L × Fin 3,
          ((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + infraUnit L b.2) : ℤ) : ℝ) := fun σ ↦ by
    rw [← p2Y_aux_edges L hL, infraEdges_sum L hL, ← Finset.univ_product_univ, Finset.sum_product]
    rfl
  refine ⟨h, fun J H kB T hk hT ↦ ?_⟩
  rw [p2Y_boltzmann_hamiltonian L J H kB T hk hT]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [h σ]

/-- (Section 2, l.198-199, S2.23) "Reversing all the spins amounts to replacing S by its complement"
-/
theorem p2Y_reversal_complement (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    (∀ x : InfraSite L, spin (Finset.univ \ S) x = -spin S x) ∧
      ∀ K h : ℝ, p2E_weight L K h (Finset.univ \ S) = p2E_weight L K (-h) S := by
  have h1 : ∀ x : InfraSite L, spin (Finset.univ \ S) x = -spin S x := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [spin, hx]
  refine ⟨h1, fun K h ↦ ?_⟩
  simp only [p2E_weight, h1, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- (Section 3, l.475-481 and 434-439, 27, S3.45) the polynomial "Q_G(𝐭,y) = Σ_S y^{3|S|-e_G(S)}
Π_{i∈S} t_i" of section 3.3 for the torus graph is the polynomial Q_V(𝐭,y) to which the
operators of sections 4.4 and 5.1 are applied. -/
theorem p2Y_multifugacity_same (L : ℕ) [NeZero L] (hL : 3 ≤ L) {R : Type*} [CommRing R] (y : R) :
    MvPolynomial.map (eval₂RingHom (Int.castRingHom R) y)
        (p2B_QD (p2G_torusGraph L) Finset.univ) = p2H_Qy L y := by
  rw [p2H_Qy_eq, p2B_QD, Finset.powerset_univ, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod, MvPolynomial.map_C, p2G_torus_edgesIn L hL]
  simp only [MvPolynomial.map_X]
  congr 2
  simp

/-- The value at `t` of one factor of `R_V`, in the coordinate `ξ = c t/(1+t)²`. -/
theorem p2Y_aux_factor {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (r : K) (hr : r ≠ 0) :
    (1 - RatFunc.C r⁻¹ * RatFunc.X) / (1 + RatFunc.X) *
        p2B_sigma K ((1 - RatFunc.C r⁻¹ * RatFunc.X) / (1 + RatFunc.X)) =
      -RatFunc.C r⁻¹ * (1 - p2B_xi c * RatFunc.C ((2 + r + r⁻¹) / c)) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have hC : ∀ a : K, a ≠ 0 → (RatFunc.C a : RatFunc K) ≠ 0 := fun a ha ↦ by simpa using ha
  have hc' := hC c hc
  have hr' := hC r hr
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  rw [map_div₀, map_sub, map_add, map_mul, map_one, p2B_sigma_X, p2B_sigma_C, h3, p2B_xi, p2B_s,
    map_div₀, map_add, map_add, map_inv₀,
    show (RatFunc.C (2 : K) : RatFunc K) = 2 from map_ofNat _ 2]
  field_simp
  ring

/-- (Section 4, l.241-259, S4.26) "The extension F(t)/F(ξ) still has degree two ... Applied to a
single factor of R_V, it gives Nm_{F(t)/F(ξ)}((1-t/r_j)/(1+t)) = -r_j^{-1}(1-ξα_j) ... R_V² =
Nm_{F(t)/F(ξ)}(R_V) = Π_j(1-ξα_j)", as norms of field extensions, F a splitting field of Q_V. -/
theorem p2Y_splitting_field_norms (L : ℕ) [NeZero L] {F : Type*} [Field F] [Algebra (RatFunc ℚ) F]
    (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) :
    let c : F := algebraMap (RatFunc ℚ) F (1 - RatFunc.X)
    let R : RatFunc F := algebraMap F[X] (RatFunc F) ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)) /
      (1 + RatFunc.X) ^ (L ^ 3)
    Module.finrank (p2B_xiField c) (RatFunc F) = 2 ∧
    (∀ r : F, r ≠ 0 → ((Algebra.norm (p2B_xiField c)
        ((1 - RatFunc.C r⁻¹ * RatFunc.X) / (1 + RatFunc.X) : RatFunc F) : p2B_xiField c) :
          RatFunc F) = -RatFunc.C r⁻¹ * (1 - p2B_xi c * RatFunc.C (p2C_alphaRoot F r))) ∧
    ((Algebra.norm (p2B_xiField c) R : p2B_xiField c) : RatFunc F) = R ^ 2 ∧
    ((Algebra.norm (p2B_xiField c) R : p2B_xiField c) : RatFunc F) =
      ((p2C_roots L F).map fun r ↦ 1 - p2B_xi c * RatFunc.C (p2C_alphaRoot F r)).prod := by
  intro c R
  have hc : c ≠ 0 := (_root_.map_ne_zero _).2 p2C_one_sub_y_ne_zero
  have hα : ∀ r : F, p2C_alphaRoot F r = (2 + r + r⁻¹) / c := fun r ↦ by
    rw [p2C_alphaRoot, div_eq_inv_mul]
  have hf : ∀ r : F, r ≠ 0 → ((Algebra.norm (p2B_xiField c)
        ((1 - RatFunc.C r⁻¹ * RatFunc.X) / (1 + RatFunc.X) : RatFunc F) : p2B_xiField c) :
          RatFunc F) = -RatFunc.C r⁻¹ * (1 - p2B_xi c * RatFunc.C (p2C_alphaRoot F r)) :=
    fun r hr ↦ by rw [p2Z_quadratic_field_norm c hc, p2Y_aux_factor c hc r hr, hα]
  obtain ⟨hcard, hne, hprod, -, hone⟩ := p2C_roots_product L F hF
  refine ⟨p2B_fixed_finrank c hc, hf, ?_, ?_⟩
  · have hm := p2C_QF_monic L F
    have hd : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).natDegree = L ^ 3 := by
      rw [(p2C_QE_monic L).natDegree_map, p2C_QE_natDegree]
    have hr : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).reflect (L ^ 3) =
        (p2C_QE L).map (algebraMap (RatFunc ℚ) F) := by
      have h := p2C_QF_reverse L F
      rwa [Polynomial.reverse, hd] at h
    rw [p2Z_quadratic_field_norm c hc, p2B_ratio_sigma _ _ hd.le hr, sq]
  · have hR : R = ((p2C_roots L F).map fun r ↦
        ((1 - RatFunc.C r⁻¹ * RatFunc.X) / (1 + RatFunc.X) : RatFunc F)).prod := by
      change algebraMap F[X] (RatFunc F) _ / _ = _
      rw [Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, hcard]
      congr 1
      rw [hprod, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hN : ((Algebra.norm (p2B_xiField c) R : p2B_xiField c) : RatFunc F) =
        ((p2C_roots L F).map fun r ↦ -RatFunc.C r⁻¹ *
          (1 - p2B_xi c * RatFunc.C (p2C_alphaRoot F r))).prod := by
      rw [hR, map_multiset_prod, ← IntermediateField.algebraMap_apply, map_multiset_prod,
        Multiset.map_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r hr ↦ hf r (hne r hr)
    have h1 : ((p2C_roots L F).map fun r ↦ -(RatFunc.C r⁻¹ : RatFunc F)).prod = 1 := by
      have h2 := congrArg (RatFunc.C : F →+* RatFunc F) hone
      rw [map_one, map_multiset_prod, Multiset.map_map] at h2
      rw [← h2]
      congr 1
      exact Multiset.map_congr rfl fun r _ ↦ by simp
    rw [hN, Multiset.prod_map_mul, h1, one_mul]

/-- The evolution operator multiplies the coefficient of `t^m` by `Π_e v^{(m_i - m_j)²}`. -/
theorem p2Y_aux_evol_coeff {σ R ι : Type*} [CommRing R] (E : Finset ι) (s t : ι → σ) (v : ι → R)
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p2H_evol E s t v P).coeff m =
      (∏ e ∈ E, v e ^ ((m (s e) : ℤ) - m (t e)).natAbs ^ 2) * P.coeff m := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  simp only [p2H_evol_monomial, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul]
  rw [Finset.sum_ite_eq' P.support m]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]

/-- A solution on `(0, ∞)` of `y c'(y) = (N/2) c(y)` is `c(1) v^N`, `v = √y`. -/
theorem p2Y_aux_euler_ode (c : ℝ → ℝ) (N : ℕ)
    (hc : ∀ y : ℝ, 0 < y → HasDerivAt c (y⁻¹ * (1 / 2 * (N * c y))) y) (y : ℝ) (hy : 0 < y) :
    c y = Real.sqrt y ^ N * c 1 := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x ↦ c x * (Real.sqrt x ^ N)⁻¹) 0 x := fun x hx ↦ by
    have hs := Real.sqrt_pos.2 hx
    have h1 := ((Real.hasDerivAt_sqrt hx.ne').pow N).inv (pow_pos hs N).ne'
    refine ((hc x hx).mul h1).congr_deriv ?_
    have hx2 : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
    simp only [Pi.pow_apply, Pi.inv_apply]
    rcases N with _ | N
    · simp
    · rw [Nat.add_sub_cancel]
      generalize Real.sqrt x = r at *
      subst hx2
      field_simp
      ring
  have h2 : c y * (Real.sqrt y ^ N)⁻¹ = c 1 * (Real.sqrt 1 ^ N)⁻¹ :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
        (hd x (Set.mem_Ioi.1 hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x (Set.mem_Ioi.1 hx)).deriv) (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 one_pos)
  rw [Real.sqrt_one, one_pow, inv_one, mul_one] at h2
  rw [← h2]
  have := (pow_pos (Real.sqrt_pos.2 hy) N).ne'
  field_simp

/-- `c v^N`, `v = √y`, solves `y c'(y) = (N/2) c(y)` on `(0, ∞)`. -/
theorem p2Y_aux_euler_ode_sol (a : ℝ) (N : ℕ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y ↦ Real.sqrt y ^ N * a) (y⁻¹ * (1 / 2 * (N * (Real.sqrt y ^ N * a)))) y := by
  have hs := Real.sqrt_pos.2 hy
  refine (((Real.hasDerivAt_sqrt hy.ne').pow N).mul_const a).congr_deriv ?_
  have hy2 : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy.le).symm
  rcases N with _ | N
  · simp
  · rw [Nat.add_sub_cancel]
    generalize Real.sqrt y = r at *
    subst hy2
    field_simp
    ring

/-- The coefficient of `t^m` of `½ Σ_{{i,j}} (θ_i - θ_j)² P`. -/
theorem p2Y_aux_edges_coeff (L : ℕ) [NeZero L] (P : MvPolynomial (InfraSite L) ℝ)
    (m : InfraSite L →₀ ℕ) :
    ((∑ b : InfraSite L × Fin 3, (p2H_theta ℝ b.1 - p2H_theta ℝ (b.1 + infraUnit L b.2)) ^ 2)
      P).coeff m =
      ((∑ b : InfraSite L × Fin 3, ((m b.1 : ℤ) - m (b.1 + infraUnit L b.2)).natAbs ^ 2 : ℕ) : ℝ) *
        P.coeff m := by
  rw [LinearMap.sum_apply, MvPolynomial.coeff_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [p2H_cut_eq_diag, p2H_coeff_diag, p2H_natAbs_sq]

/-- (Section 5, l.34-41, S5.03) "Integrating that equation with respect to log y from the
independent-spin point gives (thermal-evolution)": on y > 0 the function Q_V(𝐭,y) solves
(euler-edges), and every solution with the value Π_i(1+t_i) at y = 1 is the product of the edge
factors applied to Π_i(1+t_i), that is Q_V(𝐭,y). -/
theorem p2Y_euler_solution_unique (L : ℕ) [NeZero L] :
    let A : Module.End ℝ (MvPolynomial (InfraSite L) ℝ) :=
      ∑ b : InfraSite L × Fin 3, (p2H_theta ℝ b.1 - p2H_theta ℝ (b.1 + infraUnit L b.2)) ^ 2
    (∀ (m : InfraSite L →₀ ℕ) (y : ℝ), 0 < y → HasDerivAt (fun y ↦ (p2H_Qy L y).coeff m)
      (y⁻¹ * (1 / 2 * (A (p2H_Qy L y)).coeff m)) y) ∧
    ∀ q : ℝ → MvPolynomial (InfraSite L) ℝ, q 1 = ∏ i : InfraSite L, (1 + MvPolynomial.X i) →
      (∀ (m : InfraSite L →₀ ℕ) (y : ℝ), 0 < y →
        HasDerivAt (fun y ↦ (q y).coeff m) (y⁻¹ * (1 / 2 * (A (q y)).coeff m)) y) →
      ∀ y : ℝ, 0 < y → q y = p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1)
          (fun b ↦ b.1 + infraUnit L b.2) (fun _ ↦ Real.sqrt y)
          (∏ i : InfraSite L, (1 + MvPolynomial.X i)) ∧ q y = p2H_Qy L y := by
  intro A
  have hQ : ∀ y : ℝ, 0 < y → p2H_Qy L y =
      p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1)
        (fun b ↦ b.1 + infraUnit L b.2) (fun _ ↦ Real.sqrt y)
        (∏ i : InfraSite L, (1 + MvPolynomial.X i)) := fun y hy ↦ by
    rw [← p2H_thermal_evolution, Real.sq_sqrt hy.le]
  refine ⟨fun m y hy ↦ ?_, fun q h1 hq y hy ↦ ?_⟩
  · have hc : ∀ y : ℝ, 0 < y → (p2H_Qy L y).coeff m = Real.sqrt y ^ (∑ b : InfraSite L × Fin 3,
        ((m b.1 : ℤ) - m (b.1 + infraUnit L b.2)).natAbs ^ 2) *
          (∏ i : InfraSite L, (1 + MvPolynomial.X i) : MvPolynomial (InfraSite L) ℝ).coeff m :=
      fun y hy ↦ by rw [hQ y hy, p2Y_aux_evol_coeff, Finset.prod_pow_eq_pow_sum]
    rw [p2Y_aux_edges_coeff, hc y hy]
    exact (p2Y_aux_euler_ode_sol _ _ y hy).congr_of_eventuallyEq
      ((eventually_gt_nhds hy).mono hc)
  · have h : q y = p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1)
        (fun b ↦ b.1 + infraUnit L b.2) (fun _ ↦ Real.sqrt y)
        (∏ i : InfraSite L, (1 + MvPolynomial.X i)) := by
      ext m
      rw [p2Y_aux_evol_coeff, Finset.prod_pow_eq_pow_sum, ← h1]
      exact p2Y_aux_euler_ode (fun y ↦ (q y).coeff m) _ (fun x hx ↦ (hq m x hx).congr_deriv
        (by rw [p2Y_aux_edges_coeff])) y hy
    exact ⟨h, by rw [h, hQ y hy]⟩

/-- (Section 5, l.256-263 and 44-50, 65, S5.24, S6.04, S6.06) "= 1 + 2𝓑_V(ξ,y) =
V^{-1}Tr((1-ξα)^{-1})" and "The trace is taken on the algebra A_V after extension of scalars to
E(ξ)": the element 𝒯_V of E(ξ) with ∂_hψ_V = u 𝒯_V is this trace. -/
theorem p2Y_trace_extension (L : ℕ) [NeZero L] :
    let k := p2B_xiField p2B_yc
    let ξ : k := IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc)
    let T : k := ((L : k) ^ 3)⁻¹ * Algebra.trace k (k ⊗[RatFunc ℚ] p2C_A L)
      (Ring.inverse (p2C_foldElt L k ξ))
    let B : k := (2 * (L : k) ^ 3)⁻¹ * Algebra.trace k (k ⊗[RatFunc ℚ] p2C_A L)
      ((ξ ⊗ₜ[RatFunc ℚ] p2C_alpha L) * Ring.inverse (p2C_foldElt L k ξ))
    IsUnit (p2C_foldElt L k ξ) ∧ T = 1 + 2 * B ∧ p2E_TE L = (T : RatFunc (RatFunc ℚ)) ∧
      p2E_magE L = p2B_u (RatFunc ℚ) * (T : RatFunc (RatFunc ℚ)) := by
  intro k ξ T B
  obtain ⟨-, h1, h2, -⟩ := p2F_TE_eq L
  have hcoe : ∀ p : (RatFunc ℚ)[X], ((aeval ξ p : k) : RatFunc (RatFunc ℚ)) =
      aeval (p2B_xi p2B_yc) p := fun p ↦ by
    have h := aeval_algebraMap_apply (RatFunc (RatFunc ℚ)) ξ p
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at h
    exact h.symm
  have h3 : aeval ξ (p2C_normPoly L) ≠ 0 := fun h ↦ h1 (by rw [← hcoe, h]; rfl)
  have hu := p2C_foldElt_isUnit L k ξ h3
  obtain ⟨h4, h5⟩ := p2C_resolvent_trace L k ξ _ (Ring.mul_inverse_cancel _ hu)
  have hL : (L : k) ≠ 0 := by
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) k).injective
    exact Nat.cast_ne_zero.2 (NeZero.ne L)
  have hT : T = 1 + 2 * B := by
    simp only [T, B, h5]
    field_simp
  have hTE : p2E_TE L = (T : RatFunc (RatFunc ℚ)) := by
    have h6 : T = aeval ξ (p2C_normPoly L - C ((L : RatFunc ℚ) ^ 3)⁻¹ * X *
        derivative (p2C_normPoly L)) / aeval ξ (p2C_normPoly L) := by
      rw [eq_div_iff h3, hT, map_sub, map_mul, map_mul, aeval_X, aeval_C, map_inv₀, map_pow,
        map_natCast]
      simp only [B]
      field_simp
      linear_combination h4
    rw [h2, h6, IntermediateField.coe_div, hcoe, hcoe]
  exact ⟨hu, hT, hTE, by rw [p2E_magE_eq, hTE]⟩

/-- (Section 6, l.146-155, S6.16) "Choose the logarithm vanishing at t = 0 ... V^{-1} log Q_V(t,y) =
... Equation (model-pressure-Q) gives (physical-germ)": on 0 < t < 1 the function of section 6.3
on the disk is the real logarithm of section 2, V^{-1} log Q_V(e^{-2h},y) = ψ_V(y,h) - 3K - h.
-/
theorem p2Y_disk_logarithm_real (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    p2D_torusLog L K ((Real.exp (-2 * h) : ℝ) : ℂ) =
        ((Real.log ((exAH_QR L K).eval (Real.exp (-2 * h))) / (L : ℝ) ^ 3 : ℝ) : ℂ) ∧
      p2D_torusLog L K ((Real.exp (-2 * h) : ℝ) : ℂ) =
        ((p2E_psi L K h - 3 * K - h : ℝ) : ℂ) := by
  have ht : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have h1 := (p2D_torusLog_spec L hK).2.2.2 _ ht
  have h2 := Complex.hasSum_ofReal.2 (p2Y_high_field_hasSum L K hK h hh)
  have h3 : p2D_torusLog L K ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((p2E_psi L K h - 3 * K - h : ℝ) : ℂ) := by
    refine h1.unique (h2.congr_fun fun m ↦ ?_)
    rw [p2D_powerSum, p2H_inv_power_sum L K hK (m + 1) (Nat.succ_pos m), (p2H_HR_eq L K _).1]
    push_cast
    ring
  refine ⟨?_, h3⟩
  rw [h3, p2E_psi_eq_log_Q]
  congr 1
  ring

/-- (Section 6, l.242-243, S6.31) "Contraction alone would identify only the fixed point of the
chosen map": data with all the properties (boundary-contraction), a fixed point for every |t| ≤
1/32 and an F holomorphic on the disk with F(0) = 0 and F(t) = c_t(U_*(t)), but F ≠ f_y. -/
theorem p2Y_contraction_alone {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ (R : ℂ → ℂ → ℂ) (c : ℂ → ℂ → ℂ) (F : ℂ → ℂ),
      (∀ t : ℂ, ‖t‖ ≤ 1 / 32 → (∀ U : ℂ, ‖U‖ ≤ 1 / 4 → ‖R t U‖ ≤ 1 / 4) ∧
        (∀ U W : ℂ, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 → ‖R t U - R t W‖ ≤ 1 / 2 * ‖U - W‖ ∧
          ‖c t U - c t W‖ ≤ ‖U - W‖) ∧
        (∃! U : ℂ, ‖U‖ ≤ 1 / 4 ∧ U = R t U) ∧
        ∀ U : ℂ, ‖U‖ ≤ 1 / 4 → U = R t U → F t = c t U) ∧
      DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      ¬ (∀ t : ℂ, ‖t‖ < 1 / 32 → F t = p2D_f y t) ∧ ¬ Set.EqOn F (p2D_f y) (ball 0 1) := by
  have hK := (p2D_K_spec hy0 hy1).1
  have hlt : ‖(1 / 64 : ℂ)‖ < 1 / 32 := by norm_num
  have hne : ¬ (∀ t : ℂ, ‖t‖ < 1 / 32 → p2D_f y t + t = p2D_f y t) := fun h ↦ by
    have := h (1 / 64) hlt
    rw [add_eq_left] at this
    norm_num at this
  refine ⟨fun _ U ↦ U / 2, fun t U ↦ p2D_f y t + t + U, fun t ↦ p2D_f y t + t, fun t _ ↦
    ⟨fun U hU ↦ ?_, fun U W _ _ ↦ ⟨?_, ?_⟩, ⟨0, by simp, fun U hU ↦ ?_⟩, fun U _ hU ↦ ?_⟩,
    (hfScalar_differentiableOn hK).add differentiableOn_id, ?_, hne, fun h ↦ hne fun t ht ↦
      h (mem_ball_zero_iff.2 (by linarith))⟩
  · rw [norm_div]
    norm_num
    linarith
  · rw [← sub_div, norm_div]
    norm_num
    linarith
  · rw [add_sub_add_left_eq_sub]
  · have := hU.2
    linear_combination 2 * this
  · have : U = 0 := by linear_combination 2 * hU
    simp only [this, add_zero]
  · change p2D_f y 0 + 0 = 0
    rw [(p2D_physical_germ hy0 hy1).2.1, add_zero]

/-- `log(2 cosh h) - ¾ log y - ψ(y, h) = -½ ∫ log(1 - λ sech² h) dν_y` for every real field,
`h = 0` included. -/
theorem p2Y_aux_log_integral (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
    1 / 2 * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) =
      pressure (fun _ ↦ K) h - Real.log (2 * Real.cosh h) + 3 / 4 * Real.log (exAE_y K) := by
  have hy : 3 / 4 * Real.log (exAE_y K) = -(3 * K) := by rw [exAE_y, Real.log_exp]; ring
  rw [hy]
  have pos : ∀ h : ℝ, 0 < h →
      Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
      1 / 2 * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) =
        pressure (fun _ ↦ K) h - Real.log (2 * Real.cosh h) + -(3 * K) := fun h hh ↦ by
    obtain ⟨h1, h2⟩ := exAG_main_J44 K hK h hh
    exact ⟨h1, by linarith⟩
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have h1 := pos (-h) (by linarith)
    rwa [Real.cosh_neg, pressure_neg_field] at h1
  · obtain ⟨-, h1, -, h2, -⟩ := exAG_main_J49 K hK
    have h3 : pressure (fun _ ↦ K) 0 = isoPressure K := rfl
    simp only [Real.cosh_zero, one_pow, div_one, mul_one]
    exact ⟨h1, by rw [h3, h2]; ring⟩
  · exact pos h hh

/-- (Section 7, l.175-184, S7.22) "The thermodynamic limit of (zero-log) thus gives the pressure,
including its zero-field value": (2V)^{-1} Σ_j log(1-wλ_j) → ½∫log(1-wλ)dν_y = ψ_3D(y,h) -
log(2cosh h) + ¾ log y for every real h, also at h = 0 (w = 1), where log(1-λ) is unbounded. -/
theorem p2Y_zero_log_limit (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log (1 - 1 / Real.cosh h ^ 2 * t)) (exAG_nu K) ∧
    Tendsto (fun L : ℕ ↦ ((exAH_zeros (L + 1) K).map fun r ↦
        Real.log (1 - 1 / Real.cosh h ^ 2 * exAH_fold r)).sum / (2 * ((L + 1 : ℕ) : ℝ) ^ 3)) atTop
      (𝓝 (1 / 2 * ∫ t, Real.log (1 - 1 / Real.cosh h ^ 2 * t) ∂(exAG_nu K))) ∧
    1 / 2 * ∫ t, Real.log (1 - 1 / Real.cosh h ^ 2 * t) ∂(exAG_nu K) =
      pressure (fun _ ↦ K) h - Real.log (2 * Real.cosh h) + 3 / 4 * Real.log (exAE_y K) := by
  have hw : ∀ t : ℝ, 1 / Real.cosh h ^ 2 * t = t / Real.cosh h ^ 2 := fun t ↦ by ring
  simp only [hw]
  obtain ⟨h1, h2⟩ := p2Y_aux_log_integral K hK h
  refine ⟨h1, ?_, h2⟩
  rw [h2]
  have h3 := (exAH_main_J45 K h).2.1
  refine ((h3.sub_const (Real.log (2 * Real.cosh h))).add_const
    (3 / 4 * Real.log (exAE_y K))).congr fun L ↦ ?_
  exact p2E_zero_log (L + 1) K hK h

/-- (Section 6, l.65-68) "The first derivative belongs to `u E(ξ)` … before specialization": the
element `p2E_magE` of `E(t)` and the physical magnetization are one fraction. There are polynomials
`N, D ∈ ℤ[y][t]` with `p2E_magE = N/D` in `E(t)`, whose value at `t = e^{-2h}`, `y = e^{-4K}` has a
positive denominator and is the magnetization per spin, for all real `K`, `h`. -/
theorem p2Y_magnetization_specialization (L : ℕ) [NeZero L] :
    ∃ N D : (ℤ[X])[X],
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (D.map p2B_iota) ≠ 0 ∧
      p2E_magE L = algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (N.map p2B_iota) /
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (D.map p2B_iota) ∧
      ∀ K h : ℝ,
        0 < (D.map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h)) ∧
        p2E_mag L K h =
          (N.map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h)) /
            (D.map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h)) := by
  have hL : 0 < (L : ℝ) ^ 3 := by have := NeZero.pos L; positivity
  have hLE : (L : RatFunc (RatFunc ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hQ0 : algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    intro h
    have := p2B_QV_coeff_zero L
    rw [h, coeff_zero] at this
    exact zero_ne_one this
  refine ⟨(L : (ℤ[X])[X]) ^ 3 * exAH_Q L - 2 * (X * derivative (exAH_Q L)),
    (L : (ℤ[X])[X]) ^ 3 * exAH_Q L, ?_, ?_, fun K h ↦ ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, map_mul, map_pow,
      map_natCast]
    exact mul_ne_zero hLE hQ0
  · rw [p2E_magE]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
      Polynomial.map_ofNat, Polynomial.map_X, ← derivative_map, map_sub, map_mul, map_pow,
      map_natCast, map_ofNat, RatFunc.algebraMap_X]
    rw [← p2B_QV, sub_div, div_self (mul_ne_zero hLE hQ0)]
    congr 1
    rw [div_mul_div_comm]
  · have hpos : 0 < (exAH_QR L K).eval (Real.exp (-2 * h)) :=
      p2E_QR_eval_pos L K _ (Real.exp_pos _)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
      Polynomial.map_ofNat, Polynomial.map_X, ← derivative_map, eval_sub, eval_mul, eval_pow,
      eval_natCast, eval_ofNat, eval_X]
    rw [← exAH_QR]
    refine ⟨mul_pos hL hpos, ?_⟩
    rw [p2E_mag_eq_logDeriv, sub_div, div_self (mul_pos hL hpos).ne', div_mul_div_comm]

end Ising3D
