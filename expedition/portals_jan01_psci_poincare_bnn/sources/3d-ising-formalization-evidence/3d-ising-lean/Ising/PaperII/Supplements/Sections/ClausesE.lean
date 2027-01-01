import Ising.PaperII.Supplements.Sections.ClausesD
import Ising.PaperII.Arithmetic.Folding.Boundary
import Ising.PaperII.MagneticField.Response.Field
import Ising.PaperII.Pressure.Truncation.Asymp
import Ising.PaperII.Supplements.Appendices.FurtherIdentities

set_option autoImplicit false

/-!
# Paper II: clauses of sections 5-7 found by reading every sentence

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Filter Topology MeasureTheory Polynomial Metric

namespace Ising3D

/-- `exAE_y` is injective: `y = e^{-4K}` determines `K`. -/
theorem p2Y_aux_y_injective : Function.Injective exAE_y := fun K K' h ↦ by
  have h1 : -4 * K = -4 * K' := Real.exp_injective h
  linarith

/-- The first Newton coefficient of the torus polynomial: `H_1[Q_V](y) = V y³` for `L ≥ 2`. -/
theorem p2Y_aux_HR_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) (K : ℝ) :
    p2H_HR L K 1 = (L : ℝ) ^ 3 * exAE_y K ^ 3 := by
  rw [(p2H_HR_eq L K 1).1, p2B_H_rec _ (exAH_Q_coeff_zero L), p2E_Q_coeff_one L hL]
  simp

/-- (Section 5, l.170-171, S5.14) "The map is independent of y, although the density p_ρ generally
depends on y": on every torus of side at least two, different temperatures give different
densities. -/
theorem p2Y_density_depends_on_y (L : ℕ) [NeZero L] (hL : 2 ≤ L) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (K K' : ℝ)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hne : K ≠ K') : p2H_prho L K ρ ≠ p2H_prho L K' ρ := by
  intro h
  have a := p2H_prho_cos L K hK ρ h0.le h1 1 le_rfl
  have b := p2H_prho_cos L K' hK' ρ h0.le h1 1 le_rfl
  rw [a.2, p2Y_aux_HR_one L hL] at a
  rw [b.2, p2Y_aux_HR_one L hL] at b
  have hLp : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h2 := a.1
  rw [h, b.1] at h2
  have h3 : exAE_y K ^ 3 = exAE_y K' ^ 3 := by
    rw [pow_one] at h2
    have h4 := mul_left_cancel₀ h0.ne' h2
    rw [neg_div, neg_div, mul_div_cancel_left₀ _ hLp, mul_div_cancel_left₀ _ hLp] at h4
    linarith
  have h5 : exAE_y K = exAE_y K' :=
    (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le (by norm_num)).1 h3
  exact hne (p2Y_aux_y_injective h5)

/-- (Section 5, l.271-272, S5.25) "At y = 1 the magnetization is tanh h and all moments of positive
order vanish": the finite-volume pressure and magnetization of independent spins. -/
theorem p2Y_independent_spins (L : ℕ) [NeZero L] (h : ℝ) :
    p2E_psi L 0 h = Real.log (2 * Real.cosh h) ∧ p2E_mag L 0 h = Real.tanh h ∧
      HasDerivAt (fun h' : ℝ ↦ p2E_psi L 0 h') (Real.tanh h) h ∧
      ∀ n : ℕ, 1 ≤ n → p2E_mom L 0 n = 0 := by
  have hm : ∀ n : ℕ, p2E_mom L 0 (n + 1) = 0 := fun n ↦
    p2E_mom_zero_coupling L (n + 1) (Nat.succ_pos n)
  have h1 := (p2E_magfinite L 0 le_rfl h).2
  simp only [hm, zero_mul, tsum_zero, add_zero, mul_one] at h1
  have h2 := p2E_finite_pressure_tsum L 0 le_rfl h
  have hy : exAE_y 0 = 1 := by simp [exAE_y]
  simp only [hm, zero_mul, zero_div, tsum_zero, hy, Real.log_one, mul_zero, sub_zero] at h2
  refine ⟨h2, ?_, h1, fun n hn ↦ p2E_mom_zero_coupling L n hn⟩
  rw [← p2E_deriv_psi, h1.deriv]

/-- (Section 5, l.286-288, S5.28; Section 7, l.187-189, S7.23) "summing the geometric series, which
converges uniformly in λ for fixed 0 < w < 1" -/
theorem p2Y_geometric_uniform (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    TendstoUniformlyOn (fun (N : ℕ) (l : ℝ) ↦ ∑ n ∈ Finset.range N, (w * l) ^ n)
      (fun l : ℝ ↦ (1 - w * l)⁻¹) atTop (Set.Icc 0 1) := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun (n : ℕ) (l : ℝ) ↦ (w * l) ^ n)
    (s := Set.Icc 0 1) (summable_geometric_of_lt_one hw0.le hw1) fun n l hl ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hw0.le hl.1) n)]
      exact pow_le_pow_left₀ (mul_nonneg hw0.le hl.1) (mul_le_of_le_one_right hw0.le hl.2) n
  refine h.congr_right fun l hl ↦ ?_
  exact tsum_geometric_of_lt_one (mul_nonneg hw0.le hl.1)
    ((mul_le_of_le_one_right hw0.le hl.2).trans_lt hw1)

/-- The spin of the reduced configuration at a reduced site of the cube. -/
theorem p2Y_aux_spin_embed (L : ℕ) (S : Finset Site) (hS : S ⊆ box fun _ ↦ L) (x : Site)
    (hx : x ∈ box fun _ ↦ L) : spin (S.image (infraEmbed L)) (infraEmbed L x) = spin S x := by
  have h : infraEmbed L x ∈ S.image (infraEmbed L) ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 h
      exact zeroField_torus_embed_injOn L (Finset.mem_coe.2 (hS hz)) (Finset.mem_coe.2 hx) hzx ▸ hz
    · exact fun h ↦ Finset.mem_image_of_mem _ h
  simp only [spin, h]

/-- (Section 5, l.414-417, S5.39) "removing the 3L² edges joining opposite faces changes the
logarithm of each Boltzmann weight by at most 3KL²" -/
theorem p2Y_boundary_edges_weight (L : ℕ) [NeZero L] (K h : ℝ) :
    let E₀ : Finset (InfraSite L × Fin 3) :=
      (bonds (box fun _ ↦ L)).image fun b ↦ (infraEmbed L b.1, b.2)
    (Finset.univ \ E₀).card = 3 * L ^ 2 ∧
      Set.BijOn (fun S : Finset Site ↦ S.image (infraEmbed L))
        {S | S ⊆ box fun _ ↦ L} Set.univ ∧
      ∀ S ⊆ box fun _ ↦ L,
        |Real.log (p2E_weight L K h (S.image (infraEmbed L))) -
          Real.log (boltzmann (box fun _ ↦ L) (fun _ ↦ K) h S)| ≤ |K| * (3 * (L : ℝ) ^ 2) := by
  intro E₀
  have hinj := zeroField_torus_embed_injOn L
  have hinjE : Set.InjOn (fun b : Site × Fin 3 ↦ (infraEmbed L b.1, b.2))
      (bonds (box fun _ ↦ L)) := by
    intro b hb c hc hbc
    obtain ⟨h1, h2⟩ := Prod.mk.inj hbc
    exact Prod.ext (hinj (mem_bonds_iff.1 hb).1 (mem_bonds_iff.1 hc).1 h1) h2
  have hcard : (Finset.univ \ E₀).card = 3 * L ^ 2 := by
    have h1 : E₀.card = (bonds (box fun _ ↦ L)).card := Finset.card_image_of_injOn hinjE
    have h2 := zeroField_torus_card_latticeEdges L
    rw [latticeEdges, Finset.card_image_of_injective _ bond_sym2_injective] at h2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h1, Finset.card_univ,
      Fintype.card_prod, zeroField_torus_card, Fintype.card_fin]
    omega
  refine ⟨hcard, ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro S hS T hT hST
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1
        ((congrArg (infraEmbed L x ∈ ·) hST).mp (Finset.mem_image_of_mem _ hx))
      exact hinj (Finset.mem_coe.2 (hT hz)) (Finset.mem_coe.2 (hS hx)) hzx ▸ hz
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1
        ((congrArg (infraEmbed L x ∈ ·) hST).mpr (Finset.mem_image_of_mem _ hx))
      exact hinj (Finset.mem_coe.2 (hS hz)) (Finset.mem_coe.2 (hT hx)) hzx ▸ hz
  · intro T _
    refine ⟨(box fun _ ↦ L).filter fun x ↦ infraEmbed L x ∈ T, Finset.filter_subset _ _, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hz
      have h1 : z ∈ (box fun _ ↦ L).image (infraEmbed L) :=
        zeroField_torus_embed_image L ▸ Finset.mem_univ z
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  · intro S hS
    set T := S.image (infraEmbed L) with hT
    have hsite : ∑ x : InfraSite L, spin T x = ∑ x ∈ box fun _ ↦ L, spin S x := by
      rw [← zeroField_torus_embed_image L, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun x hx ↦ p2Y_aux_spin_embed L S hS x hx
    have hbond : ∑ b ∈ E₀, spin T b.1 * spin T (b.1 + infraUnit L b.2) =
        ∑ b ∈ bonds (box fun _ ↦ L), spin S b.1 * spin S (b.1 + unitVec b.2) := by
      rw [Finset.sum_image hinjE]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := mem_bonds_iff.1 hb
      rw [← infraEmbed_unitVec, ← infraEmbed_add, p2Y_aux_spin_embed L S hS _ hb'.1,
        p2Y_aux_spin_embed L S hS _ hb'.2]
    have hspin : ∀ (U : Finset (InfraSite L)) (x : InfraSite L), |spin U x| = 1 := fun U x ↦ by
      rw [spin]; split_ifs <;> simp
    rw [p2E_weight, boltzmann, Real.log_exp, Real.log_exp, hsite, add_sub_add_right_eq_sub,
      ← Finset.sum_sdiff (Finset.subset_univ E₀), hbond, mul_add]
    have hK : ∑ b ∈ bonds (box fun _ ↦ L), K * spin S b.1 * spin S (b.1 + unitVec b.2) =
        K * ∑ b ∈ bonds (box fun _ ↦ L), spin S b.1 * spin S (b.1 + unitVec b.2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hK, add_sub_cancel_right, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    calc |∑ b ∈ Finset.univ \ E₀, spin T b.1 * spin T (b.1 + infraUnit L b.2)|
        ≤ ∑ b ∈ Finset.univ \ E₀, |spin T b.1 * spin T (b.1 + infraUnit L b.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _b ∈ Finset.univ \ E₀, (1 : ℝ) := Finset.sum_congr rfl fun b _ ↦ by
          rw [abs_mul, hspin, hspin, one_mul]
      _ = 3 * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          push_cast
          ring

/-- (Section 6, l.29-30, S6.01) "For real fields u = tanh h and w = 1 - u² = sech² h, with ξ = ξ₀
w", where u = (1-t)/(1+t) and ξ = (1-y)t/(1+t)² at t = e^{-2h}. -/
theorem p2Y_real_field_variables (K h : ℝ) :
    (1 - Real.exp (-2 * h)) / (1 + Real.exp (-2 * h)) = Real.tanh h ∧
      1 - Real.tanh h ^ 2 = 1 / Real.cosh h ^ 2 ∧
      (1 - exAE_y K) * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 =
        exAE_d K * (1 - Real.tanh h ^ 2) := by
  have h2 : 1 - Real.tanh h ^ 2 = 1 / Real.cosh h ^ 2 := by
    rw [← sq_abs, exAP_one_sub_abs_tanh_sq]
  refine ⟨?_, h2, ?_⟩
  · have e : Real.exp (-2 * h) = Real.exp (-h) / Real.exp h := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [Real.tanh_eq, e]
    have := Real.exp_pos h
    field_simp
  · rw [(p2T_xi_range K h).1, h2, mul_one_div]

/-- (Section 6, l.203-204, S6.25) "A discrepancy at any order rules out equality in this
normalization. Agreement through a finite order tests only those coefficients." -/
theorem p2Y_discrepancy {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ (F : ℂ → ℂ) (m : ℕ), PowerSeries.coeff m (p2D_taylor F) ≠
      PowerSeries.coeff m ((p2D_fser y).map Complex.ofRealHom) → ¬ p2D_IsRep y F) ∧
    ∀ N : ℕ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      (∀ m ≤ N, PowerSeries.coeff m (p2D_taylor F) =
        PowerSeries.coeff m ((p2D_fser y).map Complex.ofRealHom)) ∧ ¬ p2D_IsRep y F := by
  have h1 : ∀ (F : ℂ → ℂ) (m : ℕ), PowerSeries.coeff m (p2D_taylor F) ≠
      PowerSeries.coeff m ((p2D_fser y).map Complex.ofRealHom) → ¬ p2D_IsRep y F :=
    fun F m hm hF ↦ hm (by rw [p2D_rep_taylor hy0 hy1 hF])
  refine ⟨h1, fun N ↦ ?_⟩
  have hK := (p2D_K_spec hy0 hy1).1
  have hc : ∀ m, PowerSeries.coeff m ((p2D_fser y).map Complex.ofRealHom) =
      (mayerCoeff m (p2D_K y) : ℂ) := fun m ↦ by
    rw [PowerSeries.coeff_map, p2D_fser_coeff_mayer hy0 hy1]
    rfl
  set c : ℕ → ℂ := fun n ↦ (mayerCoeff n (p2D_K y) : ℂ) + if n = N + 1 then 1 else 0 with hcdef
  have hbd : ∀ n, ‖c n‖ ≤ 2 := fun n ↦ by
    refine (norm_add_le _ _).trans ?_
    have a : ‖(mayerCoeff n (p2D_K y) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hfScalar_abs_mayerCoeff_le_one hK n
    have b : ‖(if n = N + 1 then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
    linarith
  have hsum : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun n : ℕ ↦ c n * z ^ n) (hfScalar (p2D_K y) z + z ^ (N + 1)) := fun z hz ↦ by
    have a := (hfScalar_summable hK hz).hasSum
    have b : HasSum (fun n : ℕ ↦ (if n = N + 1 then 1 else 0 : ℂ) * z ^ n) (z ^ (N + 1)) := by
      have := hasSum_ite_eq (N + 1) (z ^ (N + 1))
      refine this.congr_fun fun n ↦ ?_
      by_cases hn : n = N + 1
      · simp [hn]
      · simp [hn]
    exact (a.add b).congr_fun fun n ↦ by rw [hcdef]; ring
  have hT : ∀ m, PowerSeries.coeff m
      (p2D_taylor fun z ↦ hfScalar (p2D_K y) z + z ^ (N + 1)) = c m := fun m ↦ by
    rw [p2D_taylor, PowerSeries.coeff_mk]
    exact p2D_taylor_coeff_of_hasSum hbd hsum m
  refine ⟨fun z ↦ hfScalar (p2D_K y) z + z ^ (N + 1),
    (hfScalar_differentiableOn hK).add (differentiable_id.pow _).differentiableOn, ?_,
    fun m hm ↦ ?_, h1 _ (N + 1) ?_⟩
  · simp [hfScalar_zero hK]
  · rw [hT, hc, hcdef]
    simp [show m ≠ N + 1 by omega]
  · rw [hT, hc, hcdef]
    simp

/-- (Section 6, l.293-294, S6.34) "For exact data U(t) lies in D_X for all sufficiently small |t|.
Uniqueness of the fixed point gives U(t) = U_*(t) there." -/
theorem p2Y_exact_data_fixed_point {X : Type*} [NormedAddCommGroup X] {y : ℝ} {R : ℂ → X → X}
    {c : ℂ → X → ℂ}
    (hD : p2S_BoundaryData y R c) (uStar U : ℂ → X)
    (hStar : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ‖uStar t‖ ≤ 1 / 4 ∧ uStar t = R t (uStar t))
    (hU0 : Tendsto (fun t ↦ ‖U t‖) (𝓝 0) (𝓝 0)) (hU : ∀ᶠ t in 𝓝 (0 : ℂ), U t = R t (U t)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ‖U t‖ ≤ 1 / 4 ∧ U t = uStar t := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖U t‖ < 1 / 4 := hU0.eventually_lt_const (by norm_num)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ < 1 / 32 := by
    have := ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 32 by norm_num)
    filter_upwards [this] with t ht using mem_ball_zero_iff.1 ht
  filter_upwards [h1, h2, hU] with t ha hb hc
  exact ⟨ha.le, hfScalar_fixed_point_unique (hD.contraction t hb.le) ha.le (hStar t hb.le).1 hc
    (hStar t hb.le).2⟩

/-- (Section 6, l.298-300, S6.40) "the triangle inequality and (eq:boundary-contraction) give ‖v -
U_*‖ ≤ ε + ½‖v - U_*‖ on the inner disk", that is ‖v - U_*‖ ≤ 2ε. -/
theorem p2Y_contraction_step {X : Type*} [NormedAddCommGroup X] {y : ℝ} {R : ℂ → X → X}
    {c : ℂ → X → ℂ}
    (hD : p2S_BoundaryData y R c) (uStar v : ℂ → X) (r₀ ε : ℝ) (hr₀ : r₀ < 1 / 32)
    (hStar : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ‖uStar t‖ ≤ 1 / 4 ∧ uStar t = R t (uStar t))
    (hv : ∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t‖ ≤ 1 / 4)
    (hε : ∀ t : ℂ, ‖t‖ ≤ r₀ → ‖v t - R t (v t)‖ ≤ ε) (t : ℂ) (ht : ‖t‖ ≤ r₀) :
    ‖v t - uStar t‖ ≤ ε + 1 / 2 * ‖v t - uStar t‖ ∧ ‖v t - uStar t‖ ≤ 2 * ε := by
  have h0 : ‖t‖ ≤ 1 / 32 := ht.trans hr₀.le
  have h1 := hD.contraction t h0 (v t) (uStar t) (hv t ht) (hStar t h0).1
  rw [← (hStar t h0).2] at h1
  have h2 : ‖v t - uStar t‖ ≤ ‖v t - R t (v t)‖ + ‖R t (v t) - uStar t‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h3 := hε t ht
  constructor <;> linarith

/-- (Section 6, l.301-303, S6.40) "For any admissible F, Schwarz's lemma applied to (M_F - 1)/(M_F +
1)": the quotient is defined on the disk, vanishes at zero and has modulus at most |t|. -/
theorem p2Y_schwarz_quotient {F : ℂ → ℂ} (hF : HfScalarClass F) (t : ℂ) (ht : ‖t‖ < 1) :
    hfScalarMag F t + 1 ≠ 0 ∧ (hfScalarMag F 0 - 1) / (hfScalarMag F 0 + 1) = 0 ∧
      ‖(hfScalarMag F t - 1) / (hfScalarMag F t + 1)‖ ≤ ‖t‖ := by
  have hMd := hfScalarMag_differentiableOn hF.differentiableOn
  have hne : ∀ w : ℂ, ‖w‖ < 1 → hfScalarMag F w + 1 ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
    linarith [hF.mag_re_nonneg w hw]
  have hle : ∀ w : ℂ, ‖w‖ < 1 → ‖hfScalarMag F w - 1‖ ≤ ‖hfScalarMag F w + 1‖ := by
    intro w hw
    have h := hF.mag_re_nonneg w hw
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    nlinarith
  have h0 : (hfScalarMag F 0 - 1) / (hfScalarMag F 0 + 1) = 0 := by simp [hfScalarMag_zero]
  refine ⟨hne t ht, h0, ?_⟩
  refine Complex.norm_le_norm_of_mapsTo_ball
    (f := fun w ↦ (hfScalarMag F w - 1) / (hfScalarMag F w + 1))
    ((hMd.sub_const 1).div (hMd.add_const 1) fun w hw ↦ hne w (mem_ball_zero_iff.1 hw)) ?_ h0 ht
  intro w hw
  rw [mem_closedBall_zero_iff, norm_div]
  exact div_le_one_of_le₀ (hle w (mem_ball_zero_iff.1 hw)) (norm_nonneg _)

/-- (Section 6, l.314-315, S6.41) "The increment for f_y lies in the same interval, so the two
increments differ by at most h." -/
theorem p2Y_increments_differ {K : ℝ} (hK : 0 ≤ K) {F : ℂ → ℂ} (hF : HfScalarClass F) (h : ℝ)
    (hh : 0 < h) :
    |(hfScalarRadial F - (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re) -
      (hfScalarRadial (hfScalar K) - (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).re)| ≤ h := by
  have a := hfScalarRadial_sub_exp_mem hF hh
  have b := hfScalarRadial_sub_exp_mem (hfScalar_mem_class hK) hh
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- (Section 6, l.355-357, S6.46) "on |w| ≤ r < 1 the terms of positive order and their derivatives
with respect to w are bounded by r^n and n r^{n-1}, respectively. Both bounds are summable." -/
theorem p2Y_term_bounds (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    (∀ (w : ℂ) (n : ℕ), ‖w‖ ≤ r → 1 ≤ n → ‖(p2E_mom L K n : ℂ) * w ^ n‖ ≤ r ^ n ∧
      HasDerivAt (fun z : ℂ ↦ (p2E_mom L K n : ℂ) * z ^ n)
        ((p2E_mom L K n : ℂ) * (n * w ^ (n - 1))) w ∧
      ‖(p2E_mom L K n : ℂ) * (n * w ^ (n - 1))‖ ≤ n * r ^ (n - 1)) ∧
    (Summable fun n : ℕ ↦ r ^ n) ∧ Summable fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1) := by
  refine ⟨fun w n hw _ ↦ ?_, summable_geometric_of_lt_one hr0 hr1, ?_⟩
  · have hm : ‖(p2E_mom L K n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p2E_mom_nonneg L K hK n)]
      exact p2E_mom_le_one L K hK n
    refine ⟨?_, (hasDerivAt_pow n w).const_mul _, ?_⟩
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) hm).trans
        (pow_le_pow_left₀ (norm_nonneg _) hw n)
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) hm).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (Nat.cast_nonneg n))
  · rw [← summable_nat_add_iff 1]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have h2 := summable_geometric_of_lt_one hr0 hr1
    refine (h1.add h2).congr fun n ↦ ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring

/-- (Section 6, l.363, S6.46) "Since ξ ∂_ξ = w ∂_w" for ξ = ξ₀ w, 0 < y < 1. -/
theorem p2Y_euler_rescale (K : ℝ) (g : ℂ → ℂ) (w : ℂ) :
    w * deriv (fun w : ℂ ↦ g ((exAE_d K : ℂ) * w)) w =
      ((exAE_d K : ℂ) * w) * deriv g ((exAE_d K : ℂ) * w) := by
  rw [deriv_comp_mul_left, smul_eq_mul]
  ring

/-- (Section 6, l.396-397, S6.54) "For 0 < y < 1 the two branches in (eq:anti) meet at zero field,
where u = 0": the solutions of u² = 1 - 4ξ/(1-y) at the field h are ±tanh h, equal exactly at h
= 0. -/
theorem p2Y_branches_meet (K : ℝ) (hK : 0 < K) (h : ℝ) :
    (∀ u : ℝ, u ^ 2 = 1 - 4 * (exAE_d K / Real.cosh h ^ 2) / (1 - exAE_y K) ↔
      u = Real.tanh h ∨ u = -Real.tanh h) ∧
    (Real.tanh h = -Real.tanh h ↔ h = 0) ∧ Real.tanh 0 = 0 := by
  have hy : 1 - exAE_y K ≠ 0 := p2E_one_sub_y_ne_zero K hK.ne'
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h1 : 1 - 4 * (exAE_d K / Real.cosh h ^ 2) / (1 - exAE_y K) = Real.tanh h ^ 2 := by
    have h2 := (p2Y_real_field_variables K h).2.1
    have h3 : 4 * (exAE_d K / Real.cosh h ^ 2) / (1 - exAE_y K) = 1 / Real.cosh h ^ 2 := by
      rw [exAE_d]
      field_simp
    rw [h3, ← h2]
    ring
  refine ⟨fun u ↦ by rw [h1]; exact sq_eq_sq_iff_eq_or_eq_neg, ?_, Real.tanh_zero⟩
  constructor
  · intro h2
    have h3 : Real.tanh h = 0 := by linarith
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left hc] at h3
    exact Real.sinh_eq_zero.1 h3
  · rintro rfl
    simp

/-- (Section 6, l.401-402, S6.54) "Put s = (1 - u²)ξ₀. Then ds/s = -2u du/(1 - u²)" -/
theorem p2Y_log_differential (K : ℝ) (hK : 0 < K) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) * exAE_d K) (-2 * u * exAE_d K) u ∧
      (1 - u ^ 2) * exAE_d K ≠ 0 ∧
      -2 * u * exAE_d K / ((1 - u ^ 2) * exAE_d K) = -2 * u / (1 - u ^ 2) := by
  have hd : exAE_d K ≠ 0 := by
    rw [exAE_d]
    exact div_ne_zero (p2E_one_sub_y_ne_zero K hK.ne') (by norm_num)
  have h1 : 1 - u ^ 2 ≠ 0 := by nlinarith
  refine ⟨?_, mul_ne_zero h1 hd, mul_div_mul_right _ _ hd⟩
  have h2 := (((hasDerivAt_pow 2 u).const_sub 1).mul_const (exAE_d K))
  refine h2.congr_deriv ?_
  simp

/-- (Section 6, l.408-412, S6.55) (eq:Kbound) at u = tanh h > 0, all members of the chain: 𝓚(y,u) =
(m(y,h) - u)/(1 - u²), 0 ≤ 𝓚(y,u) ≤ (1 - u)/(1 - u²) = 1/(1 + u). -/
theorem p2Y_kernel_bound_chain (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    exAG_kernelB K (Real.tanh h) =
        (exAG_mag K h - Real.tanh h) / (1 - Real.tanh h ^ 2) ∧
      0 ≤ exAG_kernelB K (Real.tanh h) ∧
      exAG_kernelB K (Real.tanh h) ≤ (1 - Real.tanh h) / (1 - Real.tanh h ^ 2) ∧
      (1 - Real.tanh h) / (1 - Real.tanh h ^ 2) = 1 / (1 + Real.tanh h) := by
  have hu0 := exAP_tanh_pos h hh
  have hu1 : Real.tanh h < 1 := Real.tanh_lt_one h
  have h1 := exAG_kernelB_mag K hK _ hu0 hu1
  rw [Real.artanh_tanh] at h1
  have h2 : 0 < 1 - Real.tanh h ^ 2 := by nlinarith
  refine ⟨h1, (exAG_kernelB_bound K hK _ hu0 hu1).1, ?_, ?_⟩
  · rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [(exAG_mag_bounds K hK h hh).2]) h2.le
  · have h3 : 1 + Real.tanh h ≠ 0 := by linarith
    rw [div_eq_div_iff h2.ne' h3]
    ring

/-- (Section 6, l.413-415, S6.56) "The apparent pole at u = 1 cancels because 𝓑(0,y) = 0" -/
theorem p2Y_pole_cancels (K : ℝ) (hK : 0 ≤ K) :
    (∀ y : ℝ, exAG_AisoB y 0 = 0) ∧
      exAG_AisoB (exAE_y K) (exAE_d K * (1 - (1 : ℝ) ^ 2)) = 0 ∧
      Tendsto (exAG_kernelB K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) := by
  have h : ∀ y : ℝ, exAG_AisoB y 0 = 0 := fun y ↦ by simp [exAG_AisoB]
  refine ⟨h, ?_, exAG_kernelB_tendsto_one K hK⟩
  rw [one_pow, sub_self, mul_zero, h]

/-- (Section 6, l.417-418, S6.57) "As s runs from 0 to ξ₀ sech² h, the positive square root u = √(1
- s/ξ₀) runs from 1 to |tanh h|." -/
theorem p2Y_root_range (K : ℝ) (hK : 0 < K) (h : ℝ) :
    let u : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s / exAE_d K)
    u 0 = 1 ∧ u (exAE_d K / Real.cosh h ^ 2) = |Real.tanh h| ∧
      StrictAntiOn u (Set.Icc 0 (exAE_d K / Real.cosh h ^ 2)) ∧
      u '' Set.Icc 0 (exAE_d K / Real.cosh h ^ 2) = Set.Icc |Real.tanh h| 1 := by
  intro u
  have hd : 0 < exAE_d K := by
    have := (p2Y_variable_ranges.1 K hK).2.1
    rw [exAE_d]
    linarith
  have hw := exAP_sech_sq_mem h
  have h2 := (p2Y_real_field_variables K h).2.1
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u (exAE_d K / Real.cosh h ^ 2) = |Real.tanh h| := by
    have h3 : exAE_d K / Real.cosh h ^ 2 / exAE_d K = 1 / Real.cosh h ^ 2 := by
      field_simp
    change Real.sqrt _ = _
    rw [h3, ← h2, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  have hle : ∀ s ∈ Set.Icc 0 (exAE_d K / Real.cosh h ^ 2), s / exAE_d K ≤ 1 := fun s hs ↦ by
    rw [div_le_one hd]
    refine hs.2.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_of_le_one_right hd.le hw.2
  have hanti : StrictAntiOn u (Set.Icc 0 (exAE_d K / Real.cosh h ^ 2)) := by
    intro a ha b hb hab
    refine Real.sqrt_lt_sqrt (by linarith [hle b hb]) ?_
    have := div_lt_div_of_pos_right hab hd
    linarith
  have h0 : (0 : ℝ) ≤ exAE_d K / Real.cosh h ^ 2 := by positivity
  refine ⟨hu0, hu1, hanti, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    constructor
    · rw [← hu1]
      exact hanti.antitoneOn hs (Set.right_mem_Icc.2 h0) hs.2
    · rw [← hu0]
      exact hanti.antitoneOn (Set.left_mem_Icc.2 h0) hs hs.1
  · have hcont : ContinuousOn u (Set.Icc 0 (exAE_d K / Real.cosh h ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const _))).continuousOn
    have := intermediate_value_Icc' h0 hcont
    rwa [hu0, hu1] at this

/-- (Section 6, l.428-429, S6.58) "For y = 1 all moments of positive order vanish, so the kernel is
zero and the same formula holds." -/
theorem p2Y_kernel_zero_coupling : (∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) ∧ (∀ u :
    ℝ, exAG_kernelB 0 u = 0) ∧
    ∀ h : ℝ, pressure (fun _ ↦ 0) h = Real.log (2 * Real.cosh h) -
      3 / 4 * Real.log (exAE_y 0) - ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernelB 0 u := by
  have hk : ∀ u : ℝ, exAG_kernelB 0 u = 0 := fun u ↦ by
    rw [exAG_kernelB, exAG_d_zero, zero_mul, (p2Y_pole_cancels 0 le_rfl).1, mul_zero]
  refine ⟨exAP_zero_coupling.1, hk, fun h ↦ ?_⟩
  have hy : exAE_y 0 = 1 := by simp [exAE_y]
  simp only [hk, integral_zero, hy, Real.log_one, mul_zero, sub_zero]
  exact exAP_zero_coupling.2 h

/-- (Section 7, l.165-166, S7.20) "At zero field the function log(1 - λ) is unbounded at λ = 1." -/
theorem p2Y_log_unbounded : Tendsto (fun l : ℝ ↦ Real.log (1 - l)) (𝓝[<] 1) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Tendsto (fun l : ℝ ↦ 1 - l) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with l hl
    exact sub_pos.2 (Set.mem_Iio.1 hl)

/-- (Section 7, l.166-167, S7.20) "The moment estimate (eq:moment-bound) gives ν_y({1}) = lim_{n→∞}
m_n(y) = 0" -/
theorem p2Y_no_atom_at_one (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ ↦ exAE_M n K) atTop (𝓝 ((exAG_nu K).real {1})) ∧
      (exAG_nu K).real {1} = 0 := by
  have h1 : (exAG_nu K).real {1} = 0 := by
    rw [measureReal_def, (exAG_main_J47 K hK).2, ENNReal.toReal_zero]
  refine ⟨?_, h1⟩
  rw [h1]
  refine squeeze_zero (fun n ↦ (p2F_lem_uniform_limit K hK n).1)
    (fun n ↦ (p2F_lem_uniform_limit K hK n).2) ?_
  have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact (tendsto_inv_atTop_zero.comp h2).congr fun n ↦ (one_div _).symm

/-- (Section 7, l.223-224, S7.30) "At y = 1 all moments of positive order and the spontaneous
magnetization vanish, and every truncation is exact." -/
theorem p2Y_truncations_exact : (∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) ∧ spontaneousMagnetization 0 = 0 ∧
    (∀ N : ℕ, exAP_psiSeries N 0 0 = isoPressure 0) ∧
    ∀ (N : ℕ) (h : ℝ), exAP_psiSeries N 0 h = pressure (fun _ ↦ 0) h := by
  have hM := exAP_zero_coupling.1
  have hs : ∀ (N : ℕ) (h : ℝ), exAP_psiSeries N 0 h = pressure (fun _ ↦ 0) h := fun N h ↦ by
    rw [exAP_zero_coupling.2, exAP_psiSeries, exAG_d_zero]
    simp
  refine ⟨hM, ?_, fun N ↦ hs N 0, hs⟩
  refine tendsto_nhds_unique (exAP_main_J60 0 le_rfl).2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hM n hn, mul_zero]

/-- (Section 7, l.248-253, S7.32) "For any fixed c > 1 and sufficiently large n" the displayed
squeeze of m_n between the difference quotients of S at ⌊cn⌋, n and ⌊n/c⌋. -/
theorem p2Y_squeeze_floor (K c : ℝ) (hK : 0 ≤ K) (hc : 1 < c) :
    let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, exAE_M j K
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) / c⌋₊ < n ∧ n < ⌊c * n⌋₊ ∧
      (S ⌊c * n⌋₊ - S n) / ((⌊c * n⌋₊ : ℝ) - n) ≤ exAE_M n K ∧
        exAE_M n K ≤ (S n - S ⌊(n : ℝ) / c⌋₊) / ((n : ℝ) - ⌊(n : ℝ) / c⌋₊) := by
  intro S
  have hc0 : 0 < c := by linarith
  have h1 : Tendsto (fun n : ℕ ↦ (c - 1) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [eventually_ge_atTop 1, h1.eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ⌊(n : ℝ) / c⌋₊ < n := by
    rw [Nat.floor_lt (by positivity)]
    exact div_lt_self hn0 hc
  have hb : n < ⌊c * n⌋₊ := by
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    push_cast
    nlinarith
  exact ⟨ha, hb, (p2Y_tauberian_squeeze K hK).2 _ n _ ha hb⟩

/-- (Section 7, l.254-257, S7.32) "Letting c ↓ 1 gives the first limit": both outer limits tend to
m_sp(y)/√π. -/
theorem p2Y_outer_limits (K : ℝ) :
    Tendsto (fun c : ℝ ↦ 2 * spontaneousMagnetization K / Real.sqrt Real.pi *
        (1 / (1 + Real.sqrt c))) (𝓝[>] 1) (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) ∧
      Tendsto (fun c : ℝ ↦ 2 * spontaneousMagnetization K / Real.sqrt Real.pi *
        (Real.sqrt c / (1 + Real.sqrt c))) (𝓝[>] 1)
        (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 1) (𝓝 1) := by
    have h := Real.continuous_sqrt.tendsto 1
    rw [Real.sqrt_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun c : ℝ ↦ 1 + Real.sqrt c) (𝓝[>] 1) (𝓝 (1 + 1)) := hs.const_add 1
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ)).div hd (by norm_num)).const_mul
      (2 * spontaneousMagnetization K / Real.sqrt Real.pi)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  · have h := (hs.div hd (by norm_num)).const_mul
      (2 * spontaneousMagnetization K / Real.sqrt Real.pi)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring

end Ising3D
