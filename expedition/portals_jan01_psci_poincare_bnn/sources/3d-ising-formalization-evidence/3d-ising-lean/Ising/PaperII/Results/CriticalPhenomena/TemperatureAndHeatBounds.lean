import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.MagneticField.Response.SusceptibilityBound

set_option autoImplicit false

/-!
# Paper II challenge: C65 to C68 (section 8, critical temperature and specific-heat exponent)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace Ising3D

section

open Finset

/-- The box limit of the DCT inequality between two couplings `β_c ≤ b₀ ≤ β'`. -/
theorem chCr_aux_mf_box_limit {b₀ β' h : ℝ} (hb₀ : criticalCoupling ≤ b₀) (hb : b₀ ≤ β')
    (hh : 0 ≤ h) (K : ℕ) :
    (β' - b₀) * h ≤ plusMagM β' h (cube K) 0 *
      (β' * (pressure (fun _ ↦ β') h - pressure (fun _ ↦ β') 0) -
        b₀ * (pressure (fun _ ↦ b₀) h - pressure (fun _ ↦ b₀) 0)) := by
  have hc0 : 0 < b₀ := criticalCoupling_pos.trans_le hb₀
  have hf : Tendsto (fun L : Fin 3 → ℕ ↦ (β' - b₀) * h -
      (β' ^ 2 - b₀ ^ 2) / 2 *
        ((∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))) atTop
      (𝓝 ((β' - b₀) * h)) := by
    simpa using (magMF_tendsto_boundary_div.const_mul
      ((β' ^ 2 - b₀ ^ 2) / 2)).const_sub ((β' - b₀) * h)
  have hp : ∀ b h' : ℝ, Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) (fun _ ↦ b) h') / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (pressure (fun _ ↦ b) h')) := fun b h' ↦ tendsto_pressure (fun _ ↦ b) h'
  have hg := ((((hp β' h).sub (hp β' 0)).const_mul β').sub
    (((hp b₀ h).sub (hp b₀ 0)).const_mul b₀)).const_mul (plusMagM β' h (cube K) 0)
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [plusMag_eventually_card_pos] with L hL
  have hineq := magMF_box_ineq (box L) hc0 hb hh
    (fun b hb' h' hh' y hy ↦
      magMF_gibbs_le_plusMagM (hc0.le.trans hb'.1) hb'.2 hh'.1 hh'.2 (box L) hy K)
    (fun b hb' o _ S _ hoS ↦ magMF_phi_ge_one (hb₀.trans hb'.1) S hoS)
  rw [card_box] at hineq
  have hdiv := div_le_div_of_nonneg_right hineq hL.le
  have e1 : (β' - b₀) * h - (β' ^ 2 - b₀ ^ 2) / 2 *
      ((∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) =
      ((β' - b₀) * h * ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        (β' ^ 2 - b₀ ^ 2) / 2 * ∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    field_simp
  rw [e1]
  refine hdiv.trans (le_of_eq ?_)
  ring

/-- Convexity: `h M(b) ≤ p(b, h) - p(b, 0)` for `b ≥ 0`, `h > 0`. -/
theorem chCr_aux_pressure_sub_ge {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) :
    h * spontaneousMagnetization b ≤ pressure (fun _ ↦ b) h - pressure (fun _ ↦ b) 0 := by
  have hd := ((exAP_one_sided_derivatives b hb).1).Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have hconv := exAG_pressure_convex b
  have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope (fun h ↦ pressure (fun _ ↦ b) h) 0 x ≤
      (pressure (fun _ ↦ b) h - pressure (fun _ ↦ b) 0) / h := by
    filter_upwards [Ioo_mem_nhdsGT hh] with x hx
    have := hconv.secant_mono (a := 0) (x := x) (y := h) (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hx.1.ne' hh.ne' hx.2.le
    rw [slope_def_field]
    simpa using this
  have := le_of_tendsto hd hle
  rwa [le_div_iff₀ hh, mul_comm] at this

/-- The two-coupling inequality at finite `h` and `K`:
`β' - b₀ ≤ U (β' U - b₀ M(b₀))` with `U = ⟨σ_0⟩⁺_{cube K, β', h}`. -/
theorem chCr_aux_mf_pair_U {b₀ β' h : ℝ} (hb₀ : criticalCoupling ≤ b₀) (hb : b₀ ≤ β')
    (hh : 0 < h) (K : ℕ) :
    β' - b₀ ≤ plusMagM β' h (cube K) 0 *
      (β' * plusMagM β' h (cube K) 0 - b₀ * spontaneousMagnetization b₀) := by
  have hc0 : 0 < b₀ := criticalCoupling_pos.trans_le hb₀
  have hβ' : 0 < β' := hc0.trans_le hb
  have hU := magMF_plusMagM_nonneg hβ'.le hh.le K
  have hmain := chCr_aux_mf_box_limit hb₀ hb hh.le K
  have hQ := pressure_sub_le_mul_plusMagM hβ'.le hh K
  have hQ0 := chCr_aux_pressure_sub_ge hc0.le hh
  set U := plusMagM β' h (cube K) 0
  have h1 : U * (β' * (pressure (fun _ ↦ β') h - pressure (fun _ ↦ β') 0) -
      b₀ * (pressure (fun _ ↦ b₀) h - pressure (fun _ ↦ b₀) 0)) ≤
      U * (β' * (h * U) - b₀ * (h * spontaneousMagnetization b₀)) := by
    refine mul_le_mul_of_nonneg_left ?_ hU
    nlinarith
  have h2 : (β' - b₀) * h ≤ (U * (β' * U - b₀ * spontaneousMagnetization b₀)) * h := by
    nlinarith
  exact le_of_mul_le_mul_right h2 hh

/-- The two-coupling inequality: for `β_c ≤ b₀ ≤ β'`,
`β' - b₀ ≤ M(β') (β' M(β') - b₀ M(b₀))`. -/
theorem chCr_aux_mf_pair {b₀ β' : ℝ} (hb₀ : criticalCoupling ≤ b₀) (hb : b₀ ≤ β') :
    β' - b₀ ≤ spontaneousMagnetization β' *
      (β' * spontaneousMagnetization β' - b₀ * spontaneousMagnetization b₀) := by
  have hc0 : 0 < b₀ := criticalCoupling_pos.trans_le hb₀
  have hβ' : 0 < β' := hc0.trans_le hb
  rcases hb.lt_or_eq with hlt | heq
  swap
  · subst heq
    simp
  set M₀ := spontaneousMagnetization b₀
  set q : ℝ → ℝ := fun c ↦ c * (β' * c - b₀ * M₀) - (β' - b₀) with hq
  by_contra hcon
  have hqM : q (spontaneousMagnetization β') < 0 := by
    simp only [hq]
    linarith [not_le.1 hcon]
  have hqc : Continuous q := by
    simp only [hq]
    fun_prop
  obtain ⟨c, hcq, hcM⟩ := (((hqc.tendsto _).eventually (gt_mem_nhds hqM)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi
      (spontaneousMagnetization β')))).exists
  have hcM' : spontaneousMagnetization β' < c := hcM
  have hcle : c ≤ spontaneousMagnetization β' := by
    refine le_spontaneousMagnetization_of_plusMagM hβ'.le one_pos fun h hh _ K ↦ ?_
    have hU := magMF_plusMagM_nonneg hβ'.le hh.le K
    have hp := chCr_aux_mf_pair_U hb₀ hb hh K
    set U := plusMagM β' h (cube K) 0
    by_contra hUc
    have hUc' : U < c := not_le.1 hUc
    have hqc' : c * (β' * c - b₀ * M₀) - (β' - b₀) < 0 := hcq
    change β' - b₀ ≤ U * (β' * U - b₀ * M₀) at hp
    have e1 : U * (β' * U - b₀ * M₀) ≤ U * (β' * c - b₀ * M₀) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hU
    rcases le_or_gt (β' * c - b₀ * M₀) 0 with hneg | hpos
    · have := mul_nonpos_of_nonneg_of_nonpos hU hneg
      linarith
    · have := mul_le_mul_of_nonneg_right hUc'.le hpos.le
      linarith
  linarith

/-- `M` is nondecreasing above `β_c`. -/
theorem chCr_aux_mf_mono {b₀ β' : ℝ} (hb₀ : criticalCoupling ≤ b₀) (hb : b₀ ≤ β') :
    spontaneousMagnetization b₀ ≤ spontaneousMagnetization β' := by
  rcases hb.lt_or_eq with hlt | heq
  · have hp := chCr_aux_mf_pair hb₀ hb
    have h0 := spontaneousMagnetization_nonneg β'
    have h1 := spontaneousMagnetization_le_one b₀
    have hc0 : 0 < b₀ := criticalCoupling_pos.trans_le hb₀
    by_contra hcon
    have hlt' := not_le.1 hcon
    have h2 : b₀ * spontaneousMagnetization β' ^ 2 ≤
        b₀ * (spontaneousMagnetization β' * spontaneousMagnetization b₀) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc0.le
    have h3 : 1 ≤ spontaneousMagnetization β' ^ 2 := by nlinarith
    nlinarith
  · rw [heq]


/-- One step of the integration of `1 ≤ M ∂_b(bM)`: with `F(b) = b² (M(b)² - 1)` and
`β_c < a ≤ b₀ ≤ β' ≤ β`, `M(a) (F(β') - F(b₀)) ≥ -(β' - b₀) β (M(β') - M(b₀))`. -/
theorem chCr_aux_mf_step {a b₀ β' β : ℝ} (ha : criticalCoupling < a) (h1 : a ≤ b₀)
    (h2 : b₀ ≤ β') (h3 : β' ≤ β) :
    -((β' - b₀) * β * (spontaneousMagnetization β' - spontaneousMagnetization b₀)) ≤
      spontaneousMagnetization a *
        (β' ^ 2 * (spontaneousMagnetization β' ^ 2 - 1) -
          b₀ ^ 2 * (spontaneousMagnetization b₀ ^ 2 - 1)) := by
  have hb₀ : criticalCoupling ≤ b₀ := ha.le.trans h1
  have hc0 : 0 < b₀ := criticalCoupling_pos.trans_le hb₀
  have hP := chCr_aux_mf_pair hb₀ h2
  have hma := spontaneousMagnetization_pos_of_criticalCoupling_lt ha
  have hm1 := chCr_aux_mf_mono ha.le h1
  have hm2 := chCr_aux_mf_mono hb₀ h2
  set m := spontaneousMagnetization a
  set M₀ := spontaneousMagnetization b₀
  set M' := spontaneousMagnetization β'
  have hprod : 0 ≤ (M' * (β' * M' - b₀ * M₀) - (β' - b₀)) * (β' * M' + b₀ * M₀) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : 0 ≤ M' * (β' ^ 2 * (M' ^ 2 - 1) - b₀ ^ 2 * (M₀ ^ 2 - 1)) +
      (β' - b₀) * b₀ * (M' - M₀) := by
    have e : M' * (β' ^ 2 * (M' ^ 2 - 1) - b₀ ^ 2 * (M₀ ^ 2 - 1)) +
        (β' - b₀) * b₀ * (M' - M₀) =
        (M' * (β' * M' - b₀ * M₀) - (β' - b₀)) * (β' * M' + b₀ * M₀) := by ring
    rw [e]
    exact hprod
  have hd : 0 ≤ (β' - b₀) * (M' - M₀) := mul_nonneg (by linarith) (by linarith)
  have hb : (β' - b₀) * b₀ * (M' - M₀) ≤ (β' - b₀) * β * (M' - M₀) := by nlinarith
  set D := β' ^ 2 * (M' ^ 2 - 1) - b₀ ^ 2 * (M₀ ^ 2 - 1)
  rcases le_or_gt 0 D with hD | hD
  · nlinarith
  · have : M' * D ≤ m * D := mul_le_mul_of_nonpos_right (hm1.trans hm2) hD.le
    linarith

/-- `F(b) = b² (M(b)² - 1)` is nondecreasing: `F(a) ≤ F(β)` for `β_c < a ≤ β`. -/
theorem chCr_aux_mf_F_mono {a β : ℝ} (ha : criticalCoupling < a) (hab : a ≤ β) :
    a ^ 2 * (spontaneousMagnetization a ^ 2 - 1) ≤
      β ^ 2 * (spontaneousMagnetization β ^ 2 - 1) := by
  set F : ℝ → ℝ := fun b ↦ b ^ 2 * (spontaneousMagnetization b ^ 2 - 1) with hF
  have hma := spontaneousMagnetization_pos_of_criticalCoupling_lt ha
  have hstep : ∀ n : ℕ, 0 < n →
      -((β - a) * β / n) ≤ spontaneousMagnetization a * (F β - F a) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set t : ℕ → ℝ := fun i ↦ a + i * ((β - a) / n) with ht
    have hδ : 0 ≤ (β - a) / n := div_nonneg (by linarith) hn'.le
    have ht0 : t 0 = a := by simp [ht]
    have htn : t n = β := by simp only [ht]; field_simp; ring
    have htmem : ∀ i ∈ Finset.range n, a ≤ t i ∧ t i ≤ t (i + 1) ∧ t (i + 1) ≤ β := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hi
        exact_mod_cast this
      refine ⟨?_, ?_, ?_⟩
      · simp only [ht]
        nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      · simp only [ht]
        push_cast
        nlinarith
      · simp only [ht]
        push_cast
        have : ((i : ℝ) + 1) * ((β - a) / n) ≤ n * ((β - a) / n) :=
          mul_le_mul_of_nonneg_right hi' hδ
        rw [mul_div_cancel₀ _ hn'.ne'] at this
        linarith
    have hsum := Finset.sum_le_sum fun i hi ↦ chCr_aux_mf_step ha (htmem i hi).1
      (htmem i hi).2.1 ((htmem i hi).2.2)
    have hdt : ∀ i : ℕ, t (i + 1) - t i = (β - a) / n := fun i ↦ by
      simp only [ht]
      push_cast
      ring
    simp only [hdt] at hsum
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i ↦ spontaneousMagnetization (t i)),
      Finset.sum_range_sub (fun i ↦ t i ^ 2 * (spontaneousMagnetization (t i) ^ 2 - 1)),
      ht0, htn] at hsum
    have h1 := spontaneousMagnetization_le_one β
    have h0 := spontaneousMagnetization_nonneg a
    have hc : 0 ≤ (β - a) / n * β := mul_nonneg hδ (by linarith [criticalCoupling_pos])
    have : (β - a) / n * β * (spontaneousMagnetization β - spontaneousMagnetization a) ≤
        (β - a) / n * β := by nlinarith
    have e : (β - a) * β / n = (β - a) / n * β := by ring
    rw [e]
    simp only [hF]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ -((β - a) * β / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((β - a) * β)).neg
  have h0 : 0 ≤ spontaneousMagnetization a * (F β - F a) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hstep n hn
  have := (mul_nonneg_iff_of_pos_left hma).1 h0
  simp only [hF] at this
  linarith

/-- **The sharp mean-field bound** (Duminil-Copin–Tassion, theorem 2.1): for `β ≥ β_c`,
`1 - (β_c/β)² ≤ M(β)²`. -/
theorem chCr_aux_mf_sharp {β : ℝ} (hβ : criticalCoupling ≤ β) :
    1 - (criticalCoupling / β) ^ 2 ≤ spontaneousMagnetization β ^ 2 := by
  have hc := criticalCoupling_pos
  have hβ0 : 0 < β := hc.trans_le hβ
  rcases hβ.lt_or_eq with hlt | heq
  swap
  · rw [← heq, div_self hc.ne']
    simp only [one_pow, sub_self]
    positivity
  have hF : -criticalCoupling ^ 2 ≤ β ^ 2 * (spontaneousMagnetization β ^ 2 - 1) := by
    have hcont : Tendsto (fun a : ℝ ↦ -a ^ 2) (𝓝[>] criticalCoupling)
        (𝓝 (-criticalCoupling ^ 2)) :=
      ((continuous_pow 2).neg.tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with a ha
    have h1 := chCr_aux_mf_F_mono ha.1 ha.2.le
    have h2 : -a ^ 2 ≤ a ^ 2 * (spontaneousMagnetization a ^ 2 - 1) := by
      nlinarith [sq_nonneg (a * spontaneousMagnetization a)]
    linarith
  rw [div_pow, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith

end

end Ising3D

namespace IsingGalois

/-- `couplingOf (e^{-4K}) = K`. -/
theorem chCr_aux_couplingOf_exp (K : ℝ) : couplingOf (Real.exp (-4 * K)) = K := by
  rw [couplingOf, Real.log_exp]
  ring

/-- For `0 < y ≤ 1` the coupling `-¼ log y` is nonnegative. -/
theorem chCr_aux_couplingOf_nonneg (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ couplingOf y := by
  rw [ch_couplingOf_eq]
  exact Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩

/-- For `0 < y ≤ 1`: `m_sp(y) = M(K)` at `K = -¼ log y`. -/
theorem chCr_aux_spontaneousMag_eq (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    spontaneousMag y = Ising3D.spontaneousMagnetization (couplingOf y) := by
  rw [chA_aux_spontaneousMag y hy0 hy1, ch_couplingOf_eq]

/-- For `0 < y`: `m_n(y) = M_n(K)` at `K = -¼ log y`, `n ≥ 1`, and
`X_N(y) = 1 + Σ_{n=1}^N M_n(K)`. -/
theorem chCr_aux_critX_eq (N : ℕ) (y : ℝ) (hy0 : 0 < y) :
    critX N y = 1 + ∑ n ∈ Finset.Icc 1 N, Ising3D.exAE_M n (couplingOf y) := by
  rw [critX, ch_couplingOf_eq]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ chP_aux_moment_eq n (Finset.mem_Icc.1 hn).1 y hy0

/-- `X_N(y) ≥ 1` for `0 < y ≤ 1`. -/
theorem chCr_aux_one_le_critX (N : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) : 1 ≤ critX N y := by
  rw [chCr_aux_critX_eq N y hy0]
  have := Finset.sum_nonneg fun n (_ : n ∈ Finset.Icc 1 N) ↦
    Ising3D.exAP_M_nonneg _ (chCr_aux_couplingOf_nonneg y hy0 hy1) n
  linarith

/-- The challenge's `K_c` is the library's critical coupling. -/
theorem chCr_aux_critCoupling_eq : critCoupling = Ising3D.criticalCoupling := by
  have hc := Ising3D.criticalCoupling_pos
  have hset : ∀ K : ℝ, K ∈ {K : ℝ | 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))} ↔
      0 < K ∧ 0 < Ising3D.spontaneousMagnetization K := by
    intro K
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hK ↦ ?_
    rw [chCr_aux_spontaneousMag_eq _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)),
      chCr_aux_couplingOf_exp]
  have hbdd : BddBelow {K : ℝ | 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))} :=
    ⟨0, fun K hK ↦ ((hset K).1 hK).1.le⟩
  have hmem : ∀ ε : ℝ, 0 < ε → Ising3D.criticalCoupling + ε ∈
      {K : ℝ | 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))} := fun ε hε ↦
    (hset _).2 ⟨by linarith,
      Ising3D.spontaneousMagnetization_pos_of_criticalCoupling_lt (by linarith)⟩
  unfold critCoupling
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf ⟨_, hmem 1 one_pos⟩ ?_)
  · exact (csInf_le hbdd (hmem (ε / 2) (by linarith))).trans_lt (by linarith)
  · intro K hK
    obtain ⟨h1, h2⟩ := (hset K).1 hK
    by_contra hlt
    rw [Ising3D.spontaneousMagnetization_eq_zero_of_lt h1 (not_le.1 hlt)] at h2
    exact lt_irrefl _ h2

/-- `4^N X_N` is the image of an integer polynomial. -/
theorem chCr_aux_critXPoly_eq_map (N : ℕ) : critXPoly N =
    (C ((4 : ℤ) ^ N) + ∑ n ∈ Finset.Icc 1 N,
      C (2 * (4 : ℤ) ^ (N - n)) * (1 - X) ^ n * Ising3D.exAE_B n).map (Int.castRingHom ℚ) := by
  rw [critXPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ch_Bpoly_eq n (Finset.mem_Icc.1 hn).1]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, C_mul, C_pow, C_ofNat]

/-- `aeval y (4^N X_N) = 4^N X_N(y)`. -/
theorem chCr_aux_aeval_critXPoly (N : ℕ) (y : ℝ) : aeval y (critXPoly N) = 4 ^ N * critX N y := by
  rw [critXPoly, critX, map_add, map_sum, mul_add, Finset.mul_sum, aeval_C]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN := (Finset.mem_Icc.1 hn).2
    rw [map_mul, map_mul, aeval_C, map_pow, map_sub, map_one, aeval_X, moment, Bval]
    have h4 : (4 : ℝ) ^ N = 4 ^ (N - n) * 4 ^ n := by rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [h4, div_pow]
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
    field_simp

/-- For `t ∈ [0, 1]`: `1/(1 - t (1 - 1/(N + 1))) ≤ Σ_{j ≤ N} t^j`. -/
theorem chCr_aux_resolvent_le (N : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / (1 - t * (1 - 1 / ((N : ℝ) + 1))) ≤ ∑ j ∈ Finset.range (N + 1), t ^ j := by
  set S := ∑ j ∈ Finset.range (N + 1), t ^ j with hSdef
  have hgeom : S * (t - 1) = t ^ (N + 1) - 1 := geom_sum_mul t (N + 1)
  have hS : ((N : ℝ) + 1) * t ^ N ≤ S := by
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1)) (fun j ↦ t ^ j) (t ^ N)
      fun j hj ↦ pow_le_pow_of_le_one ht0 ht1 (by simp at hj; omega)
    simpa [nsmul_eq_mul] using this
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have ha1 : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hN]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hpos : 0 < 1 - t * (1 - 1 / ((N : ℝ) + 1)) := by nlinarith
  rw [div_le_iff₀ hpos]
  have h3 : t ^ (N + 1) ≤ t * S * (1 / ((N : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left hS (mul_nonneg ht0 ha.le)
    rw [pow_succ]
    have e : t * (1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) * t ^ N) = t ^ N * t := by
      field_simp
    nlinarith
  nlinarith

/-- The finite-moment bound on the magnetization: for `K ≥ 0`, `h > 0` with
`tanh² h = 1/(N + 1)`: `m(K, h) ≤ tanh h (1 + Σ_{n=1}^N M_n(K))`. -/
theorem chCr_aux_mag_le (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (ht : Real.tanh h ^ 2 = 1 / ((N : ℝ) + 1)) :
    Ising3D.exAG_mag K h ≤ Real.tanh h * (1 + ∑ n ∈ Finset.Icc 1 N, Ising3D.exAE_M n K) := by
  obtain ⟨hint, heq⟩ := Ising3D.exAG_mag_formula K hK h hh
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (Ising3D.exAP_tanh_pos h hh).le
  have hpow : ∀ j : ℕ, Integrable (fun t : ℝ ↦ t ^ j) (Ising3D.exAG_nu K) := fun j ↦
    Ising3D.exAB_integrable_of_bound _ (Ising3D.exAG_nu_support K) _ (by fun_prop) 1
      fun t ht ↦ by
        rw [abs_of_nonneg (pow_nonneg ht.1 j)]
        exact pow_le_one₀ ht.1 ht.2
  calc ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂(Ising3D.exAG_nu K)
      ≤ ∫ t, ∑ j ∈ Finset.range (N + 1), t ^ j ∂(Ising3D.exAG_nu K) := by
        refine integral_mono_ae hint (integrable_finsetSum _ fun j _ ↦ hpow j) ?_
        filter_upwards [Ising3D.exAB_ae_mem _ (Ising3D.exAG_nu_support K)] with t htm
        rw [ht]
        exact chCr_aux_resolvent_le N t htm.1 htm.2
    _ = ∑ j ∈ Finset.range (N + 1), Ising3D.exAE_M j K := by
        rw [integral_finsetSum _ fun j _ ↦ hpow j]
        exact Finset.sum_congr rfl fun j _ ↦ Ising3D.exAG_moment_eq K hK j
    _ = 1 + ∑ n ∈ Finset.Icc 1 N, Ising3D.exAE_M n K := by
        rw [Finset.sum_range_succ', chP_aux_sum_Icc_eq, add_comm]
        simp [Ising3D.exAE_M]

/-- `h_N = artanh (N + 1)^{-1/2}` is positive and `tanh h_N = (N + 1)^{-1/2}`. -/
theorem chCr_aux_hN (N : ℕ) (hN : 1 ≤ N) :
    0 < Real.artanh (1 / Real.sqrt ((N : ℝ) + 1)) ∧
      Real.tanh (Real.artanh (1 / Real.sqrt ((N : ℝ) + 1))) = 1 / Real.sqrt ((N : ℝ) + 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 1 < Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hu0 : 0 < 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
  have hu1 : 1 / Real.sqrt ((N : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hs
  exact ⟨Real.artanh_pos ⟨hu0, hu1⟩, Real.tanh_artanh ⟨by linarith, hu1⟩⟩

/-- (eq:finite-moment-magnetization) `m_sp(y) ≤ m(y, h_N) ≤ X_N(y)/√(N + 1)`. -/
theorem chCr_aux_finite_moment_mag (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    spontaneousMag y ≤ magnetization y (Real.artanh (1 / Real.sqrt ((N : ℝ) + 1))) ∧
      magnetization y (Real.artanh (1 / Real.sqrt ((N : ℝ) + 1))) ≤
        critX N y / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨hpos, htanh⟩ := chCr_aux_hN N hN
  set h := Real.artanh (1 / Real.sqrt ((N : ℝ) + 1)) with hhdef
  have hK : 0 ≤ Ising3D.p2F_K y := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  rw [chP_aux_magnetization_eq y hy0 hy1, chA_aux_spontaneousMag y hy0 hy1]
  refine ⟨?_, ?_⟩
  · have hmono : MonotoneOn (Ising3D.exAG_mag (Ising3D.p2F_K y)) (Set.Ioi 0) :=
      ((Ising3D.exAG_pressure_convex _).subset (Set.subset_univ _) (convex_Ioi 0)).monotoneOn_deriv
        fun x hx ↦ (Ising3D.exAG_mag_hasDerivAt _ hK x hx).differentiableAt
    refine le_of_tendsto (Ising3D.exAG_mag_tendsto _ hK) ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with h' hh'
    exact hmono hh'.1 hpos hh'.2.le
  · have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have ht : Real.tanh h ^ 2 = 1 / ((N : ℝ) + 1) := by
      rw [htanh, div_pow, Real.sq_sqrt hN0.le, one_pow]
    have h1 := chCr_aux_mag_le _ hK N h hpos ht
    rw [htanh] at h1
    rw [chCr_aux_critX_eq N y hy0, ch_couplingOf_eq, div_eq_mul_one_div, mul_comm]
    exact h1

/-- **The comparison of susceptibilities** (`Ising3D.chi_le_susceptibility`): for `K ≥ 0` with
summable two-point function, `χ(K) = 1 + Σ_{n ≥ 1} M_n(K) ≤ Σ_x ⟨σ_0 σ_x⟩_K`. -/
theorem chCr_aux_chiE_le_susceptibility (K : ℝ) (hK : 0 ≤ K)
    (hs : Summable (Ising3D.twoPoint K)) :
    Ising3D.exAP_chiE K ≤ ENNReal.ofReal (Ising3D.susceptibility K) :=
  Ising3D.chi_le_susceptibility K hK hs

/-- `X_N(y) ≤ Σ_x ⟨σ_0 σ_x⟩_K` at `K = -¼ log y` when the two-point function is summable. -/
theorem chCr_aux_critX_le_susceptibility (N : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hs : Summable (Ising3D.twoPoint (couplingOf y))) :
    critX N y ≤ Ising3D.susceptibility (couplingOf y) := by
  have hK := chCr_aux_couplingOf_nonneg y hy0 hy1
  have h0 : ∀ n : ℕ, 0 ≤ Ising3D.exAE_M (n + 1) (couplingOf y) := fun n ↦
    Ising3D.exAP_M_nonneg _ hK _
  have hχ : 0 ≤ Ising3D.susceptibility (couplingOf y) :=
    tsum_nonneg fun x ↦ Ising3D.twoPoint_nonneg _ hK x
  rw [chCr_aux_critX_eq N y hy0, chP_aux_sum_Icc_eq]
  have h1 : ENNReal.ofReal (1 + ∑ n ∈ Finset.range N, Ising3D.exAE_M (n + 1) (couplingOf y)) ≤
      Ising3D.exAP_chiE (couplingOf y) := by
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun n _ ↦ h0 n), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ h0 n, Ising3D.exAP_chiE]
    exact add_le_add_right (sum_le_tsum _) 1
  exact (ENNReal.ofReal_le_ofReal_iff hχ).1
    (h1.trans (chCr_aux_chiE_le_susceptibility _ hK hs))

/-- Telescoping bounds `2(√(N+1) - 1) ≤ Σ_{n < N} (n + 1)^{-1/2} ≤ 2√N`. -/
theorem chCr_aux_sum_inv_sqrt_bounds (N : ℕ) :
    2 * (Real.sqrt ((N : ℝ) + 1) - 1) ≤
        ∑ n ∈ Finset.range N, 1 / Real.sqrt ((n : ℝ) + 1) ∧
      ∑ n ∈ Finset.range N, 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have ha : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have hb2 := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hc2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1 + 1)
    have hb0 := Real.sqrt_nonneg (N : ℝ)
    have hc0 := Real.sqrt_nonneg ((N : ℝ) + 1 + 1)
    set a := Real.sqrt ((N : ℝ) + 1)
    set b := Real.sqrt (N : ℝ)
    set c := Real.sqrt ((N : ℝ) + 1 + 1)
    have h1 : 2 * (c - a) ≤ 1 / a := by
      rw [le_div_iff₀ ha]
      nlinarith [sq_nonneg (c - a)]
    have h2 : 1 / a ≤ 2 * (a - b) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (a - b)]
    constructor <;> linarith [ih.1, ih.2]

/-- If `√n a_n → L` then `(Σ_{n=1}^N a_n)/√N → 2L`. -/
theorem chCr_aux_cesaro_sqrt (a : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ ↦ Real.sqrt n * a n) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, a n) / Real.sqrt N) atTop (𝓝 (2 * L)) := by
  set g : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1) with hg
  set f : ℕ → ℝ := fun n ↦ a (n + 1) - L * g n with hf
  have hgpos : ∀ n, 0 < g n := fun n ↦ by simp only [hg]; positivity
  have hfo : f =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto fun n hn ↦ absurd hn (hgpos n).ne']
    have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub_const L
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    simp only [Function.comp_apply, hf, hg]
    push_cast
    field_simp
  have hG := chCr_aux_sum_inv_sqrt_bounds
  have hGtop : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, g n) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ (hG N).1) ?_
    refine Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_right _ (-1) ?_)
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hFG := (hfo.sum_range (fun n ↦ (hgpos n).le) hGtop).tendsto_div_nhds_zero
  have hGs : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g n) / Real.sqrt N) atTop (𝓝 2) := by
    have hlow : Tendsto (fun N : ℕ ↦ 2 - 2 / Real.sqrt N) atTop (𝓝 2) := by
      have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
      have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      rw [le_div_iff₀ hs]
      have := (hG N).1
      have e : (2 - 2 / Real.sqrt N) * Real.sqrt N = 2 * Real.sqrt N - 2 := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
      rw [div_le_iff₀ hs]
      exact (hG N).2
  have hlim := (hGs.const_mul L).add (hFG.mul hGs)
  rw [zero_mul, add_zero, mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hGpos : 0 < ∑ n ∈ Finset.range N, g n :=
    Finset.sum_pos (fun n _ ↦ hgpos n) (Finset.nonempty_range_iff.2 (by omega))
  rw [chP_aux_sum_Icc_eq]
  have e : ∑ n ∈ Finset.range N, a (n + 1) =
      L * ∑ n ∈ Finset.range N, g n + ∑ n ∈ Finset.range N, f n := by
    simp only [hf, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [e]
  field_simp

/-- `Z_L(K₁, 0) ≤ Z_L(K₂, 0) e^{3 L³ |K₁ - K₂|}`: there are `3 L³` bonds. -/
theorem chCr_aux_Z_le (L : ℕ) [NeZero L] (K₁ K₂ : ℝ) :
    Ising3D.exAH_Z L K₁ 0 ≤ Ising3D.exAH_Z L K₂ 0 * Real.exp (3 * (L : ℝ) ^ 3 * |K₁ - K₂|) := by
  unfold Ising3D.exAH_Z
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  set E := ∑ b : Ising3D.InfraSite L × Fin 3,
    Ising3D.spin S b.1 * Ising3D.spin S (b.1 + Ising3D.infraUnit L b.2)
  have hE : |E| ≤ 3 * (L : ℝ) ^ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul, Ising3D.abs_spin, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h1 : (K₁ - K₂) * E ≤ |K₁ - K₂| * |E| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |K₁ - K₂| * |E| ≤ |K₁ - K₂| * (3 * (L : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  nlinarith

/-- The finite-volume pressure at zero field is `3`-Lipschitz in the coupling. -/
theorem chCr_aux_finitePressure_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K₁ K₂ : ℝ) :
    finitePressure L K₁ 0 ≤ finitePressure L K₂ 0 + 3 * |K₁ - K₂| := by
  rw [finitePressure, finitePressure, ch_partitionFn_eq L hL, ch_partitionFn_eq L hL]
  have hZ1 := Ising3D.exAH_Z_pos L K₁ 0
  have hZ2 := Ising3D.exAH_Z_pos L K₂ 0
  have hlog := Real.log_le_log hZ1 (chCr_aux_Z_le L K₁ K₂)
  rw [Real.log_mul hZ2.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
  linarith

/-- The zero-field pressure is `3`-Lipschitz in the coupling `K = -¼ log y`. -/
theorem chCr_aux_pressure3D_le (y₁ y₂ : ℝ) (h1 : y₁ ∈ Set.Ioc (0 : ℝ) 1)
    (h2 : y₂ ∈ Set.Ioc (0 : ℝ) 1) :
    pressure3D y₁ 0 ≤ pressure3D y₂ 0 + 3 * |couplingOf y₁ - couplingOf y₂| := by
  refine le_of_tendsto_of_tendsto (zero_field_pressure.1 y₁ h1)
    ((zero_field_pressure.1 y₂ h2).add_const _) ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  exact chCr_aux_finitePressure_le (L + 1) (by omega) _ _

/-- `|ψ_3D(y₁, 0) - ψ_3D(y₂, 0)| ≤ 3 |K₁ - K₂|`. -/
theorem chCr_aux_pressure3D_abs (y₁ y₂ : ℝ) (h1 : y₁ ∈ Set.Ioc (0 : ℝ) 1)
    (h2 : y₂ ∈ Set.Ioc (0 : ℝ) 1) :
    |pressure3D y₁ 0 - pressure3D y₂ 0| ≤ 3 * |couplingOf y₁ - couplingOf y₂| := by
  have a := chCr_aux_pressure3D_le y₁ y₂ h1 h2
  have b := chCr_aux_pressure3D_le y₂ y₁ h2 h1
  rw [abs_sub_comm (couplingOf y₂)] at b
  rw [abs_le]
  constructor <;> linarith

/-- `X_N(1) = 1`. -/
theorem chCr_aux_critX_one (N : ℕ) : critX N 1 = 1 := by
  rw [critX, add_eq_left]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [moment, sub_self, zero_div, zero_pow (by have := (Finset.mem_Icc.1 hn).1; omega)]
  ring

/-- The equation (eq:critical-root) has a root in `(0, 1)` and the largest root `y_N` is one. -/
theorem chCr_aux_roots (N : ℕ) (hN : 1 ≤ N) :
    (critRoots N).Nonempty ∧ critY N ∈ critRoots N := by
  have hc := Ising3D.criticalCoupling_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set v : ℝ := ((N : ℝ) + 1) * 4 ^ (4 * N) with hv
  set F : ℝ → ℝ := fun y ↦ (aeval y (critXPoly N)) ^ 4 with hF
  have hFc : Continuous F := (Polynomial.continuous_aeval (critXPoly N)).pow 4
  have h44 : ((4 : ℝ) ^ N) ^ 4 = 4 ^ (4 * N) := by rw [← pow_mul, mul_comm]
  have hF1 : F 1 < v := by
    simp only [hF, hv, chCr_aux_aeval_critXPoly, chCr_aux_critX_one, mul_one, h44]
    have : (0 : ℝ) < 4 ^ (4 * N) := by positivity
    nlinarith
  set y₀ := Real.exp (-4 * (4 * Ising3D.criticalCoupling)) with hy₀
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hy₀1 : y₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hFy₀ : v < F y₀ := by
    have hm := Ising3D.spontaneousMagnetization_sq_ge
      (le_of_lt (by linarith : Ising3D.criticalCoupling < 4 * Ising3D.criticalCoupling))
    have hm' : 1 - Ising3D.criticalCoupling / (4 * Ising3D.criticalCoupling) = 3 / 4 := by
      field_simp
      ring
    rw [hm'] at hm
    have hmsp := (chCr_aux_finite_moment_mag y₀ hy₀0 hy₀1.le N hN)
    have hle := hmsp.1.trans hmsp.2
    rw [chCr_aux_spontaneousMag_eq y₀ hy₀0 hy₀1.le, hy₀, chCr_aux_couplingOf_exp, ← hy₀] at hle
    have hs0 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    rw [le_div_iff₀ hs0] at hle
    have hM0 := Ising3D.spontaneousMagnetization_nonneg (4 * Ising3D.criticalCoupling)
    set M := Ising3D.spontaneousMagnetization (4 * Ising3D.criticalCoupling)
    set X := critX N y₀
    have hX : M * Real.sqrt ((N : ℝ) + 1) ≤ X := hle
    have hMs : 0 ≤ M * Real.sqrt ((N : ℝ) + 1) := by positivity
    have hX2 : (M * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hMs hX 2
    have hX4 : ((M * Real.sqrt ((N : ℝ) + 1)) ^ 2) ^ 2 ≤ (X ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX2 2
    have hlow : ((M * Real.sqrt ((N : ℝ) + 1)) ^ 2) ^ 2 = (M ^ 2) ^ 2 * ((N : ℝ) + 1) ^ 2 := by
      rw [mul_pow, hs2]
      ring
    have hM4 : 9 / 16 ≤ (M ^ 2) ^ 2 := by nlinarith
    have hXv : (N : ℝ) + 1 < X ^ 4 := by nlinarith
    simp only [hF, hv, chCr_aux_aeval_critXPoly, mul_pow, h44]
    have : (0 : ℝ) < 4 ^ (4 * N) := by positivity
    nlinarith
  obtain ⟨y, hyI, hyF⟩ := intermediate_value_Icc' hy₀1.le hFc.continuousOn ⟨hF1.le, hFy₀.le⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact absurd hyF hF1.ne
  have hroot : y ∈ critRoots N :=
    ⟨⟨hy₀0.trans_le hyI.1, lt_of_le_of_ne hyI.2 hy1⟩, hyF⟩
  have hne : (critRoots N).Nonempty := ⟨y, hroot⟩
  refine ⟨hne, hne.csSup_mem ?_⟩
  set P : ℝ[X] := (critXPoly N).map (algebraMap ℚ ℝ) ^ 4 - C v with hP
  have hPe : ∀ x : ℝ, P.eval x = F x - v := fun x ↦ by
    simp only [hP, hF, eval_sub, eval_pow, eval_C, eval_map, aeval_def]
  have hP0 : P ≠ 0 := by
    intro h0
    have := hPe 1
    rw [h0, eval_zero] at this
    linarith
  refine (Polynomial.finite_setOfPred_isRoot hP0).subset fun x hx ↦ ?_
  change P.IsRoot x
  rw [IsRoot, hPe]
  exact sub_eq_zero.2 hx.2

/-- At the largest root: `0 < y_N < 1`, `K_N > 0`, `X_N(y_N)⁴ = N + 1` and
`m_sp(y_N)² ≤ (N + 1)^{-1/2}`. -/
theorem chCr_aux_root_facts (N : ℕ) (hN : 1 ≤ N) :
    critY N ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < critK N ∧ critX N (critY N) ^ 4 = (N : ℝ) + 1 ∧
      spontaneousMag (critY N) ^ 2 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨-, ⟨⟨hy0, hy1⟩, heq⟩⟩ := chCr_aux_roots N hN
  have h44 : ((4 : ℝ) ^ N) ^ 4 = 4 ^ (4 * N) := by rw [← pow_mul, mul_comm]
  rw [chCr_aux_aeval_critXPoly, mul_pow, h44, mul_comm ((N : ℝ) + 1)] at heq
  have hX4 : critX N (critY N) ^ 4 = (N : ℝ) + 1 :=
    mul_left_cancel₀ (by positivity : (4 : ℝ) ^ (4 * N) ≠ 0) heq
  have hK : 0 < critK N := by
    rw [critK, couplingOf]
    have := Real.log_neg hy0 hy1
    linarith
  refine ⟨⟨hy0, hy1⟩, hK, hX4, ?_⟩
  have hb := chCr_aux_finite_moment_mag (critY N) hy0 hy1.le N hN
  have hm0 : 0 ≤ spontaneousMag (critY N) := by
    rw [chCr_aux_spontaneousMag_eq _ hy0 hy1.le]
    exact Ising3D.spontaneousMagnetization_nonneg _
  have hX1 := chCr_aux_one_le_critX N (critY N) hy0 hy1.le
  have hs0 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
  set s := Real.sqrt ((N : ℝ) + 1)
  set X := critX N (critY N)
  set m := spontaneousMag (critY N)
  have hle : m * s ≤ X := (le_div_iff₀ hs0).1 (hb.1.trans hb.2)
  have hXs : X ^ 2 = s := by
    have h1 : (X ^ 2) ^ 2 = s ^ 2 := by rw [← pow_mul, hs2]; exact hX4
    exact (pow_left_inj₀ (by positivity) hs0.le (by norm_num)).1 h1
  have h2 : (m * s) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  rw [hXs, mul_pow] at h2
  rw [le_div_iff₀ hs0]
  nlinarith

/-- (eq:coupling-bound) `K_N √(1 - (N + 1)^{-1/2}) ≤ K_c`. -/
theorem chCr_aux_coupling_bound (N : ℕ) (hN : 1 ≤ N) :
    critK N * Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ Ising3D.criticalCoupling := by
  obtain ⟨⟨hy0, hy1⟩, hK, -, hm⟩ := chCr_aux_root_facts N hN
  have hc := Ising3D.criticalCoupling_pos
  have hs1 : Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ 1 :=
    Real.sqrt_le_one.2 (by
      have : 0 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
      linarith)
  rcases le_or_gt (critK N) Ising3D.criticalCoupling with hle | hlt
  · nlinarith [Real.sqrt_nonneg (1 - 1 / Real.sqrt ((N : ℝ) + 1))]
  · have hmf := Ising3D.chCr_aux_mf_sharp hlt.le
    rw [chCr_aux_spontaneousMag_eq _ hy0 hy1.le] at hm
    change 1 - (Ising3D.criticalCoupling / critK N) ^ 2 ≤
      Ising3D.spontaneousMagnetization (couplingOf (critY N)) ^ 2 at hmf
    have h1 : 1 - 1 / Real.sqrt ((N : ℝ) + 1) ≤ (Ising3D.criticalCoupling / critK N) ^ 2 := by
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (div_nonneg hc.le hK.le), le_div_iff₀ hK] at h2
    linarith

/-- The weaker bound from `1 - β_c/β ≤ M(β)²`: `K_N (1 - (N + 1)^{-1/2}) ≤ K_c`. -/
theorem chCr_aux_coupling_bound_weak (N : ℕ) (hN : 1 ≤ N) :
    critK N * (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ Ising3D.criticalCoupling := by
  obtain ⟨⟨hy0, hy1⟩, hK, -, hm⟩ := chCr_aux_root_facts N hN
  have hc := Ising3D.criticalCoupling_pos
  have hu : 0 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
  rcases le_or_gt (critK N) Ising3D.criticalCoupling with hle | hlt
  · nlinarith
  · have hmf := Ising3D.spontaneousMagnetization_sq_ge hlt.le
    rw [chCr_aux_spontaneousMag_eq _ hy0 hy1.le] at hm
    change 1 - Ising3D.criticalCoupling / critK N ≤
      Ising3D.spontaneousMagnetization (couplingOf (critY N)) ^ 2 at hmf
    have h1 : 1 - 1 / Real.sqrt ((N : ℝ) + 1) ≤ Ising3D.criticalCoupling / critK N := by
      linarith
    rw [le_div_iff₀ hK] at h1
    linarith

/-- `(N + 1)^{-1/2} → 0`. -/
theorem chCr_aux_inv_sqrt_tendsto (c : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) + c)) atTop (𝓝 0) := by
  have h := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  refine h.inv_tendsto_atTop.congr fun N ↦ ?_
  simp

/-- **`K_N → K_c`.** -/
theorem chCr_aux_critK_tendsto : Tendsto critK atTop (𝓝 Ising3D.criticalCoupling) := by
  have hc := Ising3D.criticalCoupling_pos
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact ha0.trans (chCr_aux_root_facts N hN).2.1
    have hsa := Ising3D.summable_twoPoint_of_lt_criticalCoupling ha0 ha
    set C := Ising3D.susceptibility a
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (C ^ 4)] with N hN hNC
    obtain ⟨⟨hy0, hy1⟩, -, hX4, -⟩ := chCr_aux_root_facts N hN
    by_contra hle'
    have hle := not_lt.1 hle'
    have hK0 := chCr_aux_couplingOf_nonneg _ hy0 hy1.le
    have hlt : couplingOf (critY N) < Ising3D.criticalCoupling := hle.trans_lt ha
    have hX := chCr_aux_critX_le_susceptibility N (critY N) hy0 hy1.le
      (Ising3D.summable_twoPoint_of_lt_criticalCoupling hK0 hlt)
    have hχ := Ising3D.susceptibility_mono hK0 hle hsa
    have hX1 := chCr_aux_one_le_critX N (critY N) hy0 hy1.le
    have h4 : critX N (critY N) ^ 4 ≤ C ^ 4 :=
      pow_le_pow_left₀ (by linarith) (hX.trans hχ) 4
    linarith
  · have hu := chCr_aux_inv_sqrt_tendsto 1
    have hv : Tendsto (fun N : ℕ ↦ Ising3D.criticalCoupling / (1 - 1 / Real.sqrt ((N : ℝ) + 1)))
        atTop (𝓝 (Ising3D.criticalCoupling / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hu) (by norm_num)
    rw [sub_zero, div_one] at hv
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hv).2 b hb] with N hN hNb
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs : 1 < Real.sqrt ((N : ℝ) + 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hpos : 0 < 1 - 1 / Real.sqrt ((N : ℝ) + 1) := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hs
    have := chCr_aux_coupling_bound_weak N hN
    rw [← le_div_iff₀ hpos] at this
    exact this.trans_lt hNb

/-- Second differences of `Q(τ) = a p(τ) + b p(2τ) + c τ²`: if `Q'' ≥ 0` on `(d, 3d)` then
`0 ≤ a Δ_d p + b Δ_{2d} p + 2 c d²`, `Δ_d p = p(d) - 2p(2d) + p(3d)`. -/
theorem chCr_aux_comb (p p' f : ℝ → ℝ) (ε d a b c : ℝ) (hd : 0 < d) (h6 : 6 * d < ε)
    (hp : ∀ τ ∈ Set.Ioo 0 ε, HasDerivAt p (p' τ) τ)
    (hp' : ∀ τ ∈ Set.Ioo 0 ε, HasDerivAt p' (f τ) τ)
    (hf : ∀ τ ∈ Set.Ioo d (3 * d), 0 ≤ a * f τ + 4 * b * f (2 * τ) + 2 * c) :
    0 ≤ a * (p d - 2 * p (2 * d) + p (3 * d)) + b * (p (2 * d) - 2 * p (4 * d) + p (6 * d)) +
      2 * c * d ^ 2 := by
  have hmem : ∀ τ ∈ Set.Icc d (3 * d), τ ∈ Set.Ioo 0 ε ∧ 2 * τ ∈ Set.Ioo 0 ε := fun τ hτ ↦
    ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  have hQ : ∀ τ ∈ Set.Icc d (3 * d), HasDerivAt (fun x ↦ a * p x + b * p (2 * x) + c * x ^ 2)
      (a * p' τ + b * (p' (2 * τ) * 2) + c * (2 * τ)) τ := by
    intro τ hτ
    have h2 := (hp (2 * τ) (hmem τ hτ).2).comp τ ((hasDerivAt_id τ).const_mul 2)
    simp only [mul_one] at h2
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    exact (((hp τ (hmem τ hτ).1).const_mul a).add (h2.const_mul b)).add (hsq.const_mul c)
  have hQ' : ∀ τ ∈ Set.Icc d (3 * d), HasDerivAt
      (fun x ↦ a * p' x + b * (p' (2 * x) * 2) + c * (2 * x))
      (a * f τ + b * (f (2 * τ) * 2 * 2) + c * 2) τ := by
    intro τ hτ
    have h2 := (hp' (2 * τ) (hmem τ hτ).2).comp τ ((hasDerivAt_id τ).const_mul 2)
    simp only [mul_one] at h2
    have hl : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    exact (((hp' τ (hmem τ hτ).1).const_mul a).add ((h2.mul_const 2).const_mul b)).add
      (hl.const_mul c)
  have hconv : ConvexOn ℝ (Set.Icc d (3 * d)) (fun x ↦ a * p x + b * p (2 * x) + c * x ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun x ↦ a * p' x + b * (p' (2 * x) * 2) + c * (2 * x))
      (f'' := fun x ↦ a * f x + b * (f (2 * x) * 2 * 2) + c * 2)
      (fun τ hτ ↦ (hQ τ hτ).continuousAt.continuousWithinAt) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      (fun τ hτ ↦ ?_)
    · rw [interior_Icc] at hτ
      exact (hQ τ (Set.Ioo_subset_Icc_self hτ)).hasDerivWithinAt
    · rw [interior_Icc] at hτ
      exact (hQ' τ (Set.Ioo_subset_Icc_self hτ)).hasDerivWithinAt
    · rw [interior_Icc] at hτ
      have := hf τ hτ
      linarith
  have key := hconv.2 (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at key
  have e1 : 1 / 2 * d + 1 / 2 * (3 * d) = 2 * d := by ring
  have e2 : 2 * (2 * d) = 4 * d := by ring
  have e3 : 2 * (3 * d) = 6 * d := by ring
  rw [e1, e2, e3] at key
  nlinarith

/-- Positivity of the second difference when `p'' ≥ κ > 0` on `(d, 3d)`. -/
theorem chCr_aux_sd_pos (p p' f : ℝ → ℝ) (ε d κ : ℝ) (hd : 0 < d) (h6 : 6 * d < ε) (hκ : 0 < κ)
    (hp : ∀ τ ∈ Set.Ioo 0 ε, HasDerivAt p (p' τ) τ)
    (hp' : ∀ τ ∈ Set.Ioo 0 ε, HasDerivAt p' (f τ) τ)
    (hf : ∀ τ ∈ Set.Ioo d (3 * d), κ ≤ f τ) : 0 < secondDiff p d := by
  have h := chCr_aux_comb p p' f ε d 1 0 (-(κ / 2)) hd h6 hp hp' fun τ hτ ↦ by
    have := hf τ hτ
    linarith
  have hd2 : 0 < κ * d ^ 2 := by positivity
  rw [secondDiff]
  exact div_pos (by linarith) (by positivity)

/-- Comparison of the second differences at steps `d` and `2d` when `p'' = (1 ± δ) g` and
`g(τ) = 2^α g(2τ)`. -/
theorem chCr_aux_sd_bounds (p p' f g : ℝ → ℝ) (τ₀ δ α : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp : ∀ τ ∈ Set.Ioo 0 τ₀, HasDerivAt p (p' τ) τ)
    (hp' : ∀ τ ∈ Set.Ioo 0 τ₀, HasDerivAt p' (f τ) τ)
    (hg0 : ∀ τ : ℝ, 0 < τ → 0 < g τ) (hg2 : ∀ τ : ℝ, 0 < τ → g τ = 2 ^ α * g (2 * τ))
    (hgm : ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → g τ₂ ≤ g τ₁)
    (hfg : ∀ τ ∈ Set.Ioo 0 τ₀, (1 - δ) * g τ ≤ f τ ∧ f τ ≤ (1 + δ) * g τ)
    (d : ℝ) (hd : 0 < d) (h12 : 12 * d < τ₀) :
    0 < secondDiff p d ∧ 0 < secondDiff p (2 * d) ∧
      2 ^ α * ((1 - δ) / (1 + δ)) * secondDiff p (2 * d) ≤ secondDiff p d ∧
      secondDiff p d ≤ 2 ^ α * ((1 + δ) / (1 - δ)) * secondDiff p (2 * d) := by
  have hpos : ∀ d' : ℝ, 0 < d' → 6 * d' < τ₀ → 0 < secondDiff p d' := by
    intro d' hd' h6
    refine chCr_aux_sd_pos p p' f τ₀ d' ((1 - δ) * g (3 * d')) hd' h6
      (mul_pos (by linarith) (hg0 _ (by linarith))) hp hp' fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hd'.trans hτ.1
    exact (mul_le_mul_of_nonneg_left (hgm τ (3 * d') hτ0 hτ.2.le) (by linarith)).trans
      (hfg τ ⟨hτ0, by linarith [hτ.2]⟩).1
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  have hmem : ∀ τ ∈ Set.Ioo d (3 * d), τ ∈ Set.Ioo 0 τ₀ ∧ 2 * τ ∈ Set.Ioo 0 τ₀ ∧ 0 < τ :=
    fun τ hτ ↦ ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by linarith [hτ.1]⟩
  have hS2 : secondDiff p (2 * d) = (p (2 * d) - 2 * p (4 * d) + p (6 * d)) / (4 * d ^ 2) := by
    rw [secondDiff, show 2 * (2 * d) = 4 * d by ring, show 3 * (2 * d) = 6 * d by ring,
      show (2 * d) ^ 2 = 4 * d ^ 2 by ring]
  have hd2 : 0 < d ^ 2 := by positivity
  refine ⟨hpos d hd (by linarith), hpos (2 * d) (by linarith) (by linarith), ?_, ?_⟩
  · have h := chCr_aux_comb p p' f τ₀ d 1 (-(2 ^ α * ((1 - δ) / (1 + δ)) / 4)) 0 hd
      (by linarith) hp hp' fun τ hτ ↦ by
        obtain ⟨h1, h2, hτ0⟩ := hmem τ hτ
        have a1 := (hfg τ h1).1
        have a2 := (hfg (2 * τ) h2).2
        rw [hg2 τ hτ0] at a1
        have hg := hg0 (2 * τ) (by linarith)
        have e : (1 - δ) / (1 + δ) * f (2 * τ) ≤ (1 - δ) * g (2 * τ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith
    rw [hS2, secondDiff, mul_div_assoc', div_le_div_iff₀ (by positivity) hd2]
    have h' : 2 ^ α * ((1 - δ) / (1 + δ)) / 4 * (p (2 * d) - 2 * p (4 * d) + p (6 * d)) ≤
        p d - 2 * p (2 * d) + p (3 * d) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)]
  · have h := chCr_aux_comb p p' f τ₀ d (-1) (2 ^ α * ((1 + δ) / (1 - δ)) / 4) 0 hd
      (by linarith) hp hp' fun τ hτ ↦ by
        obtain ⟨h1, h2, hτ0⟩ := hmem τ hτ
        have a1 := (hfg τ h1).2
        have a2 := (hfg (2 * τ) h2).1
        rw [hg2 τ hτ0] at a1
        have hg := hg0 (2 * τ) (by linarith)
        have e : (1 + δ) * g (2 * τ) ≤ (1 + δ) / (1 - δ) * f (2 * τ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          nlinarith
        nlinarith
    rw [hS2, secondDiff, mul_div_assoc', div_le_div_iff₀ hd2 (by positivity)]
    have h' : p d - 2 * p (2 * d) + p (3 * d) ≤
        2 ^ α * ((1 + δ) / (1 - δ)) / 4 * (p (2 * d) - 2 * p (4 * d) + p (6 * d)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 4 * d ^ 2)]

/-- `p ∈ C²` on `(0, ε)`: first and second derivatives. -/
theorem chCr_aux_heat_C2 (ε : ℝ) (hC2 : ContDiffOn ℝ 2 heatP (Set.Ioo 0 ε)) :
    (∀ τ ∈ Set.Ioo 0 ε, HasDerivAt heatP (deriv heatP τ) τ) ∧
      ∀ τ ∈ Set.Ioo 0 ε, HasDerivAt (deriv heatP) (deriv (deriv heatP) τ) τ := by
  have h1 : ContDiffOn ℝ 1 (deriv heatP) (Set.Ioo 0 ε) :=
    hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · exact ((hC2.differentiableOn (by norm_num)) τ hτ).differentiableAt
      (isOpen_Ioo.mem_nhds hτ) |>.hasDerivAt
  · exact ((h1.differentiableOn one_ne_zero) τ hτ).differentiableAt
      (isOpen_Ioo.mem_nhds hτ) |>.hasDerivAt

/-- From `(1 - τ)² p''(τ) ~ A τ^{-α}`: `p''(τ) ~ A τ^{-α}` as `τ ↓ 0`. -/
theorem chCr_aux_heat_equiv (A α : ℝ)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    Asymptotics.IsEquivalent (𝓝[>] 0) (deriv (deriv heatP)) (fun τ : ℝ ↦ A * τ ^ (-α)) := by
  have ht : Tendsto (fun τ : ℝ ↦ (1 - τ) ^ 2) (𝓝 0) (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2
  rw [sub_zero, one_pow] at ht
  have hw := (ht.inv₀ one_ne_zero).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [inv_one] at hw
  have hw' := (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).2 hw
  refine ((hsing.mul hw').congr_left ?_).congr_right ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with τ hτ
    have : 1 - τ ≠ 0 := (sub_pos.2 hτ.2).ne'
    simp only [Pi.mul_apply]
    field_simp
  · exact Eventually.of_forall fun τ ↦ by simp

/-- Local two-sided bounds `(1 - δ) A τ^{-α} ≤ p''(τ) ≤ (1 + δ) A τ^{-α}` on some `(0, τ₀)`,
`τ₀ ≤ ε`. -/
theorem chCr_aux_heat_local (ε A α δ : ℝ) (hε : 0 < ε) (hA : 0 < A) (hδ : 0 < δ)
    (h : Asymptotics.IsEquivalent (𝓝[>] 0) (deriv (deriv heatP)) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ ε ∧ ∀ τ ∈ Set.Ioo 0 τ₀,
      (1 - δ) * (A * τ ^ (-α)) ≤ deriv (deriv heatP) τ ∧
        deriv (deriv heatP) τ ≤ (1 + δ) * (A * τ ^ (-α)) := by
  have hb := h.isLittleO.bound hδ
  obtain ⟨τ₁, hτ₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (by norm_num : (0 : ℝ) < 1)).1 hb
  refine ⟨min τ₁ ε, lt_min hτ₁ hε, min_le_right _ _, fun τ hτ ↦ ?_⟩
  have hτ' := hsub ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs] at hτ'
  have hg : 0 < A * τ ^ (-α) := mul_pos hA (Real.rpow_pos_of_pos hτ.1 _)
  rw [abs_of_pos hg, abs_le] at hτ'
  constructor <;> nlinarith [hτ'.1, hτ'.2]

/-- The ratio of second differences of `p` at steps `d` and `2d` tends to `2^α`. -/
theorem chCr_aux_heat_ratio (ε A α : ℝ) (hε : 0 < ε) (hA : 0 < A) (hα : 0 < α)
    (hC2 : ContDiffOn ℝ 2 heatP (Set.Ioo 0 ε))
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    (∀ᶠ d in 𝓝[>] 0, 0 < secondDiff heatP d ∧ 0 < secondDiff heatP (2 * d)) ∧
      Tendsto (fun d : ℝ ↦ secondDiff heatP d / secondDiff heatP (2 * d)) (𝓝[>] 0)
        (𝓝 (2 ^ α)) := by
  obtain ⟨hp, hp'⟩ := chCr_aux_heat_C2 ε hC2
  have heq := chCr_aux_heat_equiv A α hsing
  have hg0 : ∀ τ : ℝ, 0 < τ → 0 < A * τ ^ (-α) := fun τ hτ ↦
    mul_pos hA (Real.rpow_pos_of_pos hτ _)
  have hg2 : ∀ τ : ℝ, 0 < τ → A * τ ^ (-α) = 2 ^ α * (A * (2 * τ) ^ (-α)) := by
    intro τ hτ
    rw [Real.mul_rpow (by norm_num) hτ.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
    field_simp
  have hgm : ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → A * τ₂ ^ (-α) ≤ A * τ₁ ^ (-α) := by
    intro τ₁ τ₂ h1 h12
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1 h12 (by linarith)) hA.le
  have hbnd : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ d in 𝓝[>] 0,
      (0 < secondDiff heatP d ∧ 0 < secondDiff heatP (2 * d)) ∧
        2 ^ α * ((1 - δ) / (1 + δ)) * secondDiff heatP (2 * d) ≤ secondDiff heatP d ∧
        secondDiff heatP d ≤ 2 ^ α * ((1 + δ) / (1 - δ)) * secondDiff heatP (2 * d) := by
    intro δ hδ0 hδ1
    obtain ⟨τ₀, hτ₀, hτε, hloc⟩ := chCr_aux_heat_local ε A α δ hε hA hδ0 heq
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < τ₀ / 12)] with d hd
    have hsub : ∀ τ ∈ Set.Ioo 0 τ₀, τ ∈ Set.Ioo 0 ε := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_le hτε⟩
    obtain ⟨h1, h2, h3, h4⟩ := chCr_aux_sd_bounds heatP (deriv heatP) (deriv (deriv heatP))
      (fun τ ↦ A * τ ^ (-α)) τ₀ δ α hδ0 hδ1 (fun τ hτ ↦ hp τ (hsub τ hτ))
      (fun τ hτ ↦ hp' τ (hsub τ hτ)) hg0 hg2 hgm hloc d hd.1 (by linarith [hd.2])
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨(hbnd (1 / 2) (by norm_num) (by norm_num)).mono fun d h ↦ h.1, ?_⟩
  have hcont : ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (fun δ : ℝ ↦ 2 ^ α * ((1 + s * δ) / (1 - s * δ)))
      (𝓝[>] 0) (𝓝 (2 ^ α)) := by
    intro s _
    have h1 : Tendsto (fun δ : ℝ ↦ 1 + s * δ) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s)
    have h2 : Tendsto (fun δ : ℝ ↦ 1 - s * δ) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s)
    have h3 := ((h1.div h2 one_ne_zero).const_mul ((2 : ℝ) ^ α)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h3
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδa, hδ⟩ := (((hcont (-1) (Or.inr rfl)).eventually (lt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    filter_upwards [hbnd δ hδ.1 hδ.2] with d hd
    rw [lt_div_iff₀ hd.1.2]
    have e : 2 ^ α * ((1 + -1 * δ) / (1 - -1 * δ)) = 2 ^ α * ((1 - δ) / (1 + δ)) := by ring_nf
    rw [e] at hδa
    nlinarith [hd.2.1, hd.1.2]
  · obtain ⟨δ, hδb, hδ⟩ := (((hcont 1 (Or.inl rfl)).eventually (gt_mem_nhds hb)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    filter_upwards [hbnd δ hδ.1 hδ.2] with d hd
    rw [div_lt_iff₀ hd.1.2]
    have e : 2 ^ α * ((1 + 1 * δ) / (1 - 1 * δ)) = 2 ^ α * ((1 + δ) / (1 - δ)) := by ring_nf
    rw [e] at hδb
    nlinarith [hd.2.2, hd.1.2]

/-- At the points `τ = d, 2d, 3d` the error splits as `p_N(τ) - p(τ) = e + f` with
`0 ≤ e ≤ 1/√N` (eq:error) and `|f| ≤ 3 |K_N - K_c|` (the pressure is `3`-Lipschitz in `K`). -/
theorem chCr_aux_heat_split (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 ≤ heatPN N τ - pressure3D (critY N ^ (1 - τ)) 0 ∧
      heatPN N τ - pressure3D (critY N ^ (1 - τ)) 0 ≤ 1 / Real.sqrt N ∧
      |pressure3D (critY N ^ (1 - τ)) 0 - heatP τ| ≤ 3 * |critK N - critCoupling| := by
  obtain ⟨⟨hy0, hy1⟩, -, -, -⟩ := chCr_aux_root_facts N hN
  have hc : 0 < critCoupling := chCr_aux_critCoupling_eq ▸ Ising3D.criticalCoupling_pos
  have hy'0 : 0 < critY N ^ (1 - τ) := Real.rpow_pos_of_pos hy0 _
  have hy'1 : critY N ^ (1 - τ) ≤ 1 := Real.rpow_le_one hy0.le hy1.le (by linarith)
  obtain ⟨e1, e2⟩ := zero_field_pressure.2.2.2.2 N hN _ ⟨hy'0, hy'1⟩
  refine ⟨e1, e2, ?_⟩
  have hy''1 : Real.exp (-4 * critCoupling * (1 - τ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have h := chCr_aux_pressure3D_abs _ _ ⟨hy'0, hy'1⟩ ⟨Real.exp_pos _, hy''1⟩
  have hc1 : couplingOf (critY N ^ (1 - τ)) = (1 - τ) * critK N := by
    rw [couplingOf, Real.log_rpow hy0, critK, couplingOf]
    ring
  have hc2 : couplingOf (Real.exp (-4 * critCoupling * (1 - τ))) = critCoupling * (1 - τ) := by
    rw [couplingOf, Real.log_exp]
    ring
  rw [hc1, hc2, show (1 - τ) * critK N - critCoupling * (1 - τ) =
    (1 - τ) * (critK N - critCoupling) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 1 - τ by linarith)] at h
  rw [heatP]
  refine h.trans ?_
  have := abs_nonneg (critK N - critCoupling)
  nlinarith

/-- The error bound of section 8.2 (the content of C67). -/
theorem chCr_aux_heat_difference_error (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd0 : 0 < d)
    (hd : d < 1 / 3) :
    |secondDiff (heatPN N) d - secondDiff heatP d| ≤
      (2 / Real.sqrt N + 12 * |critK N - critCoupling|) / d ^ 2 := by
  obtain ⟨a1, b1, c1⟩ := chCr_aux_heat_split N hN d hd0 (by linarith)
  obtain ⟨a2, b2, c2⟩ := chCr_aux_heat_split N hN (2 * d) (by linarith) (by linarith)
  obtain ⟨a3, b3, c3⟩ := chCr_aux_heat_split N hN (3 * d) (by linarith) (by linarith)
  rw [abs_le] at c1 c2 c3
  rw [secondDiff, secondDiff, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < d ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 : 2 / Real.sqrt N = 2 * (1 / Real.sqrt N) := by ring
  rw [abs_le, h2]
  constructor <;> linarith

/-- For fixed `0 < d < 1/3`: `H_N(d) → H(d)` as `N → ∞`. -/
theorem chCr_aux_heatPN_tendsto (d : ℝ) (hd0 : 0 < d) (hd : d < 1 / 3) :
    Tendsto (fun N : ℕ ↦ secondDiff (heatPN N) d) atTop (𝓝 (secondDiff heatP d)) := by
  have hK : Tendsto (fun N : ℕ ↦ |critK N - critCoupling|) atTop (𝓝 0) := by
    have := (chCr_aux_critK_tendsto.sub_const Ising3D.criticalCoupling).abs
    rwa [sub_self, abs_zero, ← chCr_aux_critCoupling_eq] at this
  have hs : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := ((hs.add (hK.const_mul 12)).div_const (d ^ 2))
  rw [mul_zero, add_zero, zero_div] at hb
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact chCr_aux_heat_difference_error N hN d hd0 hd

/-- `min_{n ≤ N}` bound: the `n`-th term of `critTBound` is at least `1/K_c` and positive. -/
theorem chCr_aux_T_facts (n : ℕ) :
    0 < critK (n + 1) * Real.sqrt (1 - 1 / Real.sqrt ((n : ℝ) + 2)) ∧
      critK (n + 1) * Real.sqrt (1 - 1 / Real.sqrt ((n : ℝ) + 2)) ≤ Ising3D.criticalCoupling := by
  have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have h := chCr_aux_coupling_bound (n + 1) (by omega)
  rw [e] at h
  refine ⟨mul_pos (chCr_aux_root_facts (n + 1) (by omega)).2.1 (Real.sqrt_pos.2 ?_), h⟩
  have hs : 1 < Real.sqrt ((n : ℝ) + 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [sub_pos, div_lt_one (by linarith)]
  exact hs

/-- **C65 (Theorem `thm:critical-temperature`, upper bounds on the critical
temperature).** `4^N X_N ∈ ℤ[y]`; `K_c` is positive and finite (the ordered phase is not empty);
for every `N ≥ 1` the equation (eq:critical-root) has a root in `(0, 1)` and a largest one `y_N`;
(eq:coupling-bound) `K_N √(1 - (N + 1)^{-1/2}) ≤ K_c`; and (eq:critical-limit) `K_N → K_c` and
`min_{n ≤ N} 1/(K_n √(1 - (n + 1)^{-1/2}))` decreases to `k_B T_c/J = 1/K_c`. -/
theorem critical_temperature_bounds :
    (∀ N k : ℕ, ∃ z : ℤ, (critXPoly N).coeff k = z) ∧
    (∀ (N : ℕ) (y : ℝ), aeval y (critXPoly N) = 4 ^ N * critX N y) ∧
    (0 < critCoupling ∧ ∃ K : ℝ, 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))) ∧
    (∀ N : ℕ, 1 ≤ N → (critRoots N).Nonempty ∧ critY N ∈ critRoots N) ∧
    (∀ N : ℕ, 1 ≤ N →
      critK N * Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ critCoupling) ∧
    Tendsto critK atTop (𝓝 critCoupling) ∧
    (∀ N : ℕ, 1 ≤ N → 1 / critCoupling ≤ critTBound N ∧ critTBound (N + 1) ≤ critTBound N) ∧
    Tendsto critTBound atTop (𝓝 (1 / critCoupling)) := by
  have hc := Ising3D.criticalCoupling_pos
  have hbdd : ∀ M : ℕ, BddBelow (Set.range fun n : Fin M ↦
      1 / (critK ((n : ℕ) + 1) * Real.sqrt (1 - 1 / Real.sqrt (((n : ℕ) : ℝ) + 2)))) :=
    fun M ↦ (Set.finite_range _).bddBelow
  have hT : ∀ n : ℕ, 1 / Ising3D.criticalCoupling ≤
      1 / (critK (n + 1) * Real.sqrt (1 - 1 / Real.sqrt ((n : ℝ) + 2))) := fun n ↦
    one_div_le_one_div_of_le (chCr_aux_T_facts n).1 (chCr_aux_T_facts n).2
  rw [chCr_aux_critCoupling_eq]
  refine ⟨fun N k ↦ ⟨_, by rw [chCr_aux_critXPoly_eq_map, coeff_map, eq_intCast]⟩,
    chCr_aux_aeval_critXPoly, ⟨hc, 2 * Ising3D.criticalCoupling, by linarith, ?_⟩,
    chCr_aux_roots, chCr_aux_coupling_bound, chCr_aux_critK_tendsto, fun N hN ↦ ?_, ?_⟩
  · rw [chCr_aux_spontaneousMag_eq _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)),
      chCr_aux_couplingOf_exp]
    exact Ising3D.spontaneousMagnetization_pos_of_criticalCoupling_lt (by linarith)
  · have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    refine ⟨le_ciInf fun n ↦ hT n, le_ciInf fun n ↦ ?_⟩
    exact (ciInf_le (hbdd (N + 1)) n.castSucc).trans_eq (by simp)
  · have hlast : ∀ N : ℕ, critTBound (N + 1) ≤
        1 / (critK (N + 1) * Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 2))) := fun N ↦
      (ciInf_le (hbdd (N + 1)) (Fin.last N)).trans_eq (by simp)
    have hlow : ∀ N : ℕ, 1 / Ising3D.criticalCoupling ≤ critTBound (N + 1) := fun N ↦
      le_ciInf fun n ↦ hT n
    have h1 : Tendsto (fun N : ℕ ↦ 1 - 1 / Real.sqrt ((N : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (chCr_aux_inv_sqrt_tendsto 2)
    have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 2))) atTop (𝓝 1) := by
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      rw [sub_zero, Real.sqrt_one] at h2
      exact h2
    have hm := (chCr_aux_critK_tendsto.comp (tendsto_add_atTop_nat 1)).mul hs
    rw [mul_one] at hm
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div hm hc.ne'
    rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hlast

/-- **C66 (section 8.1, the two growth regimes of `X_N` and eq:finite-moment-magnetization).**
For `K < K_c` the partial sums `X_N(y)` are bounded; for `K > K_c`,
`X_N(y)/√N → 2 m_sp(y)/√π`; and for `0 < y ≤ 1`, `N ≥ 1`, with `tanh h_N = 1/√(N + 1)`,
`m_sp(y) ≤ m(y, h_N) ≤ X_N(y)/√(N + 1)`. -/
theorem critical_polynomial_growth :
    (∀ y : ℝ, 0 < y → y ≤ 1 → couplingOf y < critCoupling →
      ∃ M : ℝ, ∀ N : ℕ, critX N y ≤ M) ∧
    (∀ y : ℝ, 0 < y → y < 1 → critCoupling < couplingOf y →
      Tendsto (fun N : ℕ ↦ critX N y / Real.sqrt N) atTop
        (𝓝 (2 * spontaneousMag y / Real.sqrt Real.pi))) ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ N : ℕ, 1 ≤ N →
      spontaneousMag y ≤ magnetization y (Real.artanh (1 / Real.sqrt ((N : ℝ) + 1))) ∧
      magnetization y (Real.artanh (1 / Real.sqrt ((N : ℝ) + 1))) ≤
        critX N y / Real.sqrt ((N : ℝ) + 1) := by
  refine ⟨fun y hy0 hy1 hlt ↦ ?_, fun y hy0 hy1 _ ↦ ?_, chCr_aux_finite_moment_mag⟩
  · rw [chCr_aux_critCoupling_eq] at hlt
    exact ⟨_, fun N ↦ chCr_aux_critX_le_susceptibility N y hy0 hy1
      (Ising3D.summable_twoPoint_of_lt_criticalCoupling
        (chCr_aux_couplingOf_nonneg y hy0 hy1) hlt)⟩
  · have h1 := chCr_aux_cesaro_sqrt (fun n ↦ moment n y) _
      (zero_field_remainder y hy0 hy1.le).2.1
    have h0 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := h0.add h1
    rw [zero_add, ← mul_div_assoc] at h2
    refine h2.congr fun N ↦ ?_
    rw [critX, add_div]

/-- **C67 (section 8.2, the error of the second differences).** For `N ≥ 1` and
`0 < d < 1/3`, `|H_N(d) - H(d)| ≤ (2/√N + 12 |K_N - K_c|)/d²`. -/
theorem heat_difference_error (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd0 : 0 < d) (hd : d < 1 / 3) :
    |secondDiff (heatPN N) d - secondDiff heatP d| ≤
      (2 / Real.sqrt N + 12 * |critK N - critCoupling|) / d ^ 2 :=
  chCr_aux_heat_difference_error N hN d hd0 hd

/-- **C68 (eq:critical-exponent, the specific-heat exponent from second differences; conditional on
eq:heat-singularity).** Suppose `p` is `C²` for small positive `τ` and `(1 - τ)² p''(τ) ~ A₊ τ^{-α}`
as `τ ↓ 0` with `A₊ > 0`, `α > 0`. Then for every sufficiently large `q` both differences
`H_N(1/q)`, `H_N(2/q)` are eventually positive, the inner limits exist, and `α = lim_{q → ∞} lim_{N
→ ∞} log[H_N(1/q)/H_N(2/q)]/log 2`. Revision 6a8987da drops the smoothness assumption; C110 states
this result under the power law alone. -/
theorem critical_exponent_from_differences (ε A α : ℝ) (hε : 0 < ε) (hA : 0 < A) (hα : 0 < α)
    (hC2 : ContDiffOn ℝ 2 heatP (Set.Ioo 0 ε))
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ Lq : ℕ → ℝ,
      (∀ᶠ q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        0 < secondDiff (heatPN N) (1 / q) ∧ 0 < secondDiff (heatPN N) (2 / q)) ∧
      (∀ᶠ q : ℕ in atTop, Tendsto (fun N : ℕ ↦
          Real.log (secondDiff (heatPN N) (1 / q) / secondDiff (heatPN N) (2 / q)) / Real.log 2)
        atTop (𝓝 (Lq q))) ∧
      Tendsto Lq atTop (𝓝 α) := by
  obtain ⟨hpos, hratio⟩ := chCr_aux_heat_ratio ε A α hε hA hα hC2 hsing
  have hq : Tendsto (fun q : ℕ ↦ (1 : ℝ) / q) atTop (𝓝[>] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun q ↦ by
      simp [one_div]
  have h2q : ∀ q : ℕ, (2 : ℝ) / q = 2 * (1 / q) := fun q ↦ by ring
  have hgood : ∀ᶠ q : ℕ in atTop, 0 < (1 : ℝ) / q ∧ (2 : ℝ) / q < 1 / 3 ∧
      0 < secondDiff heatP (1 / q) ∧ 0 < secondDiff heatP (2 / q) := by
    filter_upwards [hq.eventually hpos, eventually_gt_atTop 6] with q hq1 hq6
    have hq0 : (6 : ℝ) < q := by exact_mod_cast hq6
    refine ⟨by positivity, ?_, hq1.1, by rw [h2q]; exact hq1.2⟩
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlim : ∀ q : ℕ, 0 < (1 : ℝ) / q → (2 : ℝ) / q < 1 / 3 →
      Tendsto (fun N : ℕ ↦ secondDiff (heatPN N) (1 / q)) atTop
        (𝓝 (secondDiff heatP (1 / q))) ∧
      Tendsto (fun N : ℕ ↦ secondDiff (heatPN N) (2 / q)) atTop
        (𝓝 (secondDiff heatP (2 / q))) := fun q h1 h2 ↦
    ⟨chCr_aux_heatPN_tendsto _ h1 (by rw [h2q] at h2; linarith),
      chCr_aux_heatPN_tendsto _ (by rw [h2q]; linarith) h2⟩
  refine ⟨fun q ↦ Real.log (secondDiff heatP (1 / q) / secondDiff heatP (2 / q)) / Real.log 2,
    ?_, ?_, ?_⟩
  · filter_upwards [hgood] with q hq'
    obtain ⟨t1, t2⟩ := hlim q hq'.1 hq'.2.1
    exact (t1.eventually (lt_mem_nhds hq'.2.2.1)).and (t2.eventually (lt_mem_nhds hq'.2.2.2))
  · filter_upwards [hgood] with q hq'
    obtain ⟨t1, t2⟩ := hlim q hq'.1 hq'.2.1
    exact ((t1.div t2 hq'.2.2.2.ne').log (div_pos hq'.2.2.1 hq'.2.2.2).ne').div_const _
  · have hr := hratio.comp hq
    have hr' : Tendsto (fun q : ℕ ↦ secondDiff heatP (1 / q) / secondDiff heatP (2 / q)) atTop
        (𝓝 (2 ^ α)) := by
      refine hr.congr fun q ↦ ?_
      simp only [Function.comp_apply, h2q]
    have hl := (hr'.log (Real.rpow_pos_of_pos two_pos α).ne').div_const (Real.log 2)
    rwa [Real.log_rpow two_pos, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne',
      mul_one] at hl

end IsingGalois
