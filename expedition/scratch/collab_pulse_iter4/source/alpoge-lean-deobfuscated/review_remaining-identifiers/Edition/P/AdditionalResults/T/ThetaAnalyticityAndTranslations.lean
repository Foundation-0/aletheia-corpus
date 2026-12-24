/- Reading edition
Proves analyticity of theta series in holomorphic parameters, closure of theta-type
functions under translation, sums, products and pullbacks, lattice transformation laws and
density of rational characteristic points.
-/

import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives
import P.AdditionalResults.T.ThetaSeriesBasicIdentities

namespace Transcendence.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem analyticOnNhd_riemannTheta {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hPos22 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, CellAssignment (Ω u)) : AnalyticOnNhd ℂ (fun u => doubleLowerThreshold (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold doubleLowerThreshold
  refine analyticOnNhd_tsum_of_local_bound hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_ex.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (hPos22 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := exists_posDef_l1_lower_bound (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((hPos22 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_abs.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_thetaTerm_le (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analyticOnNhd_thetaLevel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hPos22 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, CellAssignment (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => thetaLevel m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => remaining_condition (Ω u) (point2 b) i) U := by
    intro i
    simp only [remaining_condition, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (hPos22 i j).mul_const _).add_const _
  unfold thetaLevel
  refine AnalyticOnNhd.mul (analyticOnNhd_of_differentiableOn2 hU ?_) (analyticOnNhd_riemannTheta hU hPos22 ?_ h)
  · refine differentiable_ex.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem CellAssignment.exists_differential_equiv_rat (h : CellAssignment Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = remaining_condition Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := remaining_condition Ω
      map_add' := periodMap_add
      map_smul' := fun c a => by
        rw [periodMap_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : remaining_condition Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mulVec_complexify]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [remaining_condition, hcLe2] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [remaining_condition, h2, hcLe2, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem translate_translate2 (k : ℝ) (a b : V n) (F : V n → ℂ) :
    translateWitt k a (translateWitt k b F) = ex (k * sym b a) • translateWitt k (a + b) F := by
  funext x
  simp only [translateWitt, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← ex_add2, ← ex_add2, sym_add_left3,
    sym_add_right3, add_assoc x]
  congr 2
  push_cast; ring

theorem IsHolomorphicAtIdentity.translateWitt (h : CellAssignment Ω) (hF : IsHolomorphicAtIdentity Ω k F) (b : V n) : IsHolomorphicAtIdentity Ω k (translateWitt k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (hcLe2 b.1 ⬝ᵥ z) + hcLe2 b.1 ⬝ᵥ remaining_condition Ω b)) * f (z + remaining_condition Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.translateWitt]
    rw [e, periodMap_add, ← mul_assoc, ← mul_assoc, ← ex_add2, ← ex_add2]
    congr 2
    rw [Prod.fst_add, complexify_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_periodMap_swap h.1 a b, sym_swap a b]
    push_cast; ring

theorem IsHolomorphicAtIdentity.continuous2 (hF : IsHolomorphicAtIdentity Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (remaining_condition Ω) := by
    refine continuous_pi fun i => ?_
    simp only [remaining_condition, hcLe2, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_ex.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, hcLe2]; fun_prop

theorem IsHolomorphicAtIdentity.add {G : V n → ℂ} (hF : IsHolomorphicAtIdentity Ω k F) (hG : IsHolomorphicAtIdentity Ω k G) : IsHolomorphicAtIdentity Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem IsHolomorphicAtIdentity.smul (hF : IsHolomorphicAtIdentity Ω k F) (c : ℂ) : IsHolomorphicAtIdentity Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem IsHolomorphicAtIdentity.mul_ne_zero2 (h : CellAssignment Ω) {k' : ℝ} {G : V n → ℂ} (hF : IsHolomorphicAtIdentity Ω k F) (hG : IsHolomorphicAtIdentity Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfNeZero : f (remaining_condition Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [ex_ne_zero2, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhd_of_differentiableOn2 isOpen_univ hg.differentiableOn
  have hgEventually : g =ᶠ[nhds (remaining_condition Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfNeZero] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hgEventually
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem IsHolomorphicAtIdentity.abelianProd (h : CellAssignment Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, CellAssignment (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, IsHolomorphicAtIdentity (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, remaining_condition (W i) (T i a) = M i *ᵥ remaining_condition Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    IsHolomorphicAtIdentity Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (hcLe2 (T i a).1 ᵥ* M i) - (k : ℂ) • hcLe2 a.1
  have hPairing : ∀ a b, v a ⬝ᵥ remaining_condition Ω b =
      ∑ i, (l i : ℂ) * (hcLe2 (T i a).1 ⬝ᵥ remaining_condition (W i) (T i b)) - k * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ remaining_condition Ω b = v b ⬝ᵥ remaining_condition Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hPairing, hPairing, dotProduct_periodMap_swap h.1 a b]
    simp only [fun i => dotProduct_periodMap_swap (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (remaining_condition Ω a) = v a ⬝ᵥ remaining_condition Ω a := by
    intro a
    change _ = ∑ j, v a j * remaining_condition Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← ex_sum, ← mul_assoc, ← ex_add2, hq, hPairing]
    simp only [hM]
    congr 2
    ring

theorem CellAssignment.holomorphic (h : CellAssignment Ω) : IsHolomorphicAtIdentity Ω 1 (thetaChar Ω) := by
  refine ⟨doubleLowerThreshold Ω, ?_, fun a => by simp [thetaChar]⟩
  have := analyticOnNhd_riemannTheta (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem CellAssignment.translate_lattice_thetaChar (h : CellAssignment Ω) (l : (n → ℤ) × (n → ℤ)) :
    translateWitt 1 (localShiftPoint l) (thetaChar Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • thetaChar Ω := by
  funext a
  simp only [translateWitt, thetaChar, Pi.smul_apply, smul_eq_mul]
  rw [periodMap_add, riemannTheta_add_period h.1, ← ex_intCast2, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ex_add2, ← ex_add2, ← ex_add2]
  congr 2
  have e : hcLe2 (localShiftPoint l).1 ⬝ᵥ remaining_condition Ω (localShiftPoint l) =
      hcLe2 (localShiftPoint l).1 ⬝ᵥ Ω *ᵥ hcLe2 (localShiftPoint l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [remaining_condition, dotProduct_add]; simp [hcLe2, localShiftPoint, dotProduct]
  rw [Prod.fst_add, complexify_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_periodMap_swap h.1 a (localShiftPoint l), sym_swap a (localShiftPoint l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem thetaChar_neg (a : V n) : thetaChar Ω (-a) = thetaChar Ω a := by
  simp only [thetaChar, periodMap_neg, riemannTheta_neg, Prod.fst_neg, complexify_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem CellAssignment.shifted_eq_exp_smul (h : CellAssignment Ω) (m : ℕ) (a : V n) :
    scaledTranslatedThetaChar m Ω a = ex (m ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) • thetaLevel m Ω (remaining_condition Ω a) := by
  funext b
  simp only [scaledTranslatedThetaChar, thetaLevel, translateWitt, thetaChar, Pi.smul_apply, smul_eq_mul]
  have e := dotProduct_periodMap_swap h.1 ((m : ℝ) • a) (point2 b)
  rw [periodMap_add, ← mul_assoc, ← mul_assoc, ← ex_add2, ← ex_add2, Prod.fst_add,
    complexify_add, add_dotProduct, dotProduct_add, dotProduct_add, e,
    sym_swap ((m : ℝ) • a) (point2 b), periodMap_smul, Prod.smul_fst, complexify_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem CellAssignment.thetaTorsion_add_lattice (h : CellAssignment Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    scaledTranslatedThetaChar m Ω (a + localShiftPoint l) = ex (m ^ 2 * sym a (localShiftPoint l)) • scaledTranslatedThetaChar m Ω a := by
  funext b
  have e1 : (m : ℝ) • localShiftPoint l = localShiftPoint ((m : ℤ) • l) := by
    ext i <;> simp [localShiftPoint]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have hCongr := congrFun (h.translate_lattice_thetaChar ((m : ℤ) • l)) ((m : ℝ) • a + point2 b)
  rw [e2, one_smul, ← e1] at hCongr
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (point2 b) (localShiftPoint l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • point2 b = localShiftPoint (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [localShiftPoint, point2] <;> field_simp
      exact ⟨_, by rw [← sym_smul_left2, this, sym_latticePoint2]⟩
  simp only [scaledTranslatedThetaChar, translateWitt, Pi.smul_apply, smul_eq_mul] at hCongr ⊢
  rw [← hCongr, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← ex_add2,
    ← ex_add2]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← ex_two_mul_int N, ← ex_add2]
  congr 1
  simp only [sym_add_right3, sym_smul_left2, sym_smul_right2,
    sym_swap a (localShiftPoint l), sym_swap (point2 b) (localShiftPoint l)]
  have : (N : ℂ) = (m : ℂ) * (sym (point2 b) (localShiftPoint l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_isRat : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [localShiftPoint] <;> field_simp

end Transcendence.K
