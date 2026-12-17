/- Reading edition
Bounds the norm of a theta vector by its chosen coordinates times powers of a
ratio-coordinate term, shows polynomial-type bounds give the shift condition, and
assembles reduction and finite chart cover implications.
-/

import Mathlib
import P.MixedShimura.A.AdaptedSupportsAndMainAssemblies
import P.Siegel.A.AlgebraicityCongruenceAndAssembly
import P.Siegel.E.EquivariantDerivativeAndAdmissibleAlgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem theta_norm_le_ratio_bound {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ nonvanishingLocus X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖ratioCoords2 θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖ratioCoords2 θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖ratioCoords2 θ c₀ 𝒰 T‖ with hR
  have hRPos : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖ratioCoords2 θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show ratioCoords2 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show ratioCoords2 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) hRPos.le

theorem shift_condition_of_poly_bound {G : ℕ} {m : Type} [Fintype m] {U : Uniform2 G m} {φ : Point3 G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : ShiftChainCondition U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ upperHalf := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem reduction_via_analytic_algebra : ReductionViaAnalyticAlgebra := by
  intro blockSumEmbedding n0 hAnalyticityAndSums hWeight hMax2 hom_isSaturated_mono hAlgebraicity extend_by_inverse_family zariski_closure_is_submonoid g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.coordForm (co M) | ∀ T ∈ siegelBlockMatrices g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun point =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨hPointMem, hWEqOmega⟩ := h
  obtain ⟨𝒰, hCover32, h𝒰⟩ := exists_support_of_adapted ((blockSumEmbedding g r M c 𝒯 hG).off point hPointMem)
  obtain ⟨c₀, hc₀⟩ := hCover32.2 none
  obtain ⟨U, ⟨-, hPos22, hx⟩, hU, hDataZ⟩ := (hom_isSaturated_mono g r M c 𝒯 hG).2 𝒰 hCover32 _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 := fun v => by rw [hPos22]; rfl
  have hxp : ∀ v, U.x v = ratioCoords2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have hPointMemOpen : point ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 := ⟨hPointMem, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hImageMemOmega : ∀ T ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰, upperTriangularCoords T ∈ U.Ω := fun T h => by rwa [hO, sym_unsym_of_transpose_eq h.1.1]
  have hNonzero : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v hWitness => Finset.prod_ne_zero_iff.1 ((hO v).1 hWitness).2 _ hc₀
  obtain ⟨P, hP⟩ := hDataZ ⟨_, hImageMemOmega _ hPointMemOpen⟩
  obtain ⟨k, hk⟩ := (hom_isSaturated_mono g r M c 𝒯 hG).1 (none, c₀) (upperTriangularCoords point) (hU.mem _ (hImageMemOmega _ hPointMemOpen)) (hNonzero _ (hImageMemOmega _ hPointMemOpen))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (upperTriangularCoords point)) := by rw [hx]; exact hk
  obtain ⟨hLinearCondition, -, 𝓗, hH, -, -, hAnalytic36, -⟩ := hMax2 g r
  let φ : Point3 (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have hPhiConstantOnFibres : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v hWitness v' hv' h => by
    have h1 := hNonzero v hWitness
    have h2 := hNonzero v' hv'
    have := hinv _ (hU.mem v hWitness) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have hAnalyticEstimate := hAnalyticityAndSums _ (fun v => f (sym v)) _ hLinearCondition (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (analyticAt_sym_apply analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v hWitness => hWitness)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v hWitness => (hAnalyticEstimate v (hU.mem v hWitness)).div
    ((((hH _).1 (hAnalytic36 M _)).1 v (hU.mem v hWitness)).pow e) (pow_ne_zero _ (hNonzero v hWitness))
  have hControlled6 : ShiftChainCondition U φ := shift_condition_of_poly_bound |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v hWitness => by
    obtain ⟨h1, h2⟩ := theta_norm_le_ratio_bound hc₀ ((hO v).1 hWitness)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := hCover32.1
    set R := 2 + ‖U.x v‖ with hR
    have hTwoLeR : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v hWitness) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (hTwoLeR.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := hCover32.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hNonzero v hWitness)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, hAlgebraicCondition⟩ := hAlgebraicity _ _ U P (fun p => some (k p)) hP hU.conn
  have hPhiInvariant : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act5 γ v) = φ v := fun γ hγ v hWitness =>
    hPhiConstantOnFibres v hWitness _ (U.exists_stabilize_of_monotone γ hγ v hWitness).1 (U.exists_stabilize_of_monotone γ hγ v hWitness).2
  obtain ⟨U', -, hOpenSubset, hx'⟩ := extend_by_inverse_family _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v hWitness => analyticAt_pi_iff.2 fun _ => hφ v hWitness.1) fun γ hγ v hWitness _ => ⟨rfl, funext fun _ => hPhiInvariant γ hγ v hWitness⟩
  have hOmegaEq3 : U'.Ω = U.Ω := by rw [hOpenSubset]; simp
  obtain ⟨P', -, hP'⟩ := zariski_closure_is_submonoid _ _ U' (fun p => .inl (some (k p))) (hOmegaEq3 ▸ hU.conn)
    ⟨upperTriangularCoords point, hOmegaEq3 ▸ hImageMemOmega _ hPointMemOpen, by rw [hx']; exact hk'⟩ (by
      rw [hOmegaEq3, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact hAlgebraicCondition _ (hImageMemOmega _ hPointMemOpen) hk' φ hφ hPhiInvariant hControlled6)
  rw [hOmegaEq3, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (upperTriangularCoords point)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, hWitness, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [hPhiConstantOnFibres _ (hImageMemOmega _ hPointMemOpen) v hWitness (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, sym_unsym_of_transpose_eq hPointMem.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, hEvalQNeZero⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (upperTriangularCoords point)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := (hWeight _ _ (siegelBlockMatrices g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (hPhiSpec point hPointMem).2 ⟨hPointMemOpen, by rwa [hq, ← sym_unsym_of_transpose_eq hPointMem.1, ← hxp]⟩ (hWEqOmega Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (hPhiSpec T hT).1 h1
  rw [hq, ← sym_unsym_of_transpose_eq hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨upperTriangularCoords T, hImageMemOmega T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, sym_unsym_of_transpose_eq hT.1, h0, zero_div]
  rfl

theorem co_none {g r : ℕ} (M : ℕ) (T : CoordinateFamily (g + r)) (c : LayeredIndex g M) : co M T (none, c) = thetaConstantAtLevel M (tau2 T) c := by
  unfold co rankStructure thetaConstantAtLevel exceptionRateNNReal
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, tau2]

theorem finite_chart_cover_implication : FiniteChartCoverImplication := by
  intro good _ blockSumEmbedding hCommonInput hMax2 hom_isSaturated_mono hExistsModel hLevelProps hExistsWeight hExistsDelta hExistsChart zariski_closure_is_submonoid g
  classical
  obtain ⟨M₀, hBasePos, hGoodMultiples⟩ := good g
  refine ⟨M₀, hBasePos, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := hGoodMultiples M hM hd
  obtain ⟨c', hcSpec, hG'⟩ := hGoodMultiples (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have hTwoDvdM : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.grading_rep.2.1
  let up : PreservesUpper g r M → PreservesUpper g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have hCoUp : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, hAnalytic36, hpure⟩ := hMax2 g r
  let Ok : Finset (PreservesUpper g r (M * M)) × (archimedeanSum (g + r) → PreservesUpper g r M) × LayeredIndex g M × (Fin g → LayeredIndex g M) × (Fin r → LayeredIndex g M) →
      Point3 (g + r) → Prop := fun i v => (CoversThetaIndices hcSpec i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ nonvanishingLocus (siegelBlockMatrices g r) (co (M * M)) i.1 ∧ (mappedPoly M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.embed2 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : ThetaCoordinateChange g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨hCover32, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, hUProp, hU, hDataZ⟩ := (hom_isSaturated_mono g r _ c' hcSpec hG').2 𝒰 hCover32 _ hc₀
    obtain ⟨𝓜, hMSpec, hinv, hControlled6, hM'⟩ := hExistsModel g r _ c' hcSpec hG' 𝒰 hCover32 _ hc₀ U hUProp hU
    obtain ⟨hΓ, hPos22, hx⟩ := hUProp
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishingLocus (siegelBlockMatrices g r) (co (M * M)) 𝒰 := fun v => by rw [hPos22]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.embed2 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [ratioCoords2, Option.elim, F.embed2, hCoUp]
    have hNonzero : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v hWitness j hj =>
      hCoUp _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 hWitness).2 _ hj
    have hNeZero : ∀ v ∈ U.Ω, thetaConstantAtLevel M (tau2 (sym v)) θ ≠ 0 := fun v hWitness => co_none M _ θ ▸ hNonzero v hWitness _ hθ
    obtain ⟨P, hP⟩ := hDataZ ⟨v1, (hO _).2 hv1.1⟩
    have hMP := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have hInvTheta := hinv _ hθ
    simp only [hCoUp] at hInvTheta
    obtain ⟨wt, -, n, hn, hw⟩ := hExistsWeight g r M _ c' hcSpec hG' hM hTwoDvdM (by rw [sq]) θ y k
    obtain ⟨δ, hδ, hDeltaProp, hDeltaCond, hC⟩ := hExistsDelta _ _ U _ 𝓜 hMP (mappedPoly M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := hMSpec _ ((hH _).1 (hpure _ ((hCommonInput g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : Point3 (g + r), sym (upperTriangularCoords (tau2 (sym v))) = tau2 (sym v) := fun v =>
              sym_unsym_of_transpose_eq (by rw [tau2, transpose_submatrix, sym_transpose2])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [mappedPoly, of_apply, Fin.addCases_left, ← co_none, div_eq_mul_inv (thetaGradient _ _ _)]
            exact 𝓜.mul_mem h1 hInvTheta
          · simp only [mappedPoly, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact const_mem4 _
        · simp only [mappedPoly, of_apply, Fin.addCases_right]
          exact hMP.shiftDerivation _ (𝓜.mul_mem (hMSpec _ ((hH _).1 (hAnalytic36 M _))) hInvTheta) _)
      (𝓜.pow_mem hInvTheta _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := wt γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v hWitness => ⟨hl v (hU.mem v hWitness) (hNeZero v hWitness), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v hWitness)
        have hActionProperty := U.boundary_condition_of_approx γ hγ v hWitness
        have h7 := hNeZero v hWitness
        simp only [co_none]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have hOk2 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, hDeltaCond v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (hNonzero v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := hOk2 v1 ⟨⟨hCover32, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, hCProp, hCSpec, hCCond, hCAux⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, hWEq, hChartProp, hChartCond, hChartSpec, hChartCompat, hChartAux⟩ := hExistsChart _ _ U v1 C δ (hMP.hAnalytic2 δ hδ) hCSpec
      (hCf ▸ (hMP.alg δ hδ hDeltaProp).mono C.sub) fun γ hγ v hWitness => ⟨hDeltaProp γ hγ v (C.sub hWitness), (hCAux γ hγ).1 v hWitness⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hChartCompat v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, hCSpec]; exact (hControlled6 δ hδ).2
    have hWEqOmega : C'.W = U'.Ω := hWEq.trans e2.symm
    obtain ⟨P', hP'⟩ := zariski_closure_is_submonoid _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.chart2 v1 C'.mem⟩ (hWEqOmega ▸ C'.exists_poly_eval_ne_zero)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.hFixes, fun v hWitness => hU.mem v (hsub hWitness), ?_,
      fun v hWitness v' hv' h => e1 ▸ hU.sep v (hsub hWitness) v' (hsub hv') (funext fun j => by rw [← hChartCompat, ← hChartCompat, h]), hcon⟩,
      ⟨⟨hWEqOmega, hChartProp.trans hCProp⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (hChartAux a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v hWitness => ⟨hNonzero v (hsub hWitness) _ hc₀, fun j => (hChartCompat v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [hChartSpec, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.tagCoordMap
      refine ⟨|K|, fun v hWitness i j => (hK v (hsub hWitness) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [hChartCond]
      exact (hCAux γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v hWitness => h.2 v (hsub hWitness)⟩
    · rw [hChartCond]
      exact (hControlled6 _ (hCCond i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, hCSpec]
      exact hOk2 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v hWitness h0 => ?_⟩
  obtain ⟨𝒰, hCover32, h𝒰⟩ := exists_support_of_adapted ((blockSumEmbedding g r _ c' hcSpec hG').off _ hWitness)
  obtain ⟨f, hf⟩ := (hom_isSaturated_mono g r M c 𝒯 hG).1 c₀ v hWitness h0
  choose k hk using ((blockSumEmbedding g r M c 𝒯 hG).off _ hWitness).2
  have h2 : sym (upperTriangularCoords (tau2 (sym v))) = tau2 (sym v) := sym_unsym_of_transpose_eq hWitness.2.1
  obtain ⟨y, hy⟩ := (hLevelProps g M hM hTwoDvdM).1 (upperTriangularCoords (tau2 (sym v))) (by show sym _ ∈ siegelProof g; rw [h2]; exact hWitness.2)
  rw [h2] at hy
  have hOk2 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨hCover32, (h𝒰 _).2 (by rwa [hCoUp]), (h𝒰 _).2 (by rw [hCoUp]; exact hk none)⟩,
      ⟨hWitness, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (hExistsWeight g r M _ c' hcSpec hG' hM hTwoDvdM (by rw [sq]) _ y _).2.1 v hWitness (co_none M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, hOk2⟩, rfl⟩, hX _ v hOk2⟩

end MixedShimura2.AnalyticUniformization
