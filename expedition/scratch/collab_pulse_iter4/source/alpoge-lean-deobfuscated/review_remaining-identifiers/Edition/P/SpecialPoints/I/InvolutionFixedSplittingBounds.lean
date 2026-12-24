/- Reading edition
Shows that, when the combination of two involutions is algebraic with bounded
coefficients, every vector splits into two pieces fixed by the respective involutions with
explicit polynomial norm control.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.SpecialPoints.H.HolomorphicPatchApproximationEstimates
import P.SpecialPoints.A.AnnihilatorNormLowerBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet
open Matrix Complex Metric Filter Topology PureShimura2 PureShimura2.HolomorphicDomainCharts
open W (FrameworkConditions IsTrivialOn)
open SubdataAndModularForms (hPolar domainSeparation rho2 realScaledPeriod HasPairedFlagTransfer ModelDimensionFormula QuadraticFieldExtensionBound step2)
open EntrywiseAnalyticAt (blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (matrixPointMap_mem_polyGrowth matrixPointMap_one)
open ModularFunctionBounds.Std (domainPairMatrix_automorphism_invariant)
variable {D : Datum2}

theorem ad_basepoint_eq_zero_of_sum_mul_eq_zero {t : Fin 2 → SquareMatrix D.n ℝ} (h : step2 D t) (w : Vec2 D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, hPolar D D.y₀ (t i *ᵥ v) = hPolar D D.y₀ v := fun i => by
    have := domainPairMatrix_automorphism_invariant (h.1 i).1.1 D.y₀ v
    rwa [(h.1 i).2.2.1] at this
  have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
  have p := hPolar_parallelogram_law D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
  have e2 : hPolar D D.y₀ ((-2 : ℝ) • v) = 4 * hPolar D D.y₀ v := by
    simp only [hPolar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, n, n] at p
  have hDiffZero : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
    have : 0 < hPolar D D.y₀ _ := form_pos_of_ne_zero (hyPos D) m
    linarith
  exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • hDiffZero,
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • hDiffZero⟩)
theorem exists_fixed_split_bounded {t : Fin 2 → SquareMatrix D.n ℝ} (h : step2 D t) {R e : ℕ} (am : HasBoundedAnnihilator R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] Vec2 D.n ℂ}
    {μ : Vec2 D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have hRNonneg : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, k1_2, k2⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_le_mul_of_local (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => norm_le_mul_of_local (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, k1_2, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.complexAdjoint D.y₀ *ᵥ β w)) = β w := by
      rw [← N.ComplexStructureProjections.ad_ofReal_eq_map, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact reduction_step (ad_basepoint_eq_zero_of_sum_mul_eq_zero h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), k2 i w]
  obtain ⟨P, p1, p2, hStep16, hNormEquiv⟩ := am
  have b := norm_le_of_int_poly_annihilator i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) hStep16 (LinearMap.ext fun w => z _ (by
      rw [map_aeval_of_intertwines β.map_add β.map_smul hT, hNormEquiv, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) hRNonneg).trans ?_⟩⟩
  · rw [map_add, k1_2, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem exists_framework_with_reduced_data (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (cn : ProjectiveThetaImageInvariance) (hn : EffectiveBoundStatement) {t : Fin 2 → SquareMatrix D.n ℝ} (h : step2 D t) {R : ℕ} (hNormHeight2 : SourceSlot R D.n)
    (am : HasBoundedAnnihilator R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (Vec2 D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = hPolar D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : SubFamily (integralSubmonoid gp D) D.X e d) (μ : Vec2 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = hyPos D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(domainSeparation D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ IsTrivialOn D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.IsHolomorphicAtIdentity f → S.IsHolomorphicOnCharts fun x => f x) ∧
      S.FiniteCoords (fun g x => realScaledPeriod D g x) (fun x => blockMinGram D x) ∧ ReducedFourVertexData S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨hRLower, nR, c, hCProp, c', hSlackBound, -, hNormHeight2⟩ := hNormHeight2
  obtain ⟨nu, cl⟩ := hNormHeight2 D le_rfl
  have hFourLeR : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) hRLower
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 hCProp
  have hPowCLe : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have hTwoPowLe : 2 * 2 ^ c ≤ C := by nlinarith
  have hRLeC : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right hRLeC z)
  have hSqrtBound : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨k1_2, k2, hGenOrbit, -⟩ := (gp D).2.2.2.2 _ (hyPos D).2
  have cm : Continuous fun g : SquareMatrix D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, hEProp, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨hZero5 (1 : integralSubmonoid gp D), mul_one _, one_mulVec _, (hyPos D).2⟩
  choose d _ _ B backMap hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, hX0Prop, hX1Prop⟩ := chart2 hχ (C := R) (by linarith) (Nat.cast_le.2 hSlackBound)
  choose ψ p0 p1 p2 hStep16 using fun i => chart2 (hψ i) (C := R) (by linarith) (Nat.cast_le.2 hSlackBound)
  have hZeroMemBall : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hMemBall : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have hNormSqrtBounds : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(domainSeparation D D.y₀ (χ a)) ∧ √(domainSeparation D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, hyPos] using (x1 0 hZeroMemBall).2.2 a m
  have hNormEquiv : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(domainSeparation D D.y₀ (ψ i a)) ∧ √(domainSeparation D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, hyPos] using (p1 i 0 hZeroMemBall).2.2 a m
  have hExistsChart : ∀ (x : D.X) r, √(domainSeparation D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(domainSeparation D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := hX0Prop x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (hNormSqrtBounds a m).1.trans k, (hNormSqrtBounds a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] Vec2 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 hZeroMemBall).1
    rw [coord_injective2 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 hZeroMemBall).2.1.symm))] at this
    simpa [domainSeparation, hPolar, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have hMuBounds : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := hExistsChart _ _ (hNormEquiv i b (hMemBall l)).2 l
    rw [← (p1 i b (hMemBall l)).2.1, ← a1, μβ]
    exact ⟨a2, (hNormEquiv i b (hMemBall l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.pieceRange (β a)).1 ⟨a, rfl⟩).1
  have hDecomp : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, hZMem, hZSpec⟩ := exists_fixed_split_bounded h am μβ pβ (fun i a l => by
      have k := (tr D D _ (valid_of_unit (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := domainPairMatrix_automorphism_invariant (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (hMemBall l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (hExistsChart ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (hNormSqrtBounds a (hMemBall l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).pieceRange (β (z i))).2 ⟨pβ _, (hZSpec i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, hZMem], fun i => (norm_le_mul_of_local (.id ℂ _) (μ.comp (B i)) (fun b l => (hMuBounds i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (hZSpec i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have hSymm : ∀ x z : D.X, domainSeparation D x z = domainSeparation D z x := fun x z => ((hkLe3 D _ x.2).2.2.1 _ z.2).2.2.1
  have integral_of_cubic_skew : ∀ (x z : D.X) r, √(domainSeparation D z x) ≤ r → ∀ v, hPolar D x v ≤ (1 + r) ^ c * hPolar D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (form_nonneg z v))
  have cmp := fun x z => integral_of_cubic_skew x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.IsHolomorphicAtIdentity f → ∀ (g : integralSubmonoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    hStep16 i _ (((tr D D _ (valid_of_unit (hZero5 g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → hPolar D D.y₀ a ≤ r ^ 2 * hPolar D D.y₀ b → ν a ≤ r * ν b := fun hrNonneg2 l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg hrNonneg2 (n0 _))).2
  have is : ∀ {g}, g ∈ FrameworkConditions D → g *ᵥ D.y₀ = D.y₀ → ∀ v, hPolar D D.y₀ (g *ᵥ v) = hPolar D D.y₀ v := fun m e v => by
    have := domainPairMatrix_automorphism_invariant ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : integralSubmonoid gp D, κ • hyPos D = hyPos D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := hyPos D, q := fun x z => √(domainSeparation D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ IsTrivialOn D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, nonpos_iff_eq := fun x z => ?_, qs := fun x z => congrArg _ (hSymm x z), invariant2 := fun g x z => ?_
    quasiTriangle := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := right_independent_of_basis_change (hyPos D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := hGenOrbit _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), hPolar := fun r hrNonneg2 u hu x l => ?_, basePoint17 := x0
    evalHom9 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    scaledBound := fun x l => hX0Prop x ⟨x.2, one_mulVec _⟩ (hSqrtBound l), pointProp := p0
    psiLift2 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (hNormEquiv i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    stepBound3 := fun i x m l => p2 i x m (hSqrtBound l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    hSumSurj := fun a => let ⟨b, e, _⟩ := hDecomp a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, hFourLeR.trans hRLeC, (Nat.cast_le.2 (hEProp.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans hRLeC,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s hrNonneg2 r1 s0 u hu v hWitness w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε hWitness p hp => ?_, hDecomp,
    fun i b => up (norm_le_mul_of_local (μ.comp (B i)) (.id ℂ _) (fun b l => (hMuBounds i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (form_pos_of_ne_zero x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [domainSeparation, hPolar]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (domainPairMatrix_automorphism_invariant (hZero5 g).1 _ _))
  · have a : √(domainSeparation D x z) ^ 2 = hPolar D x (z - x) := Real.sq_sqrt (form_nonneg x _)
    have b : √(domainSeparation D z w) ^ 2 = hPolar D z (w - z) := Real.sq_sqrt (form_nonneg z _)
    have p := hPolar_parallelogram_law x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (hSymm x z ▸ l) (w - z)
    refine le_of_sq_le C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right hTwoPowLe (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(domainSeparation D x z) * √(domainSeparation D z w)) := by positivity
    rw [add_sq, a, b, domainSeparation]
    linarith [form_nonneg x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (form_nonneg x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ integralSubmonoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert k1_2 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert k2 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := hPolar_parallelogram_law D.y₀ (x - D.y₀) D.y₀
    have l' : hPolar D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ hPolar D D.y₀ (x - D.y₀ - D.y₀) := form_nonneg (hyPos D) _
    have o := (nu _ x.2 D.y₀ (hyPos D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine le_of_sq_le C1 hrNonneg2 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right hPowCLe (sq_nonneg r)]
  · have hValAtBase : tensor2 D D.y₀ = 1 := by simp [tensor2, coeff_monomial_sum_of_not_mem, Datum2.e2, L.ad_zero]
    obtain ⟨_, _, hCnProp, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.idx5 · x.1) (Matrix.map_mul (f := ofRealHom))) ((scaleFactor5.K.spliceComm cn (hZero5 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(hCnProp      _ x.2).1, (hCnProp _ x.2).2.1, ?_⟩, fun g => hl _ (matrixPointMap_mem_polyGrowth cn _).1, fun g => hX1Prop _ (matrixPointMap_mem_polyGrowth cn _).1⟩
    · have := congrArg norm (((hkLe3 D     _ x.2).2.2.1 _ x.2).2.2.2 _ (hZero5 g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (hyPos D).2).2.2.1
      have z : 0 ≤ domainSeparation D D.y₀ x := form_nonneg (hyPos D) _
      have g1 : blockMinGram D D.y₀ = 1 :=        by rw [EntrywiseAnalyticAt.blockMinGram, hValAtBase, matrixPointMap_one cn (y := D.y₀) (hyPos D).2, norm_one]
      rw [rho2, hValAtBase, g1, matrixPointMap_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (hCnProp _ x.2).1.le)
      change _ ≤ Real.exp (C * √(domainSeparation     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans hRLeC) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (hWitness w))) (hWitness w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := hGenOrbit _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((exp_ad_sub_one_weight_le (hyPos D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨integral_of_cubic_skew ⟨_, m⟩ _ _ l w, integral_of_cubic_skew _ ⟨_, m⟩ _ (hSymm _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (form_nonneg (hyPos D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [one_add_pow_le c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (hTwoPowLe.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.twistedKillingForm D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (EntrywiseAnalyticAt.P.point2 (hyPos D).2).2 k2
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, hPolar])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine hWitness _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : integralSubmonoid gp D).1 ⟨(1 : integralSubmonoid gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end PureShimuraBounds2.TorusRealizesGoodSet
