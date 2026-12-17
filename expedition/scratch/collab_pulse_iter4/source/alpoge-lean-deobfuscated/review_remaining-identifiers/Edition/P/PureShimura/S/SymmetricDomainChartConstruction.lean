/- Reading edition
Builds the matrix group preserving a symmetric domain, shows the associated quadratic form
is positive definite, and assembles model, chart and growth inputs into a local chart
system with holomorphy compatibility.
-/

import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.M.MatrixNeighbourhoodAndScalingLemmas
import P.PureShimura.S.SlashActionOnGrowthFunctions
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HolomorphicDomainCharts
open Matrix Complex Metric Filter Topology
open W (FrameworkConditions norm2 approxClosure IsTrivialOn FormAlgebra IsCoveringData isLieEmbeddingWithBasepoint)
open SubdataAndModularForms (hPolar domainSeparation rho2 realScaledPeriod HasPairedFlagTransfer ModelDimensionFormula QuadraticFieldExtensionBound NumericalBounds LocalAlgebraicChart RankStatement step2 transverseIntersectionBound)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (matrixPointMap_mem_polyGrowth matrixPointMap_one)
variable {D : Datum2}

def integralSubmonoid (gp : QuadraticFieldExtensionBound) (D : Datum2) : Submonoid (SquareMatrix D.n ℝ) where
  carrier := FrameworkConditions D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.ad_zero] using (gp D).2.1 0
theorem hZero5 {gp : QuadraticFieldExtensionBound} (g : integralSubmonoid gp D) : hasFamilySizeWithAdvice D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : QuadraticFieldExtensionBound) : Group (integralSubmonoid gp D) := { (inferInstance : Monoid (integralSubmonoid gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (hZero5 g).1.1) }
instance (gp : QuadraticFieldExtensionBound) : MulAction (integralSubmonoid gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (hZero5 g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def hyPos (D : Datum2) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem form_pos_of_ne_zero (x : D.X) {v : Vec2 D.n ℝ} (h : v ≠ 0) : 0 < hPolar D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem form_nonneg (x : D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D x v := by
  by_cases h : v = 0
  · simp [h, hPolar]
  · exact (form_pos_of_ne_zero x h).le
theorem hPolar_parallelogram_law (y a b : Vec2 D.n ℝ) : hPolar D y (a + b) + hPolar D y (a - b) = 2 * hPolar D y a + 2 * hPolar D y b := by
  simp only [hPolar, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem valid_of_unit {g : SquareMatrix D.n ℝ} (h : hasFamilySizeWithAdvice D g) : isLieEmbeddingWithBasepoint D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (hyPos D).2⟩
theorem coord_injective2 {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.bounded_frobenius_prime_holds D).1 D.y₀ (hyPos D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.bounded_frobenius_prime_holds D).1 D.y₀ (hyPos D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.domain_automorphism_properties3 D).2.2 D.y₀ (hyPos D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.domain_automorphism_properties3 D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem smul_up_eq_self {gp : QuadraticFieldExtensionBound} (g : integralSubmonoid gp D) {l t : SquareMatrix D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ IsTrivialOn D l ↔ x.1 ∈ IsTrivialOn D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (hZero5 g).1.1)).eq_iff

theorem chart2 {c d : ℕ} {t : SquareMatrix D.n ℝ} {β χ} (h : LocalAlgebraicChart c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = hyPos D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ IsTrivialOn D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(domainSeparation D (ψ a) (ψ b)) ∧ √(domainSeparation D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ IsTrivialOn D t → C * √(domainSeparation D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.IsHolomorphicAtIdentity f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨hyPos D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * domainSeparation D x z ≤ (C * √(domainSeparation D x z)) ^ 2 := fun x z => by
    have : 0 ≤ domainSeparation D x z := form_nonneg x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.jet_block_map_eq_top.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, hStep16⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 hStep16
    refine ⟨p1, p2, fun b hb => ?_⟩
    have hTwoPow := hStep16 b hb
    rw [← e b hb] at hTwoPow
    exact ⟨(abs_le_of_sq_le_sq' (hTwoPow.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, hTwoPow.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.jet_block_map_eq_top.2 x hx ((sq (hyPos D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem toFamily2 (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nu : NumericalBounds) (cl : RankStatement) {t : Fin 2 → SquareMatrix D.n ℝ} (h : step2 D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : SubFamily (integralSubmonoid gp D) D.X e d) (μ : Vec2 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = hyPos D ∧
      (∀ x z, S.q x z = √(domainSeparation D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ IsTrivialOn D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.IsHolomorphicAtIdentity f → S.IsHolomorphicOnCharts fun x => f x) ∧
      (ProjectiveThetaImageInvariance → S.FiniteCoords (fun g x => realScaledPeriod D g x) fun x => blockMinGram D x) ∧
      ∀ f, D.IsHolomorphicAtIdentity f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨hGenMem, hGenSpec, hGenOrbit, -⟩ := (gp D).2.2.2.2 _ (hyPos D).2
  have hTransitive : ∀ x, ∃ g : integralSubmonoid gp D, g • hyPos D = x := fun x =>
    let ⟨v, _, e, _⟩ := hGenOrbit _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : SquareMatrix D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := quadratic_form_bound (D.twistedKillingForm D.y₀) ((hGenMem 1).image cm)
  obtain ⟨C, C1, hcLe, hcPrimeLe, hTwoPowLe, hPowMulLe⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨hZero5 (1 : integralSubmonoid gp D), mul_one _, one_mulVec _, (hyPos D).2⟩
  choose d _ _ B backMap hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, hChiSpec, hChiBound⟩ := chart2 hχ C1 hcPrimeLe
  choose ψ p0 p1 p2 hStep16 using fun i => chart2 (hψ i) C1 hcPrimeLe
  have hZeroMem : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] Vec2 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 hZeroMem).1
    rw [coord_injective2 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 hZeroMem).2.1.symm))] at this
    simpa [domainSeparation, hPolar, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have hSymm : ∀ x z : D.X, domainSeparation D x z = domainSeparation D z x := fun x z => ((hkLe3 D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(domainSeparation D z x) ≤ 1 → ∀ v, hPolar D x v ≤ 2 ^ c * hPolar D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (form_nonneg z v))
  have hl : ∀ f, D.IsHolomorphicAtIdentity f → ∀ (g : integralSubmonoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    hStep16 i _ (((tr D D _ (valid_of_unit (hZero5 g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := hyPos D, q := fun x z => √(domainSeparation D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ IsTrivialOn D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, nonpos_iff_eq := fun x z => ?_, qs := fun x z => congrArg _ (hSymm x z), invariant2 := fun g x z => ?_
    quasiTriangle := fun x z w l => ?_, qc := ?_, tr := hTransitive, cp := ?_, cn := ?_, nb := nhds_one_hasBasis _
    nm := fun _ _ l u hu i j => (hu i j).trans l, hPolar := fun r hr u hu x l => ?_, basePoint17 := x0
    evalHom9 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, scaledBound := fun x => hChiSpec x ⟨x.2, one_mulVec _⟩, pointProp := p0
    psiLift2 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, stepBound3 := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    hSumSurj := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, hChiBound⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (form_pos_of_ne_zero x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [domainSeparation, hPolar]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (valid_of_unit (hZero5 g))).2.1 _ _))
  · have a : √(domainSeparation D x z) ^ 2 = hPolar D x (z - x) := Real.sq_sqrt (form_nonneg x _)
    have b : √(domainSeparation D z w) ^ 2 = hPolar D z (w - z) := Real.sq_sqrt (form_nonneg z _)
    have p := hPolar_parallelogram_law x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (hSymm x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine le_of_sq_le C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right hTwoPowLe (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(domainSeparation D x z) * √(domainSeparation D z w)) := by positivity
    rw [add_sq, a, b, domainSeparation]
    nlinarith [form_nonneg x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (form_nonneg x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ integralSubmonoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert hGenMem 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert hGenSpec using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := hTransitive x
    have := h3 r hr _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine le_of_sq_le C1 hr ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPowMulLe (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, hzSpec, hzGram⟩ := eq_zero_of_zsmul_eq_zero (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v hvSpec e => h.2 v hvSpec (by
      have n : ∀ i, hPolar D D.y₀ (t i *ᵥ v) = hPolar D D.y₀ v := fun i => by
        have := (tr D D _ (valid_of_unit (h.1 i).1)).2.1 D.y₀ v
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
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • hDiffZero⟩))
      (P := D.pm D.y₀) (by rw [Datum2.pm, Datum2.complexAdjoint, L.ad_complexify]) ((hχ.pieceRange (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).pieceRange (z i)).2 (hzSpec i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, hzGram, μβ]⟩
  · have hDetOne : tensor2 D D.y₀ = 1 := by
      have := (x1 0 hZeroMem).2.1
      rw [x0, map_zero] at this
      simp [tensor2, show D.co D.y₀ D.y₀ = 0 from this, Datum2.e2, L.ad_zero]
    obtain ⟨_, _, hCnSpec, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.idx5 · x.1) (Matrix.map_mul (f := ofRealHom))) ((scaleFactor5.K.spliceComm cn (hZero5 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(hCnSpec _ x.2).1, (hCnSpec _ x.2).2.1, ?_⟩, fun g => hl _ (matrixPointMap_mem_polyGrowth cn _).1, fun g => hChiBound _ (matrixPointMap_mem_polyGrowth cn _).1⟩
    · have := congrArg norm (((hkLe3 D _ x.2).2.2.1 _ x.2).2.2.2 _ (hZero5 g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (hyPos D).2).2.2.1
      have z : 0 ≤ domainSeparation D D.y₀ x := form_nonneg (hyPos D) _
      have g1 : blockMinGram D D.y₀ = 1 := by rw [EntrywiseAnalyticAt.blockMinGram, hDetOne, matrixPointMap_one cn (y := D.y₀) (hyPos D).2, norm_one]
      rw [rho2, hDetOne, g1, matrixPointMap_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (hCnSpec _ x.2).1.le)
      change _ ≤ Real.exp (C * √(domainSeparation D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcLe z)

theorem exists_common_translate (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nu : NumericalBounds) (cl : RankStatement) : transverseIntersectionBound := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := toFamily2 tr hkLe3 gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.exists_common_translate
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → SquareMatrix D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : domainSeparation D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(domainSeparation D D.y₀ (u 0 *ᵥ D.y₀)) + √(domainSeparation D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(domainSeparation D D.y₀ v) ^ 2 = domainSeparation D D.y₀ v := fun v => Real.sq_sqrt (form_nonneg (hyPos D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(domainSeparation D D.y₀ (u 0 *ᵥ D.y₀)) - √(domainSeparation D D.y₀ (u 1 *ᵥ D.y₀))))]
end PureShimura2.HolomorphicDomainCharts
