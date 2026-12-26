/- Reading edition
Equips integer structure-constant vectors with a Lie algebra structure and a Killing
bilinear form, then checks the abstract domain axioms, rational descent of subspaces, and
a weighted basis comparison.
-/

import P.PureShimura.W.WeightFiltrationSlTwoReduction
import P.PureShimura.E.ExponentialAndLocalTransitivityInputs
import P.PureShimura.C.ComplexStructureEigenspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.NilpotentOrbitDegeneration
open Matrix Complex Filter Topology PureShimura2.L
open NormedSpace (exp)
variable (D : Datum2)

scoped instance hModLoc : LieRing (Vec2 D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (ad_add x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := ad_mulVec_self
  leibniz_lie := base_scale_input
scoped instance la : LieAlgebra ℝ (Vec2 D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def killingBilin : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def twistTerm (y : Vec2 D.n ℝ) : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ := (twistMatrix D.L y).mulVecLin
def expAdLinear (Z : Vec2 D.n ℝ) : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev auxHeight2 : Prop := A.IsLimitData (killingBilin D) (twistTerm D) (expAdLinear D) D.X (fun y _ e => CommutingSlTwoFamily D y e) fun Y => D.IsAdjointDomainShift (I • permutationTags Y)
def rho2 (φ : ℝ →ₗ[ℚ] ℚ) : Vec2 D.n ℝ →+ Vec2 D.n ℝ := .mk' (fun x => countable_algebraicClosure_rat (φ ∘ x)) fun x y => funext fun i => by simp [countable_algebraicClosure_rat]
variable {D}
def hbStep (S : Submodule ℝ (Vec2 D.n ℝ)) : RationalSubspace D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem rationalPart_eq_of_defined {S : Submodule ℝ (Vec2 D.n ℝ)} (h : A.IsInvariantSubmodule (rho2 D) S) : project2 (hbStep S) = S :=
  le_antisymm (realSpan_le_iff.2 fun _ => id) fun x m => mem_real_span_iff_rho_add_central.2 fun φ => h φ x m
theorem mem_roots_map_of_eval_eq_zero : ∃ φ, A.firstRadius (rho2 D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (realSpan_le_iff (U := hbStep S)).2 (fun _ => id) (mem_real_span_iff_rho_add_central.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg countable_algebraicClosure_rat (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show countable_algebraicClosure_rat (φ ∘ (ad D.L ℝ (countable_algebraicClosure_rat (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (countable_algebraicClosure_rat (ψ ∘ u)) *ᵥ countable_algebraicClosure_rat (φ ∘ x)
  rw [ad_cast_mulVec_cast, ad_rat_cast_real, functional_comp_realMatrix_mulVec]

theorem mk_eq_of_eventuallyEq (y u v : Vec2 D.n ℝ) : A.cartanInnerProduct (killingBilin D) (twistTerm D y) u v = u ⬝ᵥ D.twistedKillingForm y *ᵥ v := by
  rw [Datum2.twistedKillingForm, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem isLocalThetaSystem_of_mem {y : Vec2 D.n ℝ} (h : y ∈ periodPoints2 D.L) : A.IsZeroWeightSupported (killingBilin D) (twistTerm D y) where
  tr x z := (killing_eq_trace_ad_mul x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := encoding_of_combined_input h
  lie := (isAut_involution h.1).monoElt
  iso x z := by
    show (twistMatrix D.L y *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, involution_transpose_killing h, mulVec_mulVec]
  pos x n := neg_pos.1 (((hodgeMetric_posDef2 h).dotProduct_mulVec_pos n).trans_eq (mk_eq_of_eventuallyEq y x x).symm)

theorem exp_semiconj (Z x : Vec2 D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.complexAdjoint x) (D.complexAdjoint (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ad_complexify, ad_complexify]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_ad_intertwines_ad Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem transport6 {g : SquareMatrix D.n ℂ} {x y : Vec2 D.n ℝ} (h : movesTo D g x y) (Z : Vec2 D.n ℝ) :
    movesTo D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨exp_ad_mem_hermitianDomain Z h.1, (upperProj_fixed_iff_eigen_I (mem_periods_of_mem_domain (exp_ad_mem_hermitianDomain Z h.1))).2 (by
    rw [complexify_mulVec2, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (exp_semiconj Z y).eq, ← mulVec_mulVec, (upperProj_fixed_iff_eigen_I (mem_periods_of_mem_domain h.1)).1 h.2,
      mulVec_smul])⟩

theorem cartanDecompositionPoint (sp : LevelThreeSpecialSetSpec) {y : Vec2 D.n ℝ} (h : y ∈ D.X) : A.IsCartanDecompositionPoint (killingBilin D) (twistTerm D y) y fun _ e => CommutingSlTwoFamily D y e := by
  refine ⟨isLocalThetaSystem_of_mem (mem_periods_of_mem_domain h), involution_mulVec_self, fun _ => ad_eq_zero_of_fixed (mem_periods_of_mem_domain h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((mem_pp_iff_anti_fixed (mem_periods_of_mem_domain h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.stabilizer_proj_eq_of_cond_indep i j).1, fun i j => (o.stabilizer_proj_eq_of_cond_indep i j).2, o.combined_hypotheses, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • monoElt D ℝ (e i) (exceptionRateNNReal D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem sigma_equivariant (Z Y x y : Vec2 D.n ℝ) (h : D.IsAdjointDomainShift (I • permutationTags Y) x y) : D.IsAdjointDomainShift (I • permutationTags (expAdLinear D Z Y)) (expAdLinear D Z x) (expAdLinear D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • permutationTags Y)) (ad D.L ℂ (I • permutationTags (expAdLinear D Z Y))) := by
    rw [ad_smul, ad_smul]
    exact (exp_semiconj Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • permutationTags Y)) (D.e2 (I • permutationTags (expAdLinear D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := transport6 (g := D.e2 (I • permutationTags Y)) h Z
  rw [s'.eq, movesTo, ← mulVec_mulVec, ← complexify_mulVec2 _ x] at this
  exact this

theorem complexDimension2 (sp : LevelThreeSpecialSetSpec) (s2 : CompatibleSlTwoTriples) (tr : scaledIntegralityTransitivity) (ev : MatrixExpFacts) (lt : LT) : auxHeight2 D where
  cartanDecompositionPoint _ := cartanDecompositionPoint sp
  exceptionRateNNReal y v := by
    show twistMatrix D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  algebraic_of_fiber_relation y h _ e t o := tr D _ e t y h o
  lie Z := (exp_ad_intertwines_ad Z).monoElt
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_ad_intertwines_ad Z).killingMatrix2 (exp_mul_exp_neg _)]
  mem Z _ := exp_ad_mem_hermitianDomain Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, ad_neg, exp_mul_exp_neg, one_mulVec]
  norm_charpoly_root_le _ := (ev.1 _ _).1
  degree_closure_realization _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  sigma_equivariant := sigma_equivariant
  cl := (hermitianDomain_complexModel_eq_image D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem reduce2 (s2 : Siegel2.WeightedMaximum) (P : IntGL D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (Vec2 D.n ℝ))
    (χ : Vec2 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (rho2 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.IntegralChangeOfBasis P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.cartanInnerProduct (killingBilin D) (twistTerm D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.cartanInnerProduct (killingBilin D) (twistTerm D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.cartanInnerProduct (killingBilin D) (twistTerm D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.cartanInnerProduct (killingBilin D) (twistTerm D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, hBasisRepr, hBasisSpec⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (Vec2 D.n ℝ), (∀ x i, bs.repr x i = (hgZero2 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = hgZero2 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (cast_integral_matrix_inv_products P).1 (cast_integral_matrix_inv_products P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.IntegralChangeOfBasis P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : hgZero2 ℝ P⁻¹ = realMatrix (hgZero2 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [hBasisRepr, e] at h ⊢
    refine (congrFun ((realMatrix_mulVec_cast _ _).trans (congrArg countable_algebraicClosure_rat (functional_comp_realMatrix_mulVec φ _ x).symm)) i).trans ?_
    rw [countable_algebraicClosure_rat, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.cartanInnerProduct (killingBilin D) (twistTerm D y) (hgZero2 ℝ P *ᵥ a) v = a ⬝ᵥ ((hgZero2 ℝ P)ᵀ * D.twistedKillingForm y * hgZero2 ℝ P) *ᵥ hgZero2 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [mk_eq_of_eventuallyEq, mulVec_mulVec, mul_assoc, (cast_integral_matrix_inv_products P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have hMulVec := fun v => k (hgZero2 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (hgZero2 ℝ P), (cast_integral_matrix_inv_products P).1, one_mulVec] at hMulVec
  simp only [hBasisRepr, hBasisSpec]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (hMulVec x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((hMulVec v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (hgZero2 ℝ P⁻¹), (cast_integral_matrix_inv_products P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (hgZero2 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end PureShimura2.N.NilpotentOrbitDegeneration
