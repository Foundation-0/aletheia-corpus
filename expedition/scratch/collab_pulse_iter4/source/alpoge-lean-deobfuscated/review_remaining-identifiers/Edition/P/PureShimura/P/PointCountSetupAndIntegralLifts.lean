/- Reading edition
Relates weight-lower-triangular and filtered matrices, characterizes units by valuation,
and lifts points with invertible derivative Jacobian into the integral ring for point
counting hypotheses.
-/

import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.R.ReductiveStructureReductionStatements
import P.PureShimura.P.PolynomialCongruencesAgainstSpecialPoints
import P.PureShimura.A.AdicEtaleLiftingAndBlockTriangularity
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Finset Datum2 PureShimura2.L Complex
open normProduct (Frame GaussianRayAgreement Over IsBoundedIsogeny translateWitt ratMatrixToComplex)
open LatticeModel (Environment IsLiftedFrobeniusMatrix IsPrimrecBoundedIndex IsLiftCompatible HasIndexFactorization AsympMonotone isWeightTriangular isLatticeAutomorphism isGaugeCompatible)

variable {D : Datum2} {y : Vec2 D.n ℝ}
section
variable {s : normProduct.GradedPairingData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def adTwistMatrix (s : normProduct.GradedPairingData) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : Vec2 D.n ℝ) : SquareMatrix s.N ℂ := ad s.L ℂ (E *ᵥ (I • permutationTags y))
theorem traceOrthogonal {u v : Vec2 s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ killingMatrix2 s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.inducedMap a j i (left_ne_zero_of_mul z)
    have := s.inducedMap b i j (right_ne_zero_of_mul z)
    omega)
  simp [killingMatrix2, this]
variable (F : Frame s y E)
include F
theorem exists_mulVec_eq (v : Vec2 s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem mul_right_cancel_of_surj {A B : SquareMatrix s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := exists_mulVec_eq F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem adTwist_mulVec_comm (z : Vec2 D.n ℂ) : adTwistMatrix s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • permutationTags y) *ᵥ z := by rw [mulVec_mulVec, adTwistMatrix, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : Vec2 D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : Vec2 s.N ℂ) : (adTwistMatrix s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := exists_mulVec_eq F v
  have : D.pm y * ad D.L ℂ (I • permutationTags y) = D.pm y := by
    rw [ad_smul, pm, complexAdjoint, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, ad_complex_cube (PrimeFiltrationFamily.mem_period_points_of_mem_domain hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [adTwist_mulVec_comm F, ← row F h, mulVec_mulVec z, this, row F h]
theorem coord_zero_of_ad_filtered {Z : Vec2 s.N ℂ} (f : Filtration2 s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, adTwistMatrix, ad_mul_vec_antisymm, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, complexAdjoint, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mulVec_self]
theorem intervalGrading (k : (killingMatrix2 s.L ℚ).det ≠ 0) : respectsWeights s.w (adTwistMatrix s E y) := fun i j l => by
  have nd : ∀ u : Vec2 s.N ℂ, (∀ v, u ⬝ᵥ killingMatrix2 s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := killingMatrix2 s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := killing_ad_mulVec_left (L := s.L) (E *ᵥ (I • permutationTags y))
  change ∀ u v, (adTwistMatrix s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ killingMatrix2 s.L ℂ *ᵥ adTwistMatrix s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (adTwistMatrix s E y *ᵥ adTwistMatrix s E y *ᵥ v - adTwistMatrix s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := exists_mulVec_eq F v
    have : ad D.L ℂ (I • permutationTags y) * ad D.L ℂ (I • permutationTags y) - ad D.L ℂ (I • permutationTags y) = (2 : ℂ) • D.bracket2 y := by
      rw [ad_smul, bracket2, complexAdjoint, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [adTwist_mulVec_comm F, adTwist_mulVec_comm F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : Vec2 s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show adTwistMatrix s E y i j = (adTwistMatrix s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (adTwistMatrix s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact traceOrthogonal fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (adTwistMatrix s E y *ᵥ adTwistMatrix s E y *ᵥ Pi.single j 1 + adTwistMatrix s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact traceOrthogonal fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p) {R : Type} [CommRing R]
abbrev primeIdeal3 : Ideal e.W := Ideal.span {(p : e.W)}
structure PointCountHypotheses : Prop where
  levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction
  hBoundedFibers3 : LatticeModel.boundedFiberWitnesses
  c2 : F.hTwoLeC
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, normProduct.Lift a φ) ∧ ∀ φ, normProduct.Lift a φ → ∀ x G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G → IsLiftCompatible p e.H (e.selectCoordinateBlock a φ) e.frobeniusOnValuationRing x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, normProduct.Lift a φ → ∀ x, ∃ G, IsLiftCompatible p e.H (e.selectCoordinateBlock a φ) e.frobeniusOnValuationRing x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, normProduct.Lift a φ → ∀ x G, IsLiftCompatible p e.H (e.selectCoordinateBlock a φ) e.frobeniusOnValuationRing x G → HasIndexFactorization p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, normProduct.Lift a φ → ∀ x x' Y, IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock a φ) (primeIdeal3 e) x x' Y →
    FiniteGrowthAlgebra.EntrywiseCongrMod (primeIdeal3 e) Y 1 ∧ (isWeightTriangular e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, normProduct.Lift a φ → normProduct.Lift b φ' → normProduct.Flat a b η Γ → ∀ x x' Y Y',
    IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock a φ) (primeIdeal3 e) x x' Y → IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock b φ') (primeIdeal3 e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem hyperUltrafilter (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (hBoundedFibers3 : LatticeModel.boundedFiberWitnesses) (c2 : F.hTwoLeC) (ok : LatticeModel.frobeniusLiftsExist) (ty : LatticeModel.UniqueFrobeniusLift) (nat : LatticeModel.TransportNaturalUnderChartMaps) (fb : LatticeModel.factorization3) (hgZero2 : LatticeModel.HasInvariantPlacementSize) :
    LatticeModel.forAllLargePrimeData fun e _ => PointCountHypotheses e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := hgZero2 _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, hPadProp, -⟩ := hBoundedFibers3.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : LatticeModel.isChartPlace p (primeIdeal3 e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    exists_divided_power_sequence hp (by omega) pad.2⟩
  refine ⟨levelSubgroupEtaleReduction_holds, hBoundedFibers3, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad hPadProp u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad hPadProp).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad hPadProp).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have hRefl : AsympMonotone (primeIdeal3 e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x hRefl
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ hRefl u)).trans (mul_one _).symm)
    have ex : LatticeModel.ex e.H ((p : e.W) • (0 : Vec2 e.s.N e.W)) = 1 := by simp [LatticeModel.ex, ad_zero]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨hRefl, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [isGaugeCompatible, Environment.selectCoordinateBlock, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem weightLowerTriangular_iff_filtered {G : SquareMatrix e.s.N R} : isWeightTriangular e.H e.μ G ↔ Filtration2 e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem isUnit_iff_valuation_ge_one {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.hMemIff14 _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.hMemIff14 _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem valuation_lt_one_iff8 {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.hMemIff14]
theorem exists_integral_lift_of_unit_jacobian (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (hBoundedFibers3 : LatticeModel.boundedFiberWitnesses) {M : ℕ} (a : GaussianRayAgreement e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (hIndexJ : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, hEntrywise⟩, pad, -, -, -, -, hOutputProp, -⟩ := hBoundedFibers3.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (isUnit_iff_valuation_ge_one e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (isUnit_iff_valuation_ge_one e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.hMemIff14 _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, intervalProjection2, -⟩ := a.intervalProjection2
  obtain ⟨s, hInterval⟩ := exists_finite_generators_of_etale intervalProjection2
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := exists_fg_ideal_approximation (levelSubgroupEtaleReduction_holds p _ _ a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (hOutputProp z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (hEntrywise.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un hInterval hIndexJ hf
  obtain ⟨ρ, hRhoLt, hRhoNonneg, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.add7 _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.hMemIff14 _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg hRhoNonneg n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le hRhoNonneg) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.hMemIff14 _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k hRhoLt
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.RealRootApproximation.add_lt_of_lt_of_lt e.v.add7 ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem exists_frobenius_compatible_eval (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (hBoundedFibers3 : LatticeModel.boundedFiberWitnesses) : IntegralLiftsFromUnitDet := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => exists_integral_lift_of_unit_jacobian e levelSubgroupEtaleReduction_holds hBoundedFibers3 a⟩

end PureShimura2.hasTranslationInvariantSize
