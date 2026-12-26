/- Reading edition
Defines the subalgebra of matrix pairs intertwined by φ and proves its closure lemmas.
Shows that subdomain embeddings carry adjoint actions, complex structures, flows and
automorphy factors along φ y + z.
-/

import P.PureShimura.R.ReductionSectionIntertwining
import P.PureShimura.A.AutomorphismComponentClosedness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A Filter Topology
open NormedSpace (exp)
open W (FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (liftToGenericFiber E base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : SquareMatrix a R} {B : SquareMatrix b R}
def intertwinerSubalgebra (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (SquareMatrix a R × SquareMatrix b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem inv_intertwine2 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem intertwines_one2 : (1 : SquareMatrix a R) * φ = φ * (1 : SquareMatrix b R) := (intertwinerSubalgebra φ).one_mem
theorem intertwines_smul (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem mul_intertwine3 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (intertwinerSubalgebra φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem intertwines_add {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem intertwines_sub {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem intertwines_sq (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact mul_intertwine3 h h
theorem intertwines_mulVec (h : A * φ = φ * B) (v : Vec2 b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem exists_pth_power_decomp [CharZero R] {D : Datum2} (l : Vec2 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : Vec2 D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ killingMatrix2 D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, eq_zero_of_ad_eq_zero D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [ad_mul_vec_antisymm, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, killing_ad_mulVec_left, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem exp_mem_subalgebra {a b : ℕ} {A : SquareMatrix a ℝ} {B : SquareMatrix b ℝ} (S : Subalgebra ℝ (SquareMatrix a ℝ × SquareMatrix b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem exists_iterated_contraction {n : ℕ} (Z : Vec2 n ℂ) : ∃ u v, Z = permutationTags u + I • permutationTags v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def placeDividesInt {n : ℕ} (G : ℝ → SquareMatrix n ℂ) (A : SquareMatrix n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : SquareMatrix n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem hasDerivAt_det_trace {n : ℕ} {M : ℝ → SquareMatrix n ℂ} {A : SquareMatrix n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem hasDerivAt_det_restricted_flow {n : ℕ} {G : ℝ → SquareMatrix n ℂ} {A P M : SquareMatrix n ℂ} (d : placeDividesInt G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (liftToGenericFiber P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  hasDerivAt_det_trace (by rw [d.1, one_mul, EntrywiseAnalyticAt.P.liftToGenericFiber_eq_one e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem constantLift {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem exp_isOneParamSubgroup {n : ℕ} (A : SquareMatrix n ℝ) : placeDividesInt (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => scaleFactor5.SpanProjection.hDist7 A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : Vec2 D.n ℝ} {q : ℝ} {x y : Vec2 H.n ℝ}
theorem hasDerivAt_pointMap_along_flow {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {G : ℝ → SquareMatrix D.n ℂ} {Z : Vec2 D.n ℂ} (d : placeDividesInt G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.idx5 (G t) y) (-(I / 2) * (permutationTags D.y₀ ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := EntrywiseAnalyticAt.P.chart2 bounded_frobenius_prime_holds domain_automorphism_properties3 hy
  simp only [EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift]
  convert hasDerivAt_det_restricted_flow d (by rw [e, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain, e, killing_eq_trace_ad_mul]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.complexAdjoint D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((killingMatrix2 D.L ℂ)⁻¹ * M).trace) (show (D.complexAdjoint D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * killingMatrix2 D.L ℂ =
      -(killingMatrix2 D.L ℂ * (ad D.L ℂ W * D.complexAdjoint D.y₀ ^ 2)) by
        simp only [Datum2.complexAdjoint, sq, transpose_mul, mul_assoc, ad_transpose_killing, EntrywiseAnalyticAt.P.mul_mul_of_mul_eq (ad_transpose_killing _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [Datum2.bracket2, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [Datum2.complexAdjoint]; ring

structure IsEquivariantEmbedding2 (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : Vec2 D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  matrixCentralizer : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  killingMatrix2 : φᵀ * killingMatrix2 D.L ℝ * φ = q • killingMatrix2 H.L ℝ
theorem complexMatrix_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace IsEquivariantEmbedding2
variable (h : IsEquivariantEmbedding2 H D φ z q)
include h
theorem domainActionMatrix (x : Vec2 H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [ad_mul_vec_antisymm, mulVec_mulVec, h.matrixCentralizer, zero_mulVec, neg_zero]
theorem ad_affine_intertwines (y : Vec2 H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [ad_add, Matrix.add_mul, h.hom, h.matrixCentralizer, add_zero]
theorem ad_complexified_intertwines (Z : Vec2 H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ permutationTags z = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_iterated_contraction Z
  have r : ∀ x, ad D.L ℂ (permutationTags (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (permutationTags x) ∧ ad D.L ℂ (permutationTags (φ *ᵥ x)) *ᵥ permutationTags z = 0 :=
    fun x => ⟨by rw [ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, h.hom], by rw [ad_complexify, ← complexify_mulVec2, h.domainActionMatrix, complexify_eq_linear, map_zero]⟩
  rw [mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, ← complexify_mulVec2, ← complexify_mulVec2, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨intertwines_add (r u).1 (intertwines_smul I (r v).1), by simp⟩
theorem complexAdjoint (y : Vec2 H.n ℝ) : D.complexAdjoint (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.complexAdjoint y := by
  rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, h.ad_affine_intertwines]
theorem adjoint_annihilates_partner (y : Vec2 H.n ℝ) : D.complexAdjoint (φ *ᵥ y + z) *ᵥ permutationTags z = (0 : ℂ) • permutationTags z := by
  rw [complexAdjoint_complexify, ad_add, add_mulVec, h.domainActionMatrix, ad_mulVec_self, add_zero, complexify_eq_linear, map_zero, zero_smul]
theorem pm (y : Vec2 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  intertwines_smul _ (intertwines_sub (intertwines_smul I (h.complexAdjoint y)) (intertwines_sq (h.complexAdjoint y)))
theorem bracket2 (y : Vec2 H.n ℝ) : D.bracket2 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.bracket2 y := by
  rw [Datum2.bracket2, Datum2.bracket2, ← neg_smul, ← neg_smul]
  exact intertwines_smul _ (intertwines_add (intertwines_smul I (h.complexAdjoint y)) (intertwines_sq (h.complexAdjoint y)))
theorem e2 (Z : Vec2 H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  intertwines_add (intertwines_add intertwines_one2 (h.ad_complexified_intertwines Z).1) (intertwines_smul _ (intertwines_sq (h.ad_complexified_intertwines Z).1))
omit h in
theorem complexify_affine_map (y : Vec2 H.n ℝ) : permutationTags (φ *ᵥ y + z) = φ.map ofReal *ᵥ permutationTags y + permutationTags z := by rw [← complexify_mulVec2, complexify_eq_linear, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := inv_intertwine2 (intertwines_add (mul_intertwine3 (h.pm x) (h.pm y)) (mul_intertwine3 (intertwines_sub intertwines_one2 (h.pm x)) (intertwines_sub intertwines_one2 (h.pm y))))
    (((bounded_frobenius_prime_holds D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((bounded_frobenius_prime_holds H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Datum2.co, Datum2.co, complexify_affine_map, mulVec_add, (projectors_on_eigenvector (h.adjoint_annihilates_partner x)).1, intertwines_mulVec (h.pm x), mulVec_smul, ← intertwines_mulVec k]
  simp
theorem complexify_injective3 : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem translateWitt {g : SquareMatrix D.n ℂ} {g' : SquareMatrix H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ permutationTags z = permutationTags z) (hy : y ∈ H.X) :
    movesTo D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ movesTo H g' x y := by
  rw [movesTo, movesTo, complexify_affine_map, complexify_affine_map, mulVec_add, f, add_sub_add_right_eq_sub, intertwines_mulVec e, ← mulVec_sub, intertwines_mulVec (h.bracket2 y), h.complexify_injective3.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem killing_pairing_scales (y : Vec2 H.n ℝ) (Z : Vec2 H.n ℂ) : permutationTags (φ *ᵥ y + z) ⬝ᵥ PureShimura2.killingMatrix2 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (permutationTags y ⬝ᵥ PureShimura2.killingMatrix2 H.L ℂ *ᵥ Z) := by
  have k : permutationTags z ⬝ᵥ PureShimura2.killingMatrix2 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    exists_pth_power_decomp ((dotProductBilin ℂ ℂ (permutationTags z)).comp ((PureShimura2.killingMatrix2 D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change permutationTags z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← intertwines_mulVec (h.ad_complexified_intertwines u).1, ← neg_eq_zero, ← killing_ad_mulVec_left, (h.ad_complexified_intertwines u).2, zero_dotProduct]) Z
  rw [complexify_affine_map, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, killing_complexify, killing_complexify,
    ← transpose_map, ← complexMatrix_mul, ← complexMatrix_mul, h.killingMatrix2, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem holomorphic (k : ModelDimensionFormula) {f : Vec2 D.n ℝ → ℂ} (a : D.IsHolomorphicAtIdentity f) : H.IsHolomorphicAtIdentity fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ base_point_mem_domain)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co base_point_mem_domain hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co base_point_mem_domain hx))⟩
theorem polynomialGrowthFunctions (k : ModelDimensionFormula) {f : Vec2 D.n ℝ → ℂ} (a : f ∈ D.polynomialGrowthFunctions) : (fun y => f (φ *ᵥ y + z)) ∈ H.polynomialGrowthFunctions := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.holomorphic k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem channelSide : IsEquivariantEmbedding2 H (EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) φ z q := ⟨h.hom, h.matrixCentralizer, fun y hy => (EntrywiseAnalyticAt.P.rebased_domain_eq _).ge (h.mem y hy), h.inj, h.killingMatrix2⟩

variable (cn : ProjectiveThetaImageInvariance) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (exists_fourth_roots : b * q = a)
include cn bs exists_fourth_roots
theorem automorphy_factor_pow_eq {G : ℝ → SquareMatrix D.n ℂ} {G' : ℝ → SquareMatrix H.n ℂ} {Z : Vec2 H.n ℂ} (d : placeDividesInt G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : placeDividesInt G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, isAutomorphismMatrix D (G t) ∧ isAutomorphismMatrix H (G' t) ∧ ∃ y, movesTo H (G' t) x y ∧
      movesTo D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.idx5 (G 1) (φ *ᵥ x + z) ^ b = H.idx5 (G' 1) x ^ a := by
  have := constantLift (ψ := fun t => D.idx5 (G t) (φ *ᵥ x + z) ^ b / H.idx5 (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.idx5 (G t) (φ *ᵥ y + z) ^ b / H.idx5 (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := EntrywiseAnalyticAt.P.matrixPointMap_one cn r'.1
    convert ((hasDerivAt_pointMap_along_flow r.1 d).fun_pow b).fun_div ((hasDerivAt_pointMap_along_flow r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co base_point_mem_domain r'.1]; exact h.e2 _
    rw [intertwines_mulVec (inv_intertwine2 k (EntrywiseAnalyticAt.P.chart2 bounded_frobenius_prime_holds domain_automorphism_properties3 r.1).1.1 (EntrywiseAnalyticAt.P.chart2 bounded_frobenius_prime_holds domain_automorphism_properties3 r'.1).1.1), bs, h.killing_pairing_scales, d.1, d'.1, e,
      EntrywiseAnalyticAt.P.matrixPointMap_one cn r.1, show (a : ℂ) = b * q by exact_mod_cast exists_fourth_roots.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, EntrywiseAnalyticAt.P.matrixPointMap_one cn hx, EntrywiseAnalyticAt.P.matrixPointMap_one cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end IsEquivariantEmbedding2
end PureShimura2.ModularFunctionBounds.logDisc
