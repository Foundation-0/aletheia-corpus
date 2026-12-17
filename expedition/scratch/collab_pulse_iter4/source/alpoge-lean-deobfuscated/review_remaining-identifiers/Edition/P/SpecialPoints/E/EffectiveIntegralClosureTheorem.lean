/- Reading edition
Constructs linear projection coefficients from Hilbert growth bounds and combines
denominator estimates with effective integral-closure generators to prove the uniform
homogeneous integral-quotient bound with an iterated Ackermann degree function.
-/

import P.SpecialPoints.E.EffectiveIntegralClosureSpan
import P.SpecialPoints.H.HomogeneousIntegralClosureBounds
import P.SpecialPoints.I.IntegralClosureBoundStatement
import P.PureShimura.B.BoundedPrimitiveElementDerivatives
import P.PureShimura.A.AutomorphicIntegralNormalization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.IsPlaneNorm
open MvPolynomial PureShimura2.W PureShimura2.W.Closure4 PureShimura2.ModelValuationsAndHeights.A PureShimura2.SubdataAndModularForms.FieldPredicate2
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (CoordinateRing5 Y 1 z)]

theorem exists_linear_proj_coeffs (hd : DegreeBound4 Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, hNLeMul3 Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => toCoordinateRing4 Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, hFSpec, f1, -, f2⟩ := count2 hd 1 (fun o => o.elim (X i) (ignoreExtra M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (weighted_homogeneous_intComb 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from weights_one_eq_one] at f1
    have := aeval_option_map_eq_zero (toCoordinateRing4 Y 1 z) (toCoordinateRing_eq_zero_iff.2 f2)
    simp only [map_closure2] at this
    exact ⟨F, hFSpec, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [ignoreExtra, someCoordinateClass, L] using s j

theorem exists_homogeneous_denominator (hd : DegreeBound4 Y 1 z e Δ) {γ : Fin (e + 1) → CoordinateRing5 Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (hPowLe45 : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ toCoordinateRing4 Y 1 z D ≠ 0 ∧
      ∀ x, (survives (toCoordinateRing4 Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        gammaLower (toCoordinateRing4 Y 1 z) (T a) D) ∧ x = survives (toCoordinateRing4 Y 1 z) (∑ a, T a * c a) / survives (toCoordinateRing4 Y 1 z) D := by
  obtain ⟨a, nn⟩ := exists_linear_proj_coeffs hd
  let _ := (aeval (someCoordinateClass Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (CoordinateRing5 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (CoordinateRing5 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependent_and_minpoly _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (CoordinateRing5 Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (CoordinateRing5 Y 1 z) := .of_surjective (toCoordinateRing4 Y 1 z) cone_hom_surjective
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (CoordinateRing5 Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (CoordinateRing5 Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := kerFixedField (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => toCoordinateRing4 Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, hHSpec, hCoordWeight⟩ := squareZeroMap hd _ hγ 1 (L (replaceNoneCoord a b)) (fun o => by rw [weights_one_eq_one]; exact linearForm_isHomogeneous_one3 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (toCoordinateRing4 Y 1 z (L (replaceNoneCoord a b) none)) = toCoordinateRing4 Y 1 z (aeval (L (replaceNoneCoord a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (toCoordinateRing4 Y 1 z (L (replaceNoneCoord a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (survives (toCoordinateRing4 Y 1 z) (L (replaceNoneCoord a b) none)) rfl
  have hIntegral := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (toCoordinateRing4 Y 1 z (L (replaceNoneCoord a b) none))
  have ir := minpoly.irreducible hIntegral
  have z0 := (tr H).trans ((hCoordWeight H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic hIntegral) hHSpec.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd hIntegral z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (toCoordinateRing4 Y 1 z (L (replaceNoneCoord a b) none)))
    rw [← hF]
    exact map_dvd _ ((hCoordWeight F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (survives (toCoordinateRing4 Y 1 z) (L (replaceNoneCoord a b) none)) = survives (toCoordinateRing4 Y 1 z) (aeval (L (replaceNoneCoord a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, survives (toCoordinateRing4 Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (CoordinateRing5 Y 1 z) _) (comp_aeval_apply _ (toCoordinateRing4 Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (CoordinateRing5 Y 1 z) _ g).symm
  have no := integral_coeffs_mem_bounded_span (b := (ack 5)^[7] R) (survives (toCoordinateRing4 Y 1 z) (L (replaceNoneCoord a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    hHSpec.mon ir (by rw [hHSpec.deg]; omega) (fun i => (hHSpec.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (frac_map_eq_zero_iff.2 ((hCoordWeight H).2 dvd_rfl))) le_rfl
  rw [← optionEquivLeft_pderiv_none5, t2] at hb no
  refine ⟨n - 1, by omega, _, aeval_linearForm_isHomogeneous (replaceNoneCoord a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [weights_one_eq_one, mul_one, IsHomogeneous] using hHSpec.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((hCoordWeight _).1 e0)
    have h2 := (hHSpec.deg ▸ hHSpec.pos).ne'
    rw [optionEquivLeft_pderiv_none5] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := CoordinateRing5 Y 1 z) x
    ⟨p.map (toCoordinateRing4 Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (replaceNoneCoord a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_aeval_linear_le2 (fun j => linearForm_isHomogeneous_one3 a _) _).trans ((w t).2.2 i)) (((linearForm_isHomogeneous_one3 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq hHSpec.deg
    omega
  · obtain ⟨q, hBounded, hIsFormula⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, hBounded.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using hIsFormula
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem homog_integral_closure_bound : integralFractionGeneratorBounds fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z hPrimeIdeal hd ⟨M, ind⟩
  have : IsDomain (CoordinateRing5 Y 1 z) := cone_ring_isDomain hPrimeIdeal (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, hDeltaPos, D, d, d0, h⟩ := exists_homogeneous_denominator (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((algebraicIndependent_iff2 (g := L fun p => M p.1 p.2) (linearForm_isHomogeneous_one3 _)).2 (by
    simp only [eval_linearForm2]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ transport2 Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, hDeltaPos, d, by simpa using mt (cone_hom_eq_zero_iff_of_weightedHom d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : toCoordinateRing4 Y 1 z Q ≠ 0 := fun c => q₀ ((cone_hom_eq_zero_iff_of_weightedHom hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := exists_homog_integral_quot_decomp (fun P => vanishes_iff_zero_on_closure) smul_mem_polynomialClosure d d0 h hP hQ q0 ((isIntegralQuot_iff_exists_monic q0).2 ⟨H, h1, cayley_eq_iff.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [eval_smul_of_isHomogeneous11 hP, eval_smul_of_isHomogeneous11 hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((liftData7.hScale9 (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, hIterAckFour, hIterAckFive⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (isIntegralQuot_iff_exists_monic d0).1 hIterAckFive
    refine ⟨a1.trans ?_, a2, a3, hIterAckFour, PureShimura2.ModularFunctionBounds.GradedRelations.hint g1 fun y hy l hl => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((two_pow_le_ack 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (scaleRoots_eval_relation (eval (l • z y)) G (T a) D (by rw [eval_smul_of_isHomogeneous11 d]; exact mul_ne_zero (pow_ne_zero _ hl) hy.2)).1
        (vanishes_iff_zero_on_closure.1 g2 _ (zc y hy.1 l))
      rwa [eval_smul_of_isHomogeneous11 d, eval_smul_of_isHomogeneous11 hIterAckFour, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hl), mul_div_assoc] at this
  · have := vanishes_iff_zero_on_closure.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end PureShimuraBounds2.K.IsPlaneNorm
