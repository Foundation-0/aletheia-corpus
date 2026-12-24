/- Reading edition
Combines frame rigidity, norm bound, p-adic evaluation and expansion hypotheses with a
minimal Lie domain property to establish the isogeny translate implication statement.
-/

import P.PureShimura.F.FrameTranslatesAndCongruenceOrbits
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.L Filter Topology PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel
open Transfer4 (CoordDual digitIndex logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
section
variable {s : TaggedSlotIndex} {E E' : Frame2 s D} {q : SquareMatrix s.s.N ℂ} {Z : Vec2 s.s.N ℂ} {y : Vec2 D.n ℝ}
end
theorem isogenyTranslate_of_inputs (pd : ProductDatumExists) (inducedMap : ProductCompatibility3) (lp : productCompat) (ignoreExtra : positiveRepresentationTraceBounds) (minLie : F.MinimalLieDomainProperties) : isogenyTranslateImplication := fun ln normSqSum hLocAux pos li D C g selectionMatrix => by
  obtain ⟨c₁, h, pos⟩ := pos D C g selectionMatrix
  obtain ⟨c₂, -, li⟩ := li D C g selectionMatrix
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have hProj := ((p2 _ _ (((p2 U h l).2 _ (block_of_block_add (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have hProjAlt := ((p2 _ _ (((p2 U' h' l').2 _ (block_of_block_add (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := exists_scaled_of_blockBound_add (j := 1) s
  obtain ⟨Z', s', z⟩ := exists_scaled_of_blockBound_add (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 fact_prime.ne_zero)) z
  subst e1
  have hPLeft := (p2 U h l).1 M k y E a
  have hMulAssoc : h⁻¹ * E' * ratMatrixToComplex α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have hCancel : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := automorphism_of_two_frames (q := h'⁻¹ * h) (frame_isogeny_translate hPLeft b hMulAssoc) (by rw [hCancel]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_nilpotentCurve ln hPLeft s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : IsNilpotentFrameCurve e.toTaggedSlotIndex (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => translateWitt α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (productCoeff e.toTaggedSlotIndex · · (translateWitt α (w z))) hCancel (mulVec_smul _ z Z)).mp (product_coeff_mul (product_coeff_translate u b hMulAssoc) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, hKappa, f1⟩ := (normSqSum D C p e.v k₀ M wt m.1 m.2.1).2.1 x hProj
  obtain ⟨κ', f', hKappaPrime, hFPrime⟩ := (normSqSum D C p e.v k₀ M wt m.1 m.2.1).2.1 x' hProjAlt
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (hFPrime a)
  obtain ⟨v, hVEq⟩ := exists_eval_at_prime_pow hLocAux e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [hVEq]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [hVEq]) r'
  refine exists_congruence_of_theta_relations (C := C) pd inducedMap lp ignoreExtra minLie b m.1 m.2.1 hProj hProjAlt fun j P hPMem u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← isHomogeneous_eval_smul2 hPMem]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (translateWitt α (w z)) * C.θ M (translateWitt α (w z)) a.2 /
    C.θ 3 (translateWitt α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact taylorSeries_mul4 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x hProj)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero hKappa (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero hKappaPrime (pow_ne_zero _ (s2' a).1.2.1))))
end PureShimura2.TangentSymplecticCorrespondence.Q
