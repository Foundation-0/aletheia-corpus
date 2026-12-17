/- Reading edition
Combines Galois transport, stabilizer, fiber witness, Frobenius lift, field input, and
group structure hypotheses to prove the pair relation is compatible with Frobenius
twisting.
-/

import P.PureShimura.F.FrobeniusTwistFieldConstruction
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystallinePairRelationAxioms
import P.PureShimura.T.TransportPackageFromTopInputs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map inv_map pScaling_map)
open Witness (KeyAssumptions map24 transport_replace_frobenius_data map_span_p_le dividedPowerCond_span_prime selectedChart_withinBounds exists_frobeniusLift)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p M N L L' : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {y y' z z' : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ}
  {u u' v v' κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : GaussianRayAgreement e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : KeyAssumptions p e.H e.μ ⊤) (T : AuxiliaryBounds u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : TaggedIndex e e.v.σ τ')
include G
include h3
variable (fn : GaloisTransportOfHomomorphisms) (hAux45 : StabilizerFixesCentralizerModLevel) (c : M.Coprime p) {a a' b b' : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : AuxiliaryBounds u τ' ι) (T' : AuxiliaryBounds u' τ' ι') (hKappaMem6 : κ ∈ levelCongruenceSet D p 3)
include fn hAux45
include c T T' hKappaMem6
omit h3 G fn hAux45 c T T' hKappaMem6
theorem pair_relation_frobenius_twist (fn : GaloisTransportOfHomomorphisms) (hAux45 : StabilizerFixesCentralizerModLevel) (output : boundedFiberWitnesses) (hOrderAux : PowerSeriesLiftProperties) (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (grp : GroupStructureAndHeckeTori) (galoisConjugation_of_inputs : FrobeniusTransportCompatible) :
    PairRelationFrobeniusTwist := fun D 𝒞 g hArg => by
  obtain ⟨c1, -, K⟩ := Witness.core_structure_of_uniqueness ty nat hgZero2 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g hArg
  obtain ⟨bound, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D 𝒞 g hArg
  refine ⟨c1 + c2 + bound + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, hFirstTerm2, hKAddTwo, hLower⟩, ⟨k', hFirstTermPrime, hMulLe, hLeMulLeft⟩, st⟩ cP cQ => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace galoisConjugation_of_inputs := fun P => (galoisConjugation_of_inputs p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex)
  have h3 := K.hp.2
  simp only [pow_one] at galoisConjugation_of_inputs
  obtain ⟨τ', G⟩ := (exists_taggedIndex_pow h3 fn grp).1
  have bij := (output.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, strip_relation_map_frobenius hOrderAux bij 𝔞.ok⟩, rfl, rfl, ⟨_, map_sigma_mem (.inr rfl) hFirstTerm2, isWeightTriangular_map hKAddTwo e.σ.toRingHom,
    ?_⟩, ⟨_, map_sigma_mem (.inr rfl) hFirstTermPrime, isWeightTriangular_map hMulLe e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (galoisConjugation_of_inputs P P' cP).2.2.2.2 _ _ hLower
    rwa [Matrix.map_mul] at this
  · have := (galoisConjugation_of_inputs Q Q' cQ).2.2.2.2 _ _ hLeMulLeft
    rwa [Matrix.map_mul, lift_pair_map_frobenius] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, hA, ma', hSpec, hQWitness, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => mem_domain_of_inChart (inChart_of_onChart o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => mem_domain_of_inChart (inChart_of_onChart o.1))
  obtain ⟨b, ι, T⟩ := exists_field_construction2 h3 G (c.pow_left 2) hA m
  obtain ⟨b', ι', T'⟩ := exists_field_construction2 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, hPRelation, t1⟩ := exists_transferred_point G hOrderAux K T m hSpec t
  obtain ⟨Q₂, a2, hQRelation, t2⟩ := exists_transferred_point G hOrderAux K T' m' hQWitness t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := degreeBlock hOrderAux fact_prime r.scale2.1
  rw [lift_pair_map_frobenius, ← mul_supported _ (pow_comp_of_semiconj q N)] at t2
  have ψ' := adjusted_degree_field_transfer h3 G fn hAux45 (c.pow_left 2) T T' (levelSet_mul_mem hQWitness (levelSet_inv_mem h3 hSpec)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.hasActiveRole K r.of_boundedStrip.1 fun φ => map24 s (ty φ) (map_span_p_le s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, mul_supported _ s1, Matrix.map_mul (f := MvPowerSeries.map e.frobeniusOnValuationRing), Matrix.map_mul (f := MvPowerSeries.map e.frobeniusOnValuationRing),
    inv_map (bounded_det2 z), map_frobTwist q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((galoisConjugation_of_inputs P P' cP).1 _ _ hPRelation).1 e1, ((galoisConjugation_of_inputs Q Q' cQ).1 _ _ hQRelation).1 e2, T.m.2, T'.m.2, a1 ▸ levelSet_mul_mem m.1 hSpec,
    a2 ▸ levelSet_mul_mem m'.1 hQWitness, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end PureShimura2.LatticeModel.Y
