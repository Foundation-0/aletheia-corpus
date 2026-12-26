/- Reading edition
Uses centered valuations, derivation compatibility and uniqueness of valuations on general
type fields to show that automorphisms lifting the same inertia element and fixing
coordinate ratios coincide.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.G.GaloisInvariantReductionCharts
import P.Varieties.H.HomogeneousCoordinateAlgebraIsomorphism
import P.Varieties.R.ReductionFrameConsequence
import P.Varieties.I.IntegralInputFromDirections
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.D
open MvPolynomial IntermediateField Set Matrix SmoothHypersurfaces2 ProjectiveVarieties2.B ProjectiveVarieties2.B.ValuationExtension7 BirationalCase2
namespace FieldTower
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem exists_fin_transcendenceBasis2 (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem exists_twisted_model_point (hMoveLaws : MoveLaws) (hMoveTransfer : CanonicalMoveTransfer) (lw : W.SmoothnessLaws) {T : Finset K} {I : Ideal (Poly2 N K)} (hGood21 : ProjectiveFiniteness.IsAdmissibleVariety n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : IsHomogeneousGenericPoint (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (Poly2 N K)) (z : Fin N → R) (l : Fin N), importedIsModel n d 0 0 J ∧ SmoothCase2.ImportedIsSmooth n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint J x → GT.GeneralType2 K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, hComapGood⟩ := hGood21.2.2.2 O hT
  have m := (hMoveTransfer N n 0 0 K I g).2 d ⟨hGood21.2.1, hGood21.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (hGood21.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (hMoveLaws N K I g).1, ← mul_inv_cancel g, ← (hMoveLaws N K I g).2.2.1, (hMoveLaws N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := isFunctionField_mulVec hMoveLaws f
  replace k := embed2 (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 hGood21.1).2.2 inferInstance)⟩
  have hyNe : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, hComapGood, fun R _ _ x f => hGood21.2.2.1 R _ (isFunctionField_mulVec hMoveLaws f), inv_mul_cancel₀ hyNe, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [Homogenize3.aeval_smul_of_isHomogeneous22 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hyNe))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ hyNe]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem value_group_and_residue_action {O : ValuationSubring Ω} {J : Ideal (Poly2 N O)} {y : Fin N → R} {V : ValuationSubring R} (g : IsCenteredValuation J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : ActsTriviallyOnResidueField O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : Poly2 N O) r, f.IsHomogeneous r → f ∉ specialSaturation J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, valuation_sub_lt_one_of_fixes hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, hz0Mem, hz0Eq⟩ := (valuation_eq_one_iff8 V).1 z
    rw [← map_inv₀] at hz0Eq
    exact (valuation_eq_one_iff8 O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 hz0Mem, (m _).1 hz0Eq⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end FieldTower
open FieldTower in
theorem inertia_lifts_agree_of_inputs : GeometricHypotheses → centeredValuationExists → derivationsPreserveValuation → uniqueValuationGeneralType → inertiaAutomorphismTrivial → inertiaLiftsAgree := by
  intro o ga hDerivVal ua tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β hGood21 hBoundBeta f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, hComapGood, hzSpec, one, fx, t, hz⟩ := exists_twisted_model_point o.move o.hEquationTransfer o.additionLawsExistIff hGood21 (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', hJSpec, -, one', fx', t', hz'⟩ := exists_twisted_model_point o.move o.hEquationTransfer o.additionLawsExistIff hBoundBeta (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := exists_reduction_over_field (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.additionLawsExistIff (fun _ => rfl) O m hComapGood one t hz
  obtain ⟨hScaledLe, hTagCapacity, hFirstCardLe⟩ := exists_reduction_over_field (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.additionLawsExistIff (fun _ => rfl) O m' hJSpec one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 hTagCapacity
  obtain ⟨hTrdeg, hGeneralType⟩ := ValuationExtension7.trdeg_and_generalType_baseChange o.gen o.field (reduction_frame_consequence o.toDirectionsIncluded o.toUniformBoundInputs o.patchData) (integral_input_of_directions o.toDirectionsIncluded o.toUniformBoundInputs) o.areaExport m hzSpec
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := exists_fin_transcendenceBasis2 hTrdeg
  obtain ⟨D, hD⟩ := (o.left_supplement_of_base Ω R (Homogenize3.fg_of_adjoin_ratios a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ hScaledLe hTagCapacity R z' hFirstCardLe
  obtain ⟨v, iA⟩ := value_group_and_residue_action g one i fx fun c => (h c).1
  obtain ⟨v', hvSpec⟩ := value_group_and_residue_action g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := ua n Ω R O (fun b => cond b V V') w D hD hGeneralType fun b => by
    cases b
    exacts [⟨g'.1, hDerivVal N n d 0 0 Ω O _ hScaledLe hTagCapacity R z' V' w D hFirstCardLe g' hD, v'⟩, ⟨g.1, hDerivVal N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, hu0Eq⟩ := (valuation_eq_one_iff8 O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (valuation_trans_symm_sub_lt_one iA hvSpec) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (valuation_eq_one_iff8 V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge hu0Eq)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end ProjectiveVarieties2.D
