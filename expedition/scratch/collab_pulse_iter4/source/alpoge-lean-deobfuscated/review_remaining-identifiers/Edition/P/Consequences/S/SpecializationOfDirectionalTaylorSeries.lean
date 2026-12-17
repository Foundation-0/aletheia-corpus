/- Reading edition
Restricts a Taylor series homomorphism to the specialization subring and evaluates its
coefficients to obtain a formal series satisfying a directional differential equation.
-/

module
public import P.Consequences.E.EvaluationVanishingChainSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

private lemma val_eq_phi_of_mem {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold RationalPoint2.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma aeval_projectiveForm_map_subtype {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : RationalPoint2 L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (projectiveForm2 z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [projectiveForm2, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [val_eq_phi_of_mem z]
  rfl

private lemma powerSeries_map_derivative {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma sum_derivation_apply7 {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}
  {y : K} {H : ℝ} {q : 𝓑.Index2 → points2 F K} {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)}
  {z : RationalPoint2 P.L F}

private lemma basis_function_mem_point {j : 𝓑.Index2} (hq : IsGoodPoint 𝓑 y H (q j)) (b : 𝓑.Index2) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma coordinateDerivation_mem (hq : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hn : IsAdmissiblePointFamily 𝓑 q)
    (hz : CompatibleSpecialization P z (Sum.elim q Empty.elim)) (a : 𝓑.Index2) {f : P.L} (hf : f ∈ z.A) :
    coordinateDerivation P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = residueValue (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (basis_function_mem_point (hq j) b)
  let coordMatrix : Matrix 𝓑.Index2 𝓑.Index2 z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => coordinateValue P (.inl j) b) = z.A.subtype.mapMatrix coordMatrix := by
    ext j b
    rfl
  have hDetEqMinor : (Matrix.of fun j b => coordinateValue P (.inl j) b).det = (coordMatrix.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have hDetValNeZero : z.val (coordMatrix.det : P.L) ≠ 0 := by
    rw [val_eq_phi_of_mem, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coordMatrix]
    rw [← val_eq_phi_of_mem z]
    exact (hmem j b).2
  have hinv : ((coordMatrix.det : P.L))⁻¹ ∈ z.A := hz.inv _ coordMatrix.det.2 hDetValNeZero
  have hentry : ∀ a' j, (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, hDetEqMinor, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (coordMatrix.adjugate a' j).2
  rw [coordinateDerivation, sum_derivation_apply7]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.bounded_images_form_sublattice _ f hf)

private abbrev regularCoefficientSubring (z : RationalPoint2 P.L F) : Subring (MvPolynomial 𝓑.Index2 P.L) :=
  (MvPolynomial.map (σ := 𝓑.Index2) z.A.subtype).range

omit [NumberField F] in
private lemma coeff_mem_of_regular {p : MvPolynomial 𝓑.Index2 P.L} (hp : p ∈ regularCoefficientSubring z)
    (β : 𝓑.Index2 →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma constant_mem_regularCoefficientSubring {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.Index2 P.L) ∈ regularCoefficientSubring z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma directionalDerivation_mem_regularCoefficientSubring (hq : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hn : IsAdmissiblePointFamily 𝓑 q)
    (hz : CompatibleSpecialization P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.Index2 P.L}
    (hp : p ∈ regularCoefficientSubring z) : directionalDerivation P p ∈ regularCoefficientSubring z := by
  rw [directionalDerivation]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := coordinateDerivation_mem hq hn hz a (coeff_mem_of_regular hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma taylorCoeff_mem_regularCoefficientSubring (hq : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hn : IsAdmissiblePointFamily 𝓑 q)
    (hz : CompatibleSpecialization P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    taylorCoeff P f m ∈ regularCoefficientSubring z := by
  have hIterateMem : ∀ n, (directionalDerivation P)^[n] (MvPolynomial.C f) ∈ regularCoefficientSubring z := by
    intro n
    induction n with
    | zero => exact constant_mem_regularCoefficientSubring hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact directionalDerivation_mem_regularCoefficientSubring hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [taylorCoeff, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (constant_mem_regularCoefficientSubring hfac) (hIterateMem m)

private lemma exists_restricted_taylorHom (hq : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hn : IsAdmissiblePointFamily 𝓑 q)
    (hz : CompatibleSpecialization P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.Index2 P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = taylorCoeff P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.Index2 z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.Index2 z.A) →+* PowerSeries (MvPolynomial 𝓑.Index2 P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, taylorCoeff P f m ∈ regularCoefficientSubring z := taylorCoeff_mem_regularCoefficientSubring hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem specialized_directional_taylor_series : SpecializedTaylorSeriesExistence := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, hTestPoly, hTestSpec⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := exists_restricted_taylorHom hq hn hz T hTestPoly
  set ev : MvPolynomial 𝓑.Index2 z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← hTestPoly, ← hT', PowerSeries.coeff_map,
      aeval_projectiveForm_map_subtype]
    rfl
  · have hfl : ∀ a, coordinateDerivation P a (f : P.L) ∈ z.A := fun a => coordinateDerivation_mem hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have hDerivT3 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.Index2 P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (coordinateDerivation P a g) := hTestSpec
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.Index2) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.Index2 z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [powerSeries_map_derivative, hT', hDerivT3, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← powerSeries_map_derivative, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end ArithmeticResults.Curves2
