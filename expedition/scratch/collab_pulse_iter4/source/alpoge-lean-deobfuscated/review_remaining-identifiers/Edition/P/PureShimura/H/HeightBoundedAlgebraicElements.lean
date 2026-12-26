/- Reading edition
Controls denominators, Galois orbits and heights of elements algebraic over a
transcendence basis, bounding field degrees by orbit sizes and producing finitely many
generic points for prime ideals.
-/

import P.PureShimura.S.SmallPrimeLevelGaloisStructures
import P.Siegel.I.IntegralClosureOfTranscendenceBasis
import P.Siegel.T.TranscendenceInputAssembly
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.HeightBoundedAlgebraics
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 Siegel2.uniformHeightOrSubspace.encodedChartWitness
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness polyEval2 rat_poly_eval_eq_aeval polyEval_mem_of_gens_mem
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem exists_productCoeff_bound (f : MvPolynomial τ ℤ) : ∃ Y, productCoeff f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (HasPermutationExpansion.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((permutation_expansion_mono a (Nat.le_add_right x y)).add (permutation_expansion_mono b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, boundedPoly_mul a (poly_bound_X i)⟩
theorem small_mono31 {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : IsBoundedMonic p Y) (l : Y ≤ Y') : IsBoundedMonic p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => permutation_expansion_mono (h.2.2 k) l⟩
theorem exists_poly_eval_eq_zero {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ integralHull T) : ∃ p Y, IsBoundedMonic p Y ∧ ∀ i, p.eval₂ (intPolyEval T) (a i) = 0 := by
  choose q cartanForm_map_one complement_mul_add using fun i => mem_integral_hull_iff_integral.1 (h i)
  choose Y hY using fun k => exists_productCoeff_bound ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => cartanForm_map_one i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact permutation_expansion_mono (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using natConst_polyBounded (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (complement_mul_add i)
theorem exists_int_poly_eq_nat_mul (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, hyPos, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 hyPos, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem ratEval_map_intCast (g : MvPolynomial σ ℤ) : polyEval2 T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (polyEval2 T).comp (map (Int.castRingHom ℚ))) (g := intPolyEval T) (RingHom.ext_int _ _)
    fun i => by simp [intPolyEval]) g
theorem exists_common_denominator38 {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem exists_denominator_ratEval (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * polyEval2 T f ∈ (intPolyEval T).range :=
  (exists_int_poly_eq_nat_mul f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((ratEval_map_intCast g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem exists_nat_mul_mem_integralHull {a : L} (h : a ∈ integralClosureSubring T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ integralHull T := by
  obtain ⟨p, hp, e⟩ := mem_closure_iff_isIntegralElem.1 h
  obtain ⟨M, M0, hM⟩ := exists_common_denominator38 (Finset.range p.natDegree) _ fun k => exists_denominator_ratEval (T := T) (p.coeff k)
  refine ⟨M, M0, mem_ic_of_monic_root (p := (p.map (polyEval2 T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (aeval_mem _ (var_mem_integral_hull T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem copyIndex [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (BoxAuxIndex.projective_height_properties σ L T hT F).1 t
  obtain ⟨j, e⟩ := exists_extension5 hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (var_mem_rational_hull T i)).trans (h i)⟩
theorem exists_ringEquiv_of_minpoly_root {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (Siegel2.F.complex_extensions_and_independence (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure ControlAssignment (κ : Type) where
  n : ℕ
  K : Type
  [bounds_pull : Field K]
  [matrixCentralizer : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ integralHull x
  right_base_of_compatible_forms : ∀ i, M * x i ∈ (intPolyEval ξ).range
attribute [instance] ControlAssignment.bounds_pull ControlAssignment.matrixCentralizer ControlAssignment.ac

theorem exists_generic_point_of_prime4 {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : ControlAssignment κ, RingHom.ker (polyEval2 G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := exists_isAlgClosed_transcendenceBasis ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := BoxAuxIndex.exists_extension_of_integral_injective3 _ _ K g.toRingHom (polyEval2 x) g2 g1 hx.1
  have inj := injective_of_integral_comp_injective g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (Siegel2.F.complex_extensions_and_independence ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := copyIndex hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : polyEval2 (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := ringHom_ext2 fun i => polyEval_X i
  obtain ⟨M, M0, hM⟩ := exists_common_denominator38 Finset.univ _ fun i => exists_nat_mul_mem_integralHull (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (mem_closure_iff_isIntegralElem.2 (hψ ▸ isIntegralElem_comp ψ (g2 _)))
  obtain ⟨M', hMPrimeCond, hM'⟩ := exists_common_denominator38 (a := x) Finset.univ (intPolyEval fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : polyEval2 (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← polyEval_X (T := x) i, ← hψ]; rfl
    exact this ▸ exists_denominator_ratEval f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 hMPrimeCond, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (polyEval2 fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem ControlAssignment.mem_adjoin {κ : Type} (G : ControlAssignment κ) (i : κ) : G.ξ i ∈ integralClosureSubring G.x := mem_of_natCast_mul_mem2 G.pos (rational_hull_of_integral (G.int i))
theorem ControlAssignment.point2 {κ : Type} (G : ControlAssignment κ) {s : κ → ℂ} (h : RingHom.ker (polyEval2 G.ξ) ≤ RingHom.ker (polyEval2 s)) :
    ∃ p : integralClosureSubring G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := BoxAuxIndex.ext _ (integralClosureSubring G.x) ℂ ((polyEval2 G.ξ).codRestrict _ (polyEval_mem_of_gens_mem _ G.mem_adjoin (rat_mem_rational_hull _))) (polyEval2 s) (fun a =>
    isIntegralElem_of_comp_injective (i := (integralClosureSubring G.x).subtype) Subtype.val_injective ((mem_all_valuation_iff_integral (polyEval2 G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => polyEval_C (T := G.ξ) q ▸ hO _
      refine mem_rational_hull_iff.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.right_base_of_compatible_forms i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ aeval_mem O (fun i => polyEval_X (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [val_of_cleared_denominator p (G.mem_adjoin i), ← polyEval_X (T := s) i, ← hp]; exact congrArg p (Subtype.ext (polyEval_X i).symm)⟩

theorem finite_generic_specializations (noether_normalization2 : PrimeAvoidanceFiniteness) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (hCoordEq21 : ∀ s ∈ 𝒮, s o = ζ)
    (h : ControlAssignment κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (ControlAssignment κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : integralClosureSubring G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : ControlAssignment κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (polyEval2 G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (exists_generic_point_of_prime4 ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := exists_generic_point_of_prime4 P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := exists_ringEquiv_of_minpoly_root hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, hCoordEq21 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : ControlAssignment κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((ratEval_map_intCast _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((ratEval_map_intCast _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := noether_normalization2 _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (polyEval2 s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((ratEval_map_intCast _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).point2 (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem finrank_adjoin_le_orbit_card_pow (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[baseKernel T] L) i, g (x i) ∈ R) :
    Module.finrank (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := finiteDimensional_adjoin_range (K := baseKernel T) x
  rw [← AlgHom.card (baseKernel T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (exists_algEquiv_extending _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem indexWeight_le_orbit_card (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[baseKernel T] L, g a ∈ R) : indexWeight T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := finrank_adjoin_le_orbit_card_pow hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem relfinrank_bounds_of_orbit_card [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[baseKernel T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : IsBoundedMonic p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[baseKernel T] L) a, p.eval₂ (intPolyEval w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (intPolyEval w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : intPolyEval (fun i => g (w i)) = (g : L →+* L).comp (intPolyEval w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [intPolyEval]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem isBoundedAlgebraic_scaled_root (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : IsBoundedMonic p Y) (hPos35 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, IsBoundedAlgebraic T (ν * w i) Y) {a : L} (e : p.eval₂ (intPolyEval w) a = 0) : IsBoundedAlgebraic T (ν ^ Y * a) (scaledRootBound Y) := by
  simpa using isBoundedAlgebraic_scaled_root2 PolynomialCoefficientEstimates.weight_polynomial_matrix_bound everyAtom.denominator_clearing_bound3 hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 hPos35 hν hw zero_boundedAlgebraic (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem le_boundStep (Y : ℕ) : Y ≤ scaledRootBound Y := Nat.le_add_left _ _
theorem exists_finset_bounding_root_diffs (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : IsBoundedMonic p Y)
    (hq : IsBoundedMonic q Y) (hPos35 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, IsBoundedAlgebraic T (t i) Y ∧ t i ∈ baseKernel T) (hu : ∀ i, q.eval₂ (intPolyEval t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (intPolyEval u) a = 0 → ν ^ scaledRootBound Y * a ∈ integralHull T ∧
      ∀ b, p.eval₂ (intPolyEval u) b = 0 → IsBoundedAlgebraic T (ν ^ scaledRootBound Y * (a - b)) (scaledRootBound (scaledRootBound Y) + 1) ∧ ∀ g : L ≃ₐ[baseKernel T] L, g (ν ^ scaledRootBound Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, hWFst, hWSnd⟩ := relfinrank_bounds_of_orbit_card (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := relfinrank_bounds_of_orbit_card (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, hWSnd g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hPos35.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (intPolyEval u) a = 0 → IsBoundedAlgebraic T (ν ^ scaledRootBound Y * a) (scaledRootBound (scaledRootBound Y)) := fun a => isBoundedAlgebraic_scaled_root hT (small_mono31 hp (le_boundStep Y)) hPos35
    (le_two_pow_of_le_of_exponent_le hν (le_boundStep Y)) fun i => by
      simpa using isBoundedAlgebraic_scaled_root hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ scaledRootBound Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ scaledRootBound Y : L) a b ▸ ((z a e).sub2 (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (hWFst.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end PureShimura2.H.HeightBoundedAlgebraics
