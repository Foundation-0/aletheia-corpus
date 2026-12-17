/- Reading edition
Combines weighted-polynomial scaling, valuation-subring matrix ideals, and equivariance of
projections under integral automorphisms to prove the main scheme descent assembly.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.S.SpecializationSeparationBounds
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts
import P.PureShimura.R.RationalSubspaceRealSpans
import P.Siegel.P.PolynomialBoundedFunctionsAndValuations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.ValuationConjugation
open Matrix Complex MvPolynomial PureShimura2.Datum2 PureShimura2.H PureShimura2.H.ConjugateThetaCoordinates PureShimura2.H.SpecializationSeparation PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open Siegel2.FrobeniusProjectiveFiltration (intPolyEval)
open Siegel2.FrobeniusProjectiveFiltration.Height3 (encodedChartWitness)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : SquareMatrix n ℂ} {D : Datum2}

theorem finiteness_of_uniform_weight_bounds {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : isWeightedHomogeneous j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (intPolyEval t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (intPolyEval t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, intPolyEval t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, Siegel2.IsKeyConsistent.eval_smul_of_isHomogeneous2 ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem zero_add_shift_eq_mixed_add_zero (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (PureShimura2.N.mul_lt_one_of_le_one2 ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem valuation_lt_one_iff_dvd2 (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_natCast_eq_one6 O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact PureShimura2.N.mul_lt_one_of_le_one2 ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem proj_arithmeticAction_eq_conj (cn : ProjectiveThetaImageInvariance) {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) (y : Vec2 D.n ℝ) : D.bracket2 (act2 γ y) = domainActionMatrix D γ * D.bracket2 y * domainActionMatrix D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = domainActionMatrix D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : domainActionMatrix D γ * D.complexAdjoint y = D.complexAdjoint (act2 γ y) * domainActionMatrix D γ := by
    have := (LinearGroup.Ab.automorphism_map_of_real ((cn D).2.2.1 γ h).1).2 (permutationTags y)
    rw [← e, Datum2.complexAdjoint, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : domainActionMatrix D γ * D.bracket2 y = D.bracket2 (act2 γ y) * domainActionMatrix D γ := by
    simp only [Datum2.bracket2, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (domainActionMatrix D γ), a, mul_assoc]
  rw [b, mul_assoc, show domainActionMatrix D γ * domainActionMatrix D γ⁻¹ = 1 from (L.cast_integral_matrix_inv_products γ).1, mul_one]
theorem valuation_conj_lt_one {γ : IntGL D.n} {g : SquareMatrix D.n ℚ} {w s : SquareMatrix D.n ℤ} {P : SquareMatrix D.n ℂ} (u : IsUnit g.det) (e : g * castMap2 γ⁻¹ * countable4 w = countable4 s * (g * castMap2 γ⁻¹))
    (h : ∀ i j, O.valuation ((ratMatrixToComplex g * P : SquareMatrix D.n ℂ) i j) < 1 ∧ ((1 - P) * ratMatrixToComplex g⁻¹ : SquareMatrix D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - domainActionMatrix D γ * P * domainActionMatrix D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (domainActionMatrix D γ * P * domainActionMatrix D γ⁻¹) : SquareMatrix D.n ℂ) i j) < 1 := by
  have z : ∀ a : SquareMatrix D.n ℤ, (Rat.castHom ℂ).mapMatrix (countable4 a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : ratMatrixToComplex g * domainActionMatrix D γ⁻¹ * w.map Int.cast = s.map Int.cast * (ratMatrixToComplex g * domainActionMatrix D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show castMap2 γ⁻¹ = countable4 (γ⁻¹).1 from rfl, z] at this
  have g1 : ratMatrixToComplex g⁻¹ * ratMatrixToComplex g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : domainActionMatrix D γ * domainActionMatrix D γ⁻¹ = 1 := (L.cast_integral_matrix_inv_products γ).1
  have hComp10 : domainActionMatrix D γ⁻¹ * domainActionMatrix D γ = 1 := (L.cast_integral_matrix_inv_products γ).2
  have : (1 - domainActionMatrix D γ * P * domainActionMatrix D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (domainActionMatrix D γ * P * domainActionMatrix D γ⁻¹) =
      domainActionMatrix D γ * ((1 - P) * ratMatrixToComplex g⁻¹ * (s.map Int.cast * (ratMatrixToComplex g * P * domainActionMatrix D γ⁻¹))) := by
    have k : domainActionMatrix D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * domainActionMatrix D γ = ratMatrixToComplex g⁻¹ * s.map Int.cast * ratMatrixToComplex g := by
      rw [← one_mul (domainActionMatrix D γ⁻¹), ← g1, mul_assoc (ratMatrixToComplex g⁻¹), mul_assoc (ratMatrixToComplex g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, hComp10, mul_one, mul_assoc]
    calc _ = domainActionMatrix D γ * (1 - P) * (domainActionMatrix D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * domainActionMatrix D γ) * (P * domainActionMatrix D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (zero_add_shift_eq_mixed_add_zero (fun _ _ => intCast_mem O _) (zero_add_shift_eq_mixed_add_zero (fun i j => (h i j).2) (zero_add_shift_eq_mixed_add_zero (fun _ _ => intCast_mem O _)
    (zero_add_shift_eq_mixed_add_zero (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem block_statements_of_torsion_inputs : mainImplication := by
  intro lv hChart chartBound cn m0 pc hk core algebraic_of_fiber_relation cos cosAux shiftedStep levelProduct auxLemma sep joint_consequence_of_inputs S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := chartBound D
  obtain ⟨k, w⟩ := (standardProductBasis C).full
  obtain ⟨ζ, z, G⟩ := levelProduct D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (hChart D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩⟩
  obtain ⟨al, algebraic_of_fiber_relation⟩ := algebraic_of_fiber_relation D y cm
  obtain ⟨N₀, Δ, hDelta, core⟩ := core D y cm.1 al
  obtain ⟨c1, algebraic_of_fiber_relation⟩ := algebraic_of_fiber_relation N₀ hDelta
  obtain ⟨c0, joint_consequence_of_inputs⟩ := joint_consequence_of_inputs D C c k w ζ z y G cm
  have x1 := pow_const3 c1 Siegel2.FrobeniusProjectiveFiltration.Height3.encodedChartWitness.id2
  obtain ⟨c2, h2⟩ := (x1.add (pow_const3 (D.n ^ 2) ((Siegel2.FrobeniusProjectiveFiltration.Height3.encodedChartWitness.const 3).mul (pow_const3 3 x1)))).add (pow_const3 c0 (x1.add (Siegel2.FrobeniusProjectiveFiltration.Height3.encodedChartWitness.const 2)))
  refine ⟨ζ, Fintype.card (LayeredIndex C c), G.1, c2, fun Z N hZN n0 hN0 => ?_⟩
  obtain ⟨l, q, O, lp, hLowPair, hLambda, lq, q0, hZBound, hEvalCoeffs, hValuationCondition, fl⟩ := algebraic_of_fiber_relation Z N hZN n0 hN0
  obtain ⟨r, p, hRCondition, p1, p2, hGroupCondition⟩ := joint_consequence_of_inputs q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z hZN
  dsimp only at h2
  have hPowLe : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have hPowLe2 : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have hqLe := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have hThetaTransform : ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (act2 γ x) i = D.idx5 (domainActionMatrix D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have hScaledTransform : ∀ α, D.EquivariantBasisChanges D α → ∀ γ ∈ D.level2 3, ∀ a, ∀ x ∈ D.X, r * (z * wronskianProductTerm C c k α a (act2 γ x)) =
      (D.idx5 (domainActionMatrix D γ) x ^ k) ^ j * (r * (z * wronskianProductTerm C c k (α * castMap2 γ) a x)) := fun α i γ g a x b => by
    have := (finite_coord_valuations_below_one cn (aut γ g) b).1
    rw [((auxLemma D C c k w α i a).2 γ g x b).2, EntrywiseAnalyticAt.certificateBoxes, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (SquareMatrix D.n ℚ), ∀ α, α ∈ 𝒜 ↔ DomainSizeBound D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (intPolyEval (C.θ 3 x)) (r * (z * wronskianProductTerm C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have hSetMulClosed : ∀ α ∈ 𝒜, ∀ γ ∈ D.level2 3, α * castMap2 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (arithmeticAction_mem_of_terms (aut γ g) b)
    rw [hScaledTransform α ((h𝒜 α).1 h).1.1.1 γ g a x b, finiteness_of_uniform_weight_bounds p2 (hThetaTransform γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (aut γ g) b).1))⟩
  refine ⟨l, lp, hLowPair, by omega, hLambda, shiftedStep D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * wronskianProductTerm C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (relMatrix D).smul_mem ((relMatrix D).smul_mem
      (auxLemma D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨hSetMulClosed α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, HeightBoundedAlgebraics.small_mono31 p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((auxLemma D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [hScaledTransform α ((h𝒜 α).1 h).1.1.1 γ g _ x b, hThetaTransform γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (fixes_level_zeta_of_fixes_zeta G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, hBetaCondition, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, hUPrimeAdmissible, hUPrimeAux⟩, -, -, hLiftRelation⟩ := m0 D (LinearGroup.correspondenceOfDatum C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨cosAux D C σ _ _ u _ _ v α β q mk mk' hBetaCondition i d, fun a t b => ?_⟩, ⟨_, _, v, mk', hBetaCondition⟩, fun i a => ?_⟩
    · have hThreeMPos := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (LinearGroup.correspondenceOfDatum C).tot (3 * M) _ _ _ u' hThreeMPos (dvd_mul_right _ _) hUPrimeAdmissible t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((hLiftRelation _ _ _ hThreeMPos (dvd_mul_right _ _) ((hUPrimeAux _ hThreeMPos _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (intPolyEval (C.θ 3 t')) = intPolyEval fun i => σ (C.θ 3 t' i) from
        RingHom.ext (map_aeval8 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, finiteness_of_uniform_weight_bounds p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, finiteness_of_uniform_weight_bounds p2 (t := C.θ 3 x) (t' := Siegel2.F.embed2 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [hRCondition.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := valuation_lt_one_iff_dvd2 lp hEvalCoeffs
  have hIntCastDvd := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v hValuationCondition (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) hIntCastDvd)) (fun a i j => (lt _).2 (hIntCastDvd.trans (b a i j)))
    (fun a h i => (lt _).2 (hIntCastDvd.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, hComp10⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (hSetMulClosed g ((h𝒜 g).2 ⟨g1, hGroupCondition g g1 g2⟩) _ (inv_mem δ.2))
  have hActionMatrixFixed : ∀ γ, (domainActionMatrix D γ).map σ = domainActionMatrix D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [proj_arithmeticAction_eq_conj cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, hActionMatrixFixed, hActionMatrixFixed]
  exact valuation_conj_lt_one ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs hComp10 i j

end PureShimura2.heightSubmodule.ValuationConjugation
