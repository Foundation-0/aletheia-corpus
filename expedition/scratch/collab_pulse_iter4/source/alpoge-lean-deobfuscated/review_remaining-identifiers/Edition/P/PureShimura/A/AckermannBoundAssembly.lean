/- Reading edition
Combines verified bounds and Hermitian lifts at domain points to establish the derivation
descent statement, proving a composed iterated bound controlled by an Ackermann-type
growth function.
-/

import P.PureShimura.D.DerivationDivisibilityAndAdjoinMembership
import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses
import P.PureShimura.P.PrimitiveElementsAndNoetherNormalization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.EtaleSubringBounds
open Set Function PureShimura2.matrixSubring2.P PureShimura2.DerivationTools NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
open extendLie (CompatibleTransport)

theorem ack_iterate_bound (vb : ExpansionWitness) (pt : DomainPointsHaveHermitianLifts) : extendLie.hFamilyBound2 := fun T D o C₀ m hIsBase C ε is li N K₁ hPos13 fd => by
  classical
  have va := discrete_value_height_bounds_holds
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, cast_val_of_dvd⟩ : ∃ (s : normProduct.GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → FrameReduction o m H 𝒬 E₀), TaggedSlotIndex s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, IsBoundedIsogeny (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.fixedPoints m.Γ) ∧ m.generatorMonomial c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, cast_val_of_dvd⟩ := vb T D o C₀ m hIsBase
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, b1, b2⟩ := cast_val_of_dvd c p
    exact ⟨k, fun j => b (e j), fun j => b1 _, b2.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => dehomogenize11 (m.hOneLeZ2 i)
  obtain ⟨c1, c2⟩ := ratIndicator is li
  have hFullConsequence := fun j => (m.full _).1 (chartUnit_invariant (a j).toSubringExtensionData)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgNumbers), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (mem_closure_and_place_divides (a j).toSubringExtensionData).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, hUWitness⟩ := d1
    obtain ⟨k', u', hNewUCondition, u4⟩ := placeDividesInt.abelianProd fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := exists_homogeneous_cofactor ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (AuxiliaryBounds.degree_mul4 (m.hOneLeZ2 _)
      fun t x => by simp [fun i => homogeneous_iff.1 (m.hOneLeZ2 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (hFullConsequence j)
      ⟨k + k', _, mul_mem u1 hNewUCondition, by rw [pow_add, hUWitness, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ eisensteinFour using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgNumbers), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, b1, b2⟩ := cast_val_of_dvd c p
      exact (exists_power_coeff_combination ε hFullConsequence b1 b2 (prod_mem fun _ _ => coord_mem_adjoin2 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, hKCondition, j, d₀, d0, hj, hE⟩ := binaryEquiv K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have hRingForMultiple := fun i N hPos13 (v : d₀ ∣ N) => ring1 (a i).toSubringExtensionData (hδ _) κ hγ hPos13
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).tocomplementDigitSum).1
  have hPointCompatibility := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((hRingForMultiple i d₀ d0 dvd_rfl).2.1 ((hPointCompatibility i e).1 ▸ ((a i).P.t e).2)) ((hRingForMultiple i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => exists_level_etale_evaluation (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgNumbers T.F), derivation_algebraic_number_zero]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgNumbers T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => exists_level_etale_evaluation (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_denominator_to_integers K)
    _ _ _ (hx i) (fun e c => derivation_algebraic_number_zero (algebraMap AlgNumbers T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 e3 using fun i => (a i).ok.2.2
  obtain ⟨commonDivisor, hDivisorCondition, hDivisorProperty⟩ := exists_poly_derivation_extends K
  have hKillingDetCast : ∀ (S : Type) [CommRing S], (killingMatrix2 s.L S).det = ((killingMatrix2 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, hCommonDivisorDvd, hMultipleConditions⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (killingMatrix2 s.L ℤ).det.natAbs ∣ N₀ ∧ commonDivisor ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((hKillingDetCast ℚ).symm.trans_ne (sh.standard_statement.1 ▸ sh.standard_statement.2.1.killingMatrix2)))
    refine ⟨_, (N + d₀ + 2 + (killingMatrix2 s.L ℤ).det.natAbs + commonDivisor + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial hPos13 (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial hDivisorCondition (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have hCoeffSubsetTransfer : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgNumbers) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgNumbers) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : AlgNumbers) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
  choose Q' hQ' using fun i => hCoeffSubsetTransfer (Q i) i subset_union_left
  choose b' hb' using fun q i => hCoeffSubsetTransfer (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgNumbers)) q).trans subset_union_right)
  choose L ev hL lift2 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.mem_const_range_iff _).2 ⟨1, _, _, AuxiliaryBounds.homogeneous_rho (g := g⁻¹) (m.hOneLeZ2 (ε.symm l)), T.hNeZeroUnit.2, rfl⟩
  choose c hc1 hCoeffLe13 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => hRingForMultiple i N₀ n0 v1
  let fieldAction : T.G → T.F ≃ₐ[AlgNumbers] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgNumbers T.F q) = _ from phi_algebraicConstants q, ext_iota]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjective_of_translation_hom va (hπ g)⟩
  let W : CompatibleTransport D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => fieldAction (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgNumbers T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => CellAssignment (levelProduct (a i).toSubringExtensionData (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => upper_companion _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have hInvFunLeftInverse := leftInverse_invFun o.inj.1
  have hProjectionValIff : ∀ x f z, W.consistentBlockSum (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem3 o x)).1.symm
    exact (and_iff_right (pr_mem3 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_smul_of_val t⁻¹ h, val_smul_of_val t⟩))
  have hOneLeZ2 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, hInvFunLeftInverse]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [hOneLeZ2, hOneLeZ2, div_div_div_cancel_right₀ (embedding_ne_zero T.hNeZeroUnit.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.hOneLeZ2 _), pow_one]))
  have hEvalEqDeltaAeval : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hAevalUEq : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← eisensteinFour]; simp [W, hQ', mul_left_comm]
  have hValueAtOne : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (hEvalEqDeltaAeval _ _).trans (by
    rw [hAevalUEq, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => eval_ne_zero_of_values _ (hδ _) (u0 i) fun f p =>
    ⟨_, (hProjectionValIff x f _).1 ⟨pr_mem3 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((hProjectionValIff x f _).2 (val_bot4
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((hProjectionValIff x _ _).2 (val_algebraMap_self ⊥ x q)).2.1⟩
  have hRestrictionCondition : ∀ i x (e : W.S i →+* ℂ), W.CoordinateFamily (o.pr x) e → (a i).FieldInequalityAt x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => val_unique (val_bot4 (p.2 f)) ((hProjectionValIff x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => natCast_isUnit_in_closure (levelProduct (a i).toSubringExtensionData (δ ((a i).I 0)) (κ ∘ γ)) n0
  have hPolynomialCondition : ∀ i, (W.P i).withinBounds := fun i => pushforward_chart_valid (a i).ok.1 (fun e f => Subtype.ext ((hPointCompatibility i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have hRingConditions : ∀ i, UniformResiduesBelowDepth s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((hKillingDetCast _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have hTermCondition : ∀ i, extendLie.IsEtaleCoordinates (W.P i).t := fun i => e1 i N₀ n0 (hMultipleConditions i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (hPointCompatibility i e).1
  have hModelCompatibility : extendLie.Compat o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, phi_algebraicConstants, hProjectionValIff,
    fun g f => (congrArg (fun g => T.φ (π g f)) (hInvFunLeftInverse g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (hInvFunLeftInverse g)).trans (by rw [hζ, div_mul_cancel₀ _ (embedding_ne_zero T.hNeZeroUnit.1)])⟩
  have hUHomogeneous : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have hNegNuCondition : normalizationMatrix.IsWeightLabelMatch s H (-ν) :=
    ⟨sh.standard_statement.1, sh.standard_statement.2.1, fun i => by rw [sh.standard_statement.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, hNegNuCondition, v0, le, hModelCompatibility, fun p hp q => hDivisorProperty p hp fun z => q (z.trans hCommonDivisorDvd), fun _ =>
    ⟨⟨hKCondition, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap AlgNumbers T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, hUHomogeneous i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨hTermCondition i, hPolynomialCondition i, hRingConditions i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (hMultipleConditions i).2.1 κ' _ h fun e => (hPointCompatibility i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h hWitnessAux hBaseIndicator => ?_, fun i i' d α h => ?_⟩⟩
  · rw [hValueAtOne, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [hValueAtOne]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (embedding_ne_zero (u0 i)) (pow_ne_zero _ (embedding_ne_zero ((mem_closure_and_place_divides (a i).toSubringExtensionData).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [hEvalEqDeltaAeval, map_mul, hAevalUEq, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := e3 i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (hMultipleConditions i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, hStep16, hPushConclusion⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, equivariant_basis_change_pushforward_iff.2 (p2 ▸ equivariant_basis_changes_map h2 ψ), hStep16, hPushConclusion⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, hFrameCondition, -⟩ := (a i).fr x _ (hRestrictionCondition i x e h)
    refine ⟨f1.imp fun _ => equivariant_basis_change_pushforward_iff.2, fun g q => (f2 g (equivariant_basis_change_pushforward_iff.1 q).1).imp_right (· (equivariant_basis_change_pushforward_iff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : IntGL D.n) y, normProduct.translateWitt (D := D) (D' := D) (normProduct.queryKey β.1) y = act2 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.level2 3, D.Hom D (normProduct.queryKey β.1) := fun β q => ⟨PureShimura2.L.cast_matrix_intertwines_ad (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura2.L.cast_integral_matrix_inv_products β).2, (PureShimura2.L.cast_integral_matrix_inv_products β).1, by simp⟩
    have := hFrameCondition g ((hIsBase.level2 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).arithmetic_action_preserves_curve x w (hRestrictionCondition i x _ h).1 hWitnessAux hBaseIndicator
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.CoordinateFamily (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨pr_mem3 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, hStep16⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      val_unique ((hRestrictionCondition i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (hWitnessAux.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (hStep16 u v).congr_deriv
      (congrArg (fun M : SquareMatrix s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          val_unique ((hProjectionValIff _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (val_algebraMap_self ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = fieldAction g from congrArg fieldAction (hInvFunLeftInverse g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (hInvFunLeftInverse g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (fieldAction g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).projection_relation, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (fieldAction g).symm ((a i).d e (fieldAction g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (fieldAction g).symm ((a i).d e (fieldAction g z))) (hPointCompatibility i' t).1) ((fieldAction g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (hCoeffLe13 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (hProjectionValIff _ _ _).2 (h.1 u v), h.2⟩

end PureShimura2.matrixSubring2.EtaleSubringBounds
