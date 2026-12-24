/- Reading edition
Relates tagged indices, unit subobjects and power comparisons of period matrices, defining
a coordinate step relation and proving transfer of tags along translations and norm
translation existence.
-/

import P.PureShimura.V.ValuationIntegralityOfTransportedRationals
import P.PureShimura.D.DataDimensionUltraproduct

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.On2
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel queryKey)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : Datum2} {𝒞 : D.ThetaFamilyData} {α α' β β' : SquareMatrix D.n ℚ} {e : Environment D 𝒞 p} {E E' Z Z' : EnvironmentMatrix e}
  {y : Vec2 D.n ℝ} {b : LevelStructure2 e (3 * M)} {b' : LevelStructure2 e (3 * M')} {n n' : MatrixGroup e} {x : ℂ}
theorem poly_indep_of_linear_indep : IsTranslationBound e.w E E' → UniformPowerComparison e.w.V E E' := fun ⟨_, u, _, r⟩ => r ▸ uniform_comparison_unit_map (f := e.w.V.subtype) (fun w => w.2) u
theorem tagged_index_properties : TaggedIndex e N α y → IsBoundedIsogeny D D (p ^ (2 * N)) α ∧ normProduct.inSomeLocalChart e.w 𝒞 y ∧ auxWidth p α ∈ levelCongruenceSet D p 3 :=
  fun ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, o, _⟩ => ⟨h, inChart_of_onChart o, padic_mem_levelSet_of_pPower h v⟩
theorem exists_inverse_of_mem_unit_subobject (γ : FiniteGrowthAlgebra.TaggedIndex e.H e.W) : n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N → ∃ m, n * m = (p : e.W) ^ (4 * N) • 1 ∧ m * n = (p : e.W) ^ (4 * N) • 1 := by
  rintro ⟨ν, g, ⟨h, -⟩, l, rfl⟩
  obtain ⟨g', -, a, b⟩ := γ.G_le_units h
  obtain ⟨r, k⟩ : ∃ r, diagScale p e.H e.μ N ν e.W * diagonal r = (p : e.W) ^ (4 * N) • 1 := ⟨_, by
    rw [diagScale, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg diagonal (funext fun i => pow_mul_pow_sub _ (Int.toNat_le.2 ?_))
    have := abs_le.1 (l i)
    have := mul_le_mul_of_nonneg_left (abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)).1 (Int.natCast_nonneg N)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega⟩
  exact ⟨g' * diagonal r, by rw [mul_assoc, ← mul_assoc g, a, one_mul, k], by
    rw [mul_assoc, ← mul_assoc _ _ g, diagScale, commute_diagonal, ← diagScale, k, smul_mul_assoc, one_mul, mul_smul_comm, b]⟩
theorem exists_unit_of_congruence (w : TorsionApproximation p e.W) {m g ε : MatrixGroup e} (h : m * n = (p : e.W) ^ (4 * N) • 1) (u : IsUnit g) (c : tailComplementSum p (4 * N + 1) g ε) :
    ∃ k, IsUnit k ∧ n * ε = k * (n * g) := by
  choose r k using fun i j => Ideal.mem_span_singleton.1 (c i j)
  obtain ⟨g', a⟩ := u.exists_left_inv
  refine ⟨1 - (p : e.W) • (n * of r * g' * m), (isUnit_iff_isUnit_det _).2 (isUnit_of_p_dvd_sub_unit w.2 isUnit_one (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 ?_))), ?_⟩
  · rw [RingHom.map_det, map_sub, map_one, map_one, show (Ideal.Quotient.mk _).mapMatrix ((p : e.W) • _) = 0 from Matrix.ext fun _ _ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)), sub_zero, det_one]
  · rw [sub_mul, one_mul, smul_mul_assoc, mul_assoc _ m, ← mul_assoc m, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', a, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub, ← show g - ε = _ • of r from Matrix.ext k, sub_sub_cancel]
theorem exists_unit_of_power_comparison {m m' : MatrixGroup e} (h : n * m = (p : e.W) ^ N • 1) (h' : n' * m' = (p : e.W) ^ N • 1) (r : UniformPowerComparison e.w.V (netParams e n) (netParams e n')) :
    ∃ g, IsUnit g ∧ n' = g * n := by
  have t : ∀ {n n' m : MatrixGroup e} {k}, n * m = (p : e.W) ^ N • 1 → Support2 e.w.V k → netParams e n' = k * netParams e n → ∃ G, netParams e G = k := fun {n n' m k} h u r => by
    have : k = ((p : ℂ) ^ N)⁻¹ • netParams e (n' * m) := by
      rw [complexify_mul2, r, mul_assoc, ← complexify_mul2, h, complexify_pow_smul, map_one6, mul_smul_comm, mul_one, inv_smul_smul₀ (projection_zero_of_neg_eigenvector N)]
    exact ⟨of fun i j => ⟨⟨k i j, this ▸ mul_mem (inv_mem (pow_mem (natCast_mem e.K p) N)) ((n' * m) i j).1.2⟩, u i j⟩, rfl⟩
  obtain ⟨k, k', u, u', i, r⟩ := r
  obtain ⟨G', rfl⟩ := t h' u' (n' := n) (by rw [r, ← mul_assoc, i, one_mul])
  obtain ⟨G, rfl⟩ := t h u r
  rw [← complexify_mul2] at i r
  exact ⟨G, .of_mul_eq_one G' (mul_eq_one_comm.1 (eq_of_map_eq5 (i.trans map_one6.symm))), eq_of_map_eq5 r⟩
variable (x α Z) in
def HasDominatedTranslate : Prop := ∃ β, SubmoduleModel D p β ∧ ∃ M, M.Coprime p ∧ ∃ b ∈ e.𝒜 (3 * M), ∃ ξ E, b.On2 ξ (translateWitt (β * α) D.y₀) E ∧
  UniformPowerComparison e.w.V Z (x • (E * ratMatrixToComplex (β * α)))
theorem HasDominatedTranslate.of_dist_le2 (k : SubmoduleModel D p β) : HasDominatedTranslate (β * α) Z x → HasDominatedTranslate α Z x := fun ⟨_, k', r⟩ => ⟨_, mul43 k' k, by rwa [mul_assoc]⟩
section
variable (h3 : 3 < p) (up : normProduct.DimensionUltraproduct e.𝒜)
include h3 up
theorem exists_level_three_chart (c : M.Coprime p) (m : b ∈ e.𝒜 _) {ξ} (o : b.On2 ξ y E) : ∃ a ∈ e.𝒜 3, ∃ x E', a.On2 x y E' ∧ UniformPowerComparison e.w.V E E' := by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  have t := rational_action_one y
  obtain ⟨a, haMem17, x, E', u⟩ := e.approxData.cover 1 y (Nat.coprime_one_left p) (inChart_of_onChart o)
  obtain ⟨a', ma', x', η, g, ⟨F, u'⟩, rfl, w⟩ := up _ M l c a haMem17 x y E' u
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.approxData.meet _ a' ma' b m x' ξ y F E u' o
  have A := translationBound_of_over h3 l l v u'' (t.symm ▸ u')
  have B := translationBound_of_over h3 l l v' u'' (t.symm ▸ o)
  have B' := translationBound_of_over h3 l dvd_rfl w u' (t.symm ▸ u)
  rw [rat_cast_single_one, Matrix.mul_one] at A B B'
  exact ⟨a, haMem17, _, E', u, (poly_indep_of_linear_indep B).symm.trans ((poly_indep_of_linear_indep A).trans (poly_indep_of_linear_indep B'))⟩
theorem HasDominatedTranslate.huSpec3 : HasDominatedTranslate α Z x → HasDominatedTranslate α Z' x → UniformPowerComparison e.w.V Z Z' := by
  rintro ⟨β, k, M, c, b, m, ξ, E, o, r⟩ ⟨β', k', M', c', b', m', baseHom2, E', o', r'⟩
  obtain ⟨a, haMem17, _, F, u, s⟩ := exists_level_three_chart h3 up c m o
  obtain ⟨a', ma', _, F', u', s'⟩ := exists_level_three_chart h3 up c' m' o'
  obtain ⟨d, cd, h⟩ := mul43 k' (inv11 k)
  have q : β' * β⁻¹ * (β * α) = β' * α := by rw [mul_assoc, ← mul_assoc _ β, admissible_inv_mul k.choose_spec.2, one_mul]
  have := (s.trans ((poly_indep_of_linear_indep (translationBound_of_isogeny h3 haMem17 ma' cd h u (by rwa [← rational_action_mul, q]))).trans (s'.symm.mul _))).mul (ratMatrixToComplex (β * α))
  rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, q] at this
  exact (r.trans (this.smul x)).trans r'.symm
end
def HasPairedFlagTransfer : Prop := forAllLargePrimeData fun {D _ p _} e _ => (∀ N α y β β' α', TaggedIndex e N α y → SubmoduleModel D p β → SubmoduleModel D p β' → α' * β = β' * α →
    IsBoundedIsogeny D D (p ^ (2 * N)) α' → normProduct.Eqv p 3 α' 1 → TaggedIndex e N α' (translateWitt β y)) ∧
  ∀ N α β y, TaggedIndex e N α (translateWitt β y) → SubmoduleModel D p β → ∃ β' α₀, SubmoduleModel D p β' ∧ β' * α₀ = α * β ∧ TaggedIndex e N α₀ y
theorem exists_supported_translate_relation (exists_theta_specialSet : scaledIntegralityTransitivity) (gp : compatibleLevelsExist) : HasPairedFlagTransfer := forAllLargePrime_bind exists_theta_specialSet <| forAllLargePrime_bind gp <| of_forall_large_prime fun D C p _ e _ h3 _ gp _ exists_theta_specialSet => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.rowSchedule _ _ _ k.choose_spec.2 (tagged_index_properties g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.approxData.cover 1 _ c i
    obtain ⟨a', m', baseHom2, E', o'⟩ := e.approxData.cover 1 _ c (e.rowSchedule _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := exists_theta_specialSet N α y β β' α' g k k' q h 1 c a m a' m' ξ baseHom2 E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (tagged_index_properties g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (mem_gen_of_admissible (isogeny_trans h b))
  have k' : SubmoduleModel D p β' := ⟨d, c, b'⟩
  rw [padic_inv_eq_of_admissible b', ← adelic_map_mul] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (inv11 k) (inv11 k') (by rw [mul_assoc, mul_assoc, admissible_mul_inv b, mul_one])
    (height_pow_of_bounded e.w (isogeny_trans (admissible_inv b') (isogeny_trans h b)) u (by
      rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← mul_smul_comm, ← smul_mul_assoc]
      exact (supportedOn_of_coprime_denominator _ (inv11 k')).mul ((supportedOn_scaled_rational _ h).mul (supportedOn_of_coprime_denominator _ k))) (by
      rw [inv_eq_right_inv (FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair (admissible_inv_mul b') (FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair (admissible_mul_inv h) (admissible_mul_inv b))), rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((supportedOn_of_coprime_denominator _ (inv11 k)).mul (supportedOn_scaled_rational _ (admissible_inv h))).mul (supportedOn_of_coprime_denominator _ k'))) (eqv_of_congr three_pos (by rw [adelic_map_one]; exact u.2.1))
  rw [← rational_action_mul, admissible_inv_mul b, rational_action_one] at this
  exact ⟨β', _, k', by rw [← mul_assoc, admissible_mul_inv b', one_mul], this⟩
def hasNormTranslations : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N E₀, firstRadius e E₀ → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ α, TaggedIndex e N α D.y₀ ∧ HasDominatedTranslate α (netParams e n * E₀) (p ^ (2 * N))
theorem mulVec_surjective (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (complexMatrixEmbedding : frobeniusLiftsExist) (cn : FrobeniusStructureExistence) (nb : RepSubgroupConjAndIndex) (preserves_of_rel : MatchingSectionsDense) (ge : PrimeToPTorsionGeneration) (coordForm : QuasiperiodicLiftProperties) (tr : HasPairedFlagTransfer) : hasNormTranslations :=
  forAllLargePrime_bind complexMatrixEmbedding <| forAllLargePrime_bind (toE (toP cn)) <| forAllLargePrime_bind nb <| forAllLargePrime_bind preserves_of_rel <| forAllLargePrime_bind ge <| forAllLargePrime_bind coordForm <| forAllLargePrime_bind tr <| forAllLargePrime_bind (toE (toP integral_conjugation)) <|
    of_forall_large_prime fun D C p _ e _ h3 _ K _ tr _ coordForm _ ge _ preserves_of_rel _ nb _ cn _ complexMatrixEmbedding N E₀ mem_roots_map_of_eval_eq_zero n hn => by
  have c := Nat.coprime_one_left p
  have W := exists_rat_point_near w e.toLoc
  obtain ⟨-, scale2, -, hLocProp, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
  obtain ⟨a₀, m₀, hCoverMem, F, hCoverSpec⟩ := e.approxData.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (complexMatrixEmbedding _ a₀ m₀).1
  have t := (rational_action_one D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.approxData.can _ a₀ m₀ φ₀ hCoverMem _ F l₀ hCoverSpec (e.approxData.hs _ a₀ m₀ φ₀ 1 1 hCoverMem F l₀ c absoluteHeight_self (t ▸ hCoverSpec))
  have ok := ((complexMatrixEmbedding _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := mem_roots_map_of_eval_eq_zero.2 1 c a m 1 ξ F' primeToP_translate_one (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, hUProp⟩, hNbProp⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := hUProp e.W (.id _) x₀ scale2.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (hNbProp U x n1).2.2 φ (4 * N + 1) l (weightMinor_map x ▸ (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) a.eq_one_of_pow_eq_one_of_reduction ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : LocalChart4 e} {𝒪}, V.Lower2 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have hNotDvdOne : ∀ {A : Type} [CommRing A], (pIdeal p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (auxInput5 p _ _ J W).2.2.2.1 fun k => hNotDvdOne W.2.2.1.isPrime (map_one y ▸ p_dvd_map_of_p_dvd y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := composeLeft W auxInput5 scale2.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.frobeniusOnValuationRing U W hLocProp).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, hIEq, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', hmDvd, s1, s2, fa⟩, hGeRest⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [hIEq, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, hIOneEq, hIOneSub, -⟩ := pl V₀ I₀ V π' s1
  rw [← hIOneEq, ← hIOneSub] at fa
  obtain ⟨z, s, β, E, ε, hBetaAux9, v, rfl, cp⟩ := pt (preserves_of_rel _ E₀ mem_roots_map_of_eval_eq_zero 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.frobeniusOnValuationRing.mapMatrix⟩) (hNotDvdOne hGeRest)
  obtain ⟨α, y, -, t⟩ := (coordForm 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (section_comp_base_eq_iota s)
  obtain ⟨γ, -, t⟩ := exists_congruence_adjust_gadget (fun _ => entry_bound_one_of_mem_levelSet hmDvd) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, hTrSpec⟩ := tr.2 N _ β _
    ⟨gadget_eqv_one_mod_three dvd_rfl hmDvd t, 1, c, a, m, a', m', V, _, x', _, fa.mono_level (sameValueAt_symm t2), z, s, splitGadget_congr (sameValueAt_symm t2) t⟩ hBetaAux9
  refine ⟨α₀, hTrSpec, β', k', 1, c, a', m', _, E', by rwa [r, rational_action_mul], ?_⟩
  obtain ⟨n', -, a1⟩ := exists_inverse_of_mem_unit_subobject (K _ e.W (isUnit_coprime_natCast e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := exists_unit_of_congruence scale2 a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = netParams e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, onChart_matrix_unique h3 dvd_rfl v₁ v, mul_assoc, complexify_mul2, Matrix.mul_assoc] at q
  rw [r, rat_cast_int_matrix_mulVec _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (netParams e n), ← complexify_mul2, a2, complexify_mul2 k,
    Matrix.mul_assoc (netParams e k)]
  exact ((uniform_comparison_unit u).symm.trans (uniform_comparison_unit (s2.1.map z.mapMatrix))).mul _

theorem main_reduction4 (w : boundedFiberWitnesses) (hSecondInput6 : UnitOrbitFiniteness) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (inducedMap : GoodReductionBound2) (up : DimensionUltraproductData) (tr : HasPairedFlagTransfer) (hFinalInput11 : hasNormTranslations) : ArithmeticStabilizerStatement :=
  forAllLargePrime_bind (toE hSecondInput6) <| forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <| forAllLargePrime_bind inducedMap <| forAllLargePrime_bind up <| forAllLargePrime_bind tr <| forAllLargePrime_bind hFinalInput11 <| forAllLargePrime_bind (toE (toP integral_conjugation)) <|
    of_forall_large_prime fun D C p _ e _ h3 _ K _ hFinalInput11 _ tr _ up _ inducedMap _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ hSecondInput6 N β hBetaAux9 => by
  obtain ⟨-, scale2, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := hSecondInput6 N
  choose! A A1 A2 using hFinalInput11 N E₀ mem_roots_map_of_eval_eq_zero
  obtain ⟨F, t, ht, f, rfl⟩ := mem_roots_map_of_eval_eq_zero.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := FiniteGrowthAlgebra.SecondAuxIndex.T_le_units ht
  have hInjOnS : ∀ n ∈ s, ∀ n' ∈ s, UniformPowerComparison e.w.V (netParams e n * (t * netParams e F)) (netParams e n' * (t * netParams e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (netParams e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (netParams e S), mul_eq_one2 hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := exists_inverse_of_mem_unit_subobject (K _ e.W (isUnit_coprime_natCast e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := exists_inverse_of_mem_unit_subobject (K _ e.W (isUnit_coprime_natCast e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, exists_unit_of_power_comparison b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have hSCovers : ∀ {x Z}, x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N → UniformPowerComparison e.w.V (netParams e x * netParams e F) Z → ∃ n : s, UniformPowerComparison e.w.V (netParams e n.1 * netParams e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [complexify_mul2, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (uniform_comparison_unit u).trans r⟩
  have B : ∀ α, TaggedIndex e N α D.y₀ → ∃ n : s, UniformPowerComparison e.w.V (netParams e n.1 * netParams e F) ((p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex α)) := fun α g => by
    obtain ⟨-, h1, j, hjProp, h2⟩ := inducedMap N α g
    obtain ⟨Γ, a, b, r⟩ := exists_frobenius_fixed_upper_comparison hS f scale2 (K _ _ (isUnit_coprime_natCast e.w _)).2 (tagged_index_properties g).1 h1 hjProp h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, complexify_mul2, Matrix.mul_assoc] at r
    exact hSCovers c ((uniform_comparison_unit u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have hTransfer : ∀ {d α} (n : s), IsBoundedIsogeny D D d α → PreservesIntegralityOnKernel e.w D α → auxWidth p α ∈ levelCongruenceSet D p 3 →
      UniformPowerComparison e.w.V (netParams e (φ n).1 * netParams e F) ((p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex α)) → ∃ γ ∈ D.level2 3, α = castMap2 γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (tagged_index_properties g).1 h (inducedMap N _ g).1 o (tagged_index_properties g).2.2 k (.of_smul3 (projection_zero_of_neg_eigenvector _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := hTransfer n (tagged_index_properties g).1 (inducedMap N _ g).1 (tagged_index_properties g).2.2 (q ▸ hφ n')
    exact Subtype.ext (hInjOnS _ n.2 _ n'.2 ((A2 n (sl n.2)).huSpec3 h3 up (.of_dist_le2 (subsystem_of_congruence_element m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, hOneLeIOne, hThreeLeTwoPowI, hOneLeCo, hKMulCoLe, hCubicLeNo⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ baseHom2 E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, hOneLeIOne, hThreeLeTwoPowI, hOneLeCo, hKMulCoLe⟩
    have hDel := pow_height_and_renaming f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := hSCovers (x := r * diagScale p e.H e.μ N ν e.W) ⟨ν, r, ⟨FiniteGrowthAlgebra.T_le_G hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := exists_diagonal_of_mem_torus hr.1
      exact commute_diagonal _ _⟩ .refl2
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := hTransfer n (isogeny_trans hThreeLeTwoPowI hDel.1) (renamingAway_mul hDel.1 q hDel.2) (adelic_map_mul τ _ ▸ levelSet_mul_mem (padic_mem_levelSet_of_pPower hThreeLeTwoPowI hOneLeIOne.2.2.1) (N.rec
      (by rw [pow_zero, adelic_map_one]; exact one_mem_levelSet) fun N ih => by
        rw [pow_succ, adelic_map_mul]; exact levelSet_mul_mem ih (padic_mem_levelSet_of_pPower e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.1.choose_spec e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.2.2.1))) (by rwa [z, complexify_mul2 _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (mul43 ⟨d, cd, hb'⟩ (subsystem_of_congruence_element m)) (by rw [hCubicLeNo, i, mul_assoc]) k v
  have T : ∀ {α M} {b : LevelStructure2 e (3 * M)} {ξ E}, TaggedIndex e N α (normProduct.translateWitt β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.On2 ξ (normProduct.translateWitt α (normProduct.translateWitt β D.y₀)) E →
      ∃ n ∈ s, ∃ β', SubmoduleModel D p β' ∧ β' * A n = α * β ∧ UniformPowerComparison e.w.V (netParams e n * (t * netParams e F)) ((p : ℂ) ^ (2 * N) • (E * ratMatrixToComplex α * ratMatrixToComplex β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g hBetaAux9
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := hTransfer n (tagged_index_properties g).1 (inducedMap N _ g).1 (tagged_index_properties g).2.2 a
      rw [← mul_assoc] at r
      have k := mul43 k' (subsystem_of_congruence_element l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).huSpec3 h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, rational_action_mul], by
        rw [r, rat_cast_int_matrix_mulVec, Matrix.mul_assoc]; exact .refl2⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := hInjOnS n a n' a' ((s₁.trans (((uniform_comparison_unit_map (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (tagged_index_properties g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair (admissible_mul_inv h) (admissible_mul_inv hBetaAux9.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      admissible_inv_mul k₁.choose_spec.2, mul_one, r₂, mul_assoc α', admissible_mul_inv hBetaAux9.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := mul43 k₂ (inv11 k₁)
  obtain ⟨γ, l, y⟩ := exists_congruence_of_height i cd three_pos (finiteness_branch_of_auxiliary_results h3) (by rw [z, adelic_map_mul, ← padic_inv_eq_of_admissible h]; exact levelSet_mul_mem (tagged_index_properties g').2.2 (levelSet_inv_mem h3 (tagged_index_properties g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, admissible_inv_mul h, mul_one] : α' = castMap2 γ * α)⟩
theorem one2 (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (complexMatrixEmbedding : frobeniusLiftsExist) (gp : compatibleLevelsExist) (cn : FrobeniusStructureExistence) (hSecondInput6 : UnitOrbitFiniteness) (up : DimensionUltraproductData) (nb : RepSubgroupConjAndIndex) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (preserves_of_rel : MatchingSectionsDense) (coordForm : QuasiperiodicLiftProperties)
    (ge : PrimeToPTorsionGeneration) (exists_theta_specialSet : scaledIntegralityTransitivity) (inducedMap : GoodReductionBound2) : ArithmeticStabilizerStatement := main_reduction4 w hSecondInput6 mem_roots_map_of_eval_eq_zero inducedMap up (exists_supported_translate_relation exists_theta_specialSet gp) (mulVec_surjective w auxInput5 complexMatrixEmbedding cn nb preserves_of_rel ge coordForm (exists_supported_translate_relation exists_theta_specialSet gp))

end PureShimura2.FrobeniusChartsAndTransfer.On2
