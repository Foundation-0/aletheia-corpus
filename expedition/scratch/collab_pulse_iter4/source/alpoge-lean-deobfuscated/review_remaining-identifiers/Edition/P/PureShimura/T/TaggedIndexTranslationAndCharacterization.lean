/- Reading edition
Defines translation stability of tagged indices for large primes and a coordinate step
existence property, then combines many supporting hypotheses to derive both properties and
the full tagged index characterization.
-/

import P.PureShimura.P.PairedFlagTransferAndComparisons
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.E.EnvironmentDimensionUltraproduct
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.L.LargePrimeQuantifierCombinators
import P.PureShimura.L.LevelTwoIntegralConjugationStatement
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.On2
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel queryKey)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : Datum2} {𝒞 : D.ThetaFamilyData} {α α' β β' : SquareMatrix D.n ℚ} {e : Environment D 𝒞 p} {E E' Z Z' : EnvironmentMatrix e}
  {y : Vec2 D.n ℝ} {b : LevelStructure2 e (3 * M)} {b' : LevelStructure2 e (3 * M')} {n n' : MatrixGroup e} {x : ℂ}
section
variable (h3 : 3 < p) (up : normProduct.DimensionUltraproduct e.𝒜)
include h3 up
end
def TaggedIndexTranslationStable : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => (∀ N α y β β' α', TaggedIndex e N α y → SubmoduleModel D p β → SubmoduleModel D p β' → α' * β = β' * α →
    IsBoundedIsogeny D D (p ^ (2 * N)) α' → normProduct.Eqv p 3 α' 1 → TaggedIndex e N α' (translateWitt β y)) ∧
  ∀ N α β y, TaggedIndex e N α (translateWitt β y) → SubmoduleModel D p β → ∃ β' α₀, SubmoduleModel D p β' ∧ β' * α₀ = α * β ∧ TaggedIndex e N α₀ y
theorem param_assembly (exists_theta_specialSet : QuasiperiodicLiftFromTaggedIndex) (gp : GroupStructureAndHeckeTori) : TaggedIndexTranslationStable := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp exists_theta_specialSet <| forAllLargePrimesEnv_mp gp <| forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ gp _ exists_theta_specialSet => by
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
  exact ⟨β', _, k', by rw [← mul_assoc, admissible_mul_inv b', one_mul], this⟩)
def TaggedIndexExistsWithCoordStep : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 25)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N E₀, firstRadius e E₀ → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ α, TaggedIndex e N α D.y₀ ∧ HasDominatedTranslate α (netParams e n * E₀) (p ^ (2 * N))
theorem tagged_index_exists_of_axioms (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (cn : InitialStructureAndFrobeniusCriterion) (nb : UniversalChartLiftData) (preserves_of_rel : EqualizerImageLower) (ge : TaggedSlotExistence) (coordForm : QuasiperiodicLiftProperties2) (tr : TaggedIndexTranslationStable) : TaggedIndexExistsWithCoordStep := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cn)) <| forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_mp preserves_of_rel <| forAllLargePrimesEnv_mp ge <| forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp tr <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight integrality_statement)) <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ K _ tr _ coordForm _ ge _ preserves_of_rel _ nb _ cn _ complexMatrixEmbedding N E₀ mem_roots_map_of_eval_eq_zero n hn => by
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
  exact ((uniform_comparison_unit u).symm.trans (uniform_comparison_unit (s2.1.map z.mapMatrix))).mul _)
theorem tagged_index_characterization_of_exists (w : boundedFiberWitnesses) (hSecondInput6 : FiniteCosetRepresentatives2) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (inducedMap : TaggedIndexHeightBounds) (up : DimensionUltraproductEnv) (tr : TaggedIndexTranslationStable) (hFinalInput11 : TaggedIndexExistsWithCoordStep) : TaggedIndexCharacterization := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc hSecondInput6) <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp inducedMap <| forAllLargePrimesEnv_mp up <| forAllLargePrimesEnv_mp tr <| forAllLargePrimesEnv_mp hFinalInput11 <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight integrality_statement)) <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ K _ hFinalInput11 _ tr _ up _ inducedMap _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ hSecondInput6 N β hBetaAux9 => by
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
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, admissible_inv_mul h, mul_one] : α' = castMap2 γ * α)⟩)
theorem tagged_index_characterization_of_axioms (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (gp : GroupStructureAndHeckeTori) (cn : InitialStructureAndFrobeniusCriterion) (hSecondInput6 : FiniteCosetRepresentatives2) (up : DimensionUltraproductEnv) (nb : UniversalChartLiftData) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (preserves_of_rel : EqualizerImageLower) (coordForm : QuasiperiodicLiftProperties2)
    (ge : TaggedSlotExistence) (exists_theta_specialSet : QuasiperiodicLiftFromTaggedIndex) (inducedMap : TaggedIndexHeightBounds) : TaggedIndexCharacterization := tagged_index_characterization_of_exists w hSecondInput6 mem_roots_map_of_eval_eq_zero inducedMap up (param_assembly exists_theta_specialSet gp) (tagged_index_exists_of_axioms w auxInput5 complexMatrixEmbedding cn nb preserves_of_rel ge coordForm (param_assembly exists_theta_specialSet gp))
end PureShimura2.FrobeniusChartsAndTransfer.On2
