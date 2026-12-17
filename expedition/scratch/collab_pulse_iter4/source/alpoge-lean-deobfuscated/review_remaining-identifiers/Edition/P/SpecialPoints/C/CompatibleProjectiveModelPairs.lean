/- Reading edition
Establishes invariance under base point changes and enlargement of bounds, then constructs
compatible projective models for intersections with principal congruence subgroups.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.SpecialPoints.T.TowerBoundsForUniformCoordinates
import P.SpecialPoints.H.HermitianDomainBasepointInvariance
import P.SpecialPoints.I.ImportedThetaModelComparison
import P.SpecialPoints.P.PairedOrbitsAndTwoVarietyBounds
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.G.GeneratingSectionsAndDimension
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.ThetaEval.CongruenceCountingBounds
section
open PureShimura2 MvPolynomial Closure3 U.CoordPolynomial
variable {n r M R R' : ℕ} {L : LieLattice2 n} {J J' : Fin n → ℝ} {θ : Fin r → Frame2 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem projective_model_iff_domain_model : ProjectiveModel2 L J θ Λ R ζ ↔ ThetaModelOnDomain L (hermitianDomain2 L J) (complexDimension2 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (is_form_iff_on_domain L).1 (c i), fun j f hf => e j f ((is_form_iff_on_domain L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (is_form_iff_on_domain L).2 (e i), fun j f hf => g j f ((is_form_iff_on_domain L).1 hf)⟩, p, q, s, t⟩⟩
theorem congruence_model_iff_imported_model : ProjectiveModel2 L J θ (level2 L J M) R ζ ↔ ImportedModel L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem projective_model_mono (h : ProjectiveModel2 L J θ Λ R ζ) (l : R ≤ R') : ProjectiveModel2 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, SizeAtMost2 R P → SizeAtMost2 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem projective_model_change_basepoint (m : J ∈ hermitianDomain2 L J') (h : ProjectiveModel2 L J θ Λ R ζ) : ∃ θ', ProjectiveModel2 L J' θ' Λ R ζ ∧ cone2 L J' θ' = cone2 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', ThetaModelOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (fun _ => Λ) θ' 0 R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ := by
    rw [← hermitian_domain_eq_of_mem L m, ← complex_dimension_eq_of_mem L m]
    exact ⟨θ, projective_model_iff_domain_model.1 h, rfl⟩
  exact ⟨θ', projective_model_iff_domain_model.2 p, q⟩
theorem model_pair_change_basepoint (m : J ∈ hermitianDomain2 L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨thetaNew, hModelFst, hModelSnd⟩ := projective_model_change_basepoint m b
  obtain ⟨θ', c1, c2⟩ := projective_model_change_basepoint m (congruence_model_iff_imported_model.2 c)
  rw [congruence_subgroup_eq_of_domain_eq (hermitian_domain_eq_of_mem L m)] at c1
  exact ⟨r, r', thetaNew, θ', g, ζ, Z, a, hModelFst, congruence_model_iff_imported_model.1 c1, fun y u => by rw [hModelSnd, c2]; exact d y ((hermitian_domain_eq_of_mem L m).ge u)⟩
theorem stepIndex {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel Closure3 U.CoordPolynomial MvPolynomial

theorem lt_ack_iterate_one (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem lA2 (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem model_pair_mono {n M R R' : ℕ} {L : LieLattice2 n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, projective_model_mono b l, congruence_model_iff_imported_model.1 (projective_model_mono (congruence_model_iff_imported_model.2 c) l), d⟩
section
variable {D : Datum2} {M k r j N m c : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (IntGL D.n)}
theorem triv (z : ScaleAtLeast65536 c) : ApproximableFamily D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.level2 M) 0 ∧
    productCoeff c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ Corresponds (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => bounded_polynomial_root_of_idempotent z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [ThetaEval.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem exists_bounded_augmented_index (z : ScaleAtLeast65536 c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨show r ≤ c by omega⟩
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨show j ≤ c by omega⟩
  have : levelPowerOperator (hFrame7 z) m 0 := ⟨show m ≤ c by omega⟩
  have : levelPowerOperator (hFrame7 z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), le_ack_six_of_scale_bound z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (hCubeMul : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : HasLocalProductExpansion.LaurentPoly D M θ k)
include M0 hCubeMul B wt
theorem eq_zero_of_zsmul_eq_zero (hFlatRep : AugmentedCoordinateModelBound) (re : GramDeterminantAndGenerationBounds) (hFinMod : ProjectiveModelOfCoordinates) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.level2 M ≤ D.level2 1) (hjPos : 0 < j) (z : ScaleAtLeast65536 c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (redMap : coeffBound2 c (· ∈ natSmulCancels D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : productCoeff c Φ)
    (c1 : ApproximableFamily D M (k * j) u Γ q) (hCorresp : Corresponds Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, hTriv⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have hBigA : 65536 ≤ A 1 c := Nat.le_trans z (lA2 c)
  obtain ⟨ζ, hFinMod⟩ := hFinMod (A 1 c) hBigA
  have hDegPos : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := exists_bounded_augmented_index (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := exists_bounded_augmented_index (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, hThetaSpec, hThetaProp⟩ := @hFinMod D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => augmentedCoords 𝒯 j (θ y) (u y q)) n₁ e₁ hDegPos l₁
    (hFlatRep D M k r θ 𝒯 M0 hCubeMul B wt one j N m u Γ q Φ c hjPos z l redMap p c1 hCorresp)
    (re D M k r θ 𝒯 M0 hCubeMul B wt one j N m u Γ q hjPos c1)
  obtain ⟨θ', hTheta2Spec, hTheta2Prop⟩ := @hFinMod D (D.level2 M) le (k * (j + 1)) _ (_) (fun y => augmentedCoords 𝒯 j (θ y) Fin.elim0) n₂ e₂ hDegPos l₂
    (hFlatRep D M k r θ 𝒯 M0 hCubeMul B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c hjPos z (by omega) redMap p2 c2 hTriv)
    (re D M k r θ 𝒯 M0 hCubeMul B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 hjPos c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), hThetaSpec, congruence_model_iff_imported_model.1 hTheta2Spec,
    fun y u => ⟨hThetaProp y u, (hTheta2Prop y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem cast_val_of_dvd (aevalTower_aeval_scaled : SeparatingFormsExist) (sh : EquivariantFamilyOfSeparatingForms) {F : ℕ → ℕ} {R R' : ℕ} (Q : ThetaCoordinateBounds.BoundedFormData F D R) (h : R ≤ R') (v : SubdataAndModularForms.GradingRep D Γ R') (le : Γ ≤ D.level2 M)
    (i0 : Γ.relIndex (D.level2 M) ≠ 0) (z : ScaleAtLeast65536 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.domainComplexDimension D, ∃ (u : _ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ), ∃ o, ApproximableFamily D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le hCubeMul i0 (fun n f => Q.dim R' h Γ _ n f v)
    (aevalTower_aeval_scaled D M k r θ 𝒯 M0 hCubeMul B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (aevalTower_aeval_scaled : SeparatingFormsExist) (sh : EquivariantFamilyOfSeparatingForms) (scaleChain : BoundedFiberPolynomialExists) (hFlatRep : AugmentedCoordinateModelBound) (re : GramDeterminantAndGenerationBounds) (hFinMod : ProjectiveModelOfCoordinates) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.level2 M ≤ D.level2 a) (Q : ThetaCoordinateBounds.BoundedFormData F D ((scaleOfGrowthBound g b).affineLineGrading 1)) (finiteIndex : Index2 D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (scaleOfGrowthBound g b).affineLineGrading 2) (neg_one_zpow_mul_self3 : k ≤ (scaleOfGrowthBound g b).affineLineGrading 2) (redMap : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.level2 M) M ((scaleOfGrowthBound g b).affineLineGrading 99) := by
  obtain ⟨T, t1, t2⟩ := finiteIndex.2
  obtain ⟨i0, hIndexSpec⟩ := stepIndex (Λ := D.level2 M) fun γ u => t2 γ (((PureShimura2.L.canonical_heights_holds3 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 hIndexSpec
  have v := SubdataAndModularForms.J.grading_rep (D := D) PureShimura2.L.canonical_heights_holds3 M0
  rw [inf_eq_left.2 (le 3 hCubeMul)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.level2 M) (D.level2 M) (D.level2 3) inf_le_right (le 3 hCubeMul)
  obtain ⟨j, hjEq⟩ : ∃ j, j = A 1 ((scaleOfGrowthBound g b).affineLineGrading 2) := ⟨_, rfl⟩
  have hJCastNonneg : 0 < j := (Nat.zero_le _).trans_lt ((lt_ack_iterate_one _).trans_eq hjEq.symm)
  have : levelPowerOperator (scaleOfGrowthBound g b) M 0 := ⟨l⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨l'⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r 2 := ⟨n1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) k 2 := ⟨neg_one_zpow_mul_self3⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) j 3 := ⟨hjEq.le.trans (ack_iterate_le g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (scaleOfGrowthBound g b).affineLineGrading 3 := le_affineLineGrading_of_le _ _ _
  obtain ⟨m, m1, u, q, hConstruct⟩ := cast_val_of_dvd M0 hCubeMul B wt aevalTower_aeval_scaled sh Q (R' := (scaleOfGrowthBound g b).affineLineGrading 3) (scaleOfGrowthBound g b).up ⟨inf_le_right.trans (le 3 hCubeMul),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (hIndexSpec.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((scaleOfGrowthBound g b).exists_model_with_given_periods 2) (le_affineLineGrading_of_le _ _ _) n1 neg_one_zpow_mul_self3 hjEq.ge
  generalize (Γ ⊓ D.level2 M).relIndex (D.level2 M) = N at u q hConstruct hIndexSpec
  have : levelPowerOperator (scaleOfGrowthBound g b) N 0 := ⟨hIndexSpec.trans t1⟩
  have a2 : (scaleOfGrowthBound g b).affineLineGrading 4 * (k * j + 1) ^ D.n ≤ (scaleOfGrowthBound g b).affineLineGrading 9 := le_affineLineGrading_of_le _ _ _
  have : levelPowerOperator (scaleOfGrowthBound g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((scaleOfGrowthBound g b).succ_of_scale_by_q 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (scaleOfGrowthBound g b).affineLineGrading 12 := le_affineLineGrading_of_le _ _ _
  have hSumLe : r + j + m ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := le_affineLineGrading_of_le _ _ _
  have hFScale : F ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 12 := ((scaleOfGrowthBound g b).succ_of_scale_by_q 1).ge.trans (scaleOfGrowthBound g b).up
  obtain ⟨Φ, u', q', p1, c1, valuation_condition_algebraic_iff⟩ := scaleChain D M k r θ 𝒯 M0 hCubeMul B wt j N m u _ q _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 12) a3
    (ThetaCoordinateBounds.congruence_generation_mono (Q.gen _ le_rfl M ⟨M0, hCubeMul, le_affineLineGrading_of_le _ _ _⟩) hFScale) (P.predicate_bound_mono redMap (scaleOfGrowthBound g b).up) hConstruct
  have e : A 20 ((scaleOfGrowthBound g b).affineLineGrading 12) ≤ (scaleOfGrowthBound g b).affineLineGrading 15 := (ack_iterate_le g b 12 3 le_rfl).trans (scaleOfGrowthBound g b).up
  have e' : A 1 ((scaleOfGrowthBound g b).affineLineGrading 15) ≤ (scaleOfGrowthBound g b).affineLineGrading 16 := (ack_iterate_le g b 15 1 le_rfl).trans (scaleOfGrowthBound g b).up
  exact model_pair_mono (eq_zero_of_zsmul_eq_zero M0 hCubeMul B wt hFlatRep re hFinMod one (le 1 (one_dvd M)) hJCastNonneg ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) hSumLe (le_affineLineGrading_of_le _ _ _) (P.predicate_bound_mono redMap (scaleOfGrowthBound g b).up)
    ⟨p1.1.trans e, fun μ => bounded_polynomial_root_mono (p1.2 μ) e⟩ c1 valuation_condition_algebraic_iff) ((ack_iterate_le g b 16 3 e').trans (scaleOfGrowthBound g b).up)
end
theorem pair2 : ModelPairConstruction := fun aevalTower_aeval_scaled sh scaleChain hFlatRep re hFinMod F ok al n L J M s m sl M0 hCubeMul l Γ finiteIndex => by
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hGradingOk : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := ok.hyPos n L _ b (hGradingOk 0) J m
  rw [← congruence_subgroup_eq_of_domain_eq (hermitian_domain_eq_of_mem L hFirstCond)]
  refine model_pair_change_basepoint hFirstCond ?_
  replace finiteIndex : Index2 L J' Γ s := by
    unfold Index2 at finiteIndex ⊢
    rwa [is_aut_eq_of_domain_eq (hermitian_domain_eq_of_mem L hFirstCond)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hGradingOk 1, hSum⟩
  have lv : logT M ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨M0, hCubeMul, l.trans (o 1)⟩
  obtain ⟨S, N, hSNSpec⟩ := exists_choice_with_source ok.hFinMod
  have e2 := (scaleOfGrowthBound g b).succ_of_scale_by_q 1
  have u0 : hFirstFamily ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (ok.inducedMap.1.hAtZero3 _).trans e2.ge
  obtain ⟨n1, ⟨k, neg_one_zpow_mul_self3, -, hFstProp, hCoordForm, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.coordinate_map_of_bracket_preserving (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.inducedMap D D α 0 M M _ sd sd lv lv a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have redMap : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X ((S.C D).θ M)) := P.predicate_bound_mono ((((IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) (P.predicate_bound_mono gp u0)).comp _
    (fun x => (x, x)) _).isFormula_congr fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((scaleOfGrowthBound g b).up (by decide))
  have B := ((S.C D).base M M0 hCubeMul).1
  have projMem := fun γ => ((PureShimura2.L.canonical_heights_holds3 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.level2 M ≤ D.level2 a := fun a d γ u =>
    ((PureShimura2.L.canonical_heights_holds3 D a).1 γ).2 ⟨(projMem γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((projMem γ u).2 i j)⟩
  have wt : HasLocalProductExpansion.LaurentPoly D M ((S.C D).θ M) k := ⟨hFstProp, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (Coordinates3.homogeneous_coefficients_eval hCoordForm p).1 e, fun γ u y v => by
    rw [e y v, e _ ((projMem γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (Coordinates3.homogeneous_coefficients_eval hCoordForm p).2 γ u y v⟩⟩⟩
  exact model_pair_mono (mid M0 hCubeMul B wt aevalTower_aeval_scaled sh scaleChain hFlatRep re hFinMod g b one le (al D _ sd).1 ⟨finiteIndex.1, finiteIndex.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (hGradingOk 0).1 (n1.trans u0) (neg_one_zpow_mul_self3.trans u0) redMap) (G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 s b)

end PureShimuraBounds2.ThetaEval.CongruenceCountingBounds
