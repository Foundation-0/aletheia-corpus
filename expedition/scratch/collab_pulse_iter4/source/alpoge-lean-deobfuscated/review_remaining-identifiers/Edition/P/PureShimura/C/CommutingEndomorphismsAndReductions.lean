/- Reading edition
Shows matrices commute when all functional images commute, proves theta quotients at
special points are algebraic, and combines these with other inputs to derive uniform
residue and level witness statements.
-/

import P.PureShimura.M.ModelProjectionAndGaloisLift
import P.PureShimura.S.SemisimpleChevalleyGenerators
import P.PureShimura.P.PartnerSubalgebraMembership

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart SubFamily)

open LieAlgebra LieModule in
theorem commute_of_cartan_derivations {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases hyPos : y = 0
    · exact ⟨0, by simp [hyPos]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => hyPos (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem exists_root_of_pow_eq (sp : BoundedSymplecticDiagonalization) : TranscendenceStatement := by
  intro D y cm A B h
  have hd := fun a => CoordinateAgreement.mem_partner_subalgebra_iff (a := a) cm.1
  have hSubmoduleLe : D.partner y ≤ D.lieCenter (D.partner y) := fun a m => mem_centralizer_iff2.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, hUCondition⟩, hUMaximal⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (Vec2 D.n ℚ))
    {U | D.partner y ≤ U ∧ U ≤ D.lieCenter U} ⟨_, le_rfl, hSubmoduleLe⟩
  have hU : ∀ a ∈ D.lieCenter U, IsKilledByAd D y a := fun a m => (hd a).1 (mem_centralizer_iff2.2 fun x k => mem_centralizer_iff2.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (hUCondition (k x m))) (by
        rw [bounded_generated_field_properties, PrimeFiltrationFamily.killing_pairing_rat_cast_real, congrArg₂ dotProduct (ad_mul_vec_antisymm a x) rfl, neg_dotProduct, killing_ad_mulVec_left, mem_centralizer_iff2.1 (hUCondition (k x m)) x m]; simp)) i)
    by_contra q
    refine hUMaximal (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => mem_centralizer_iff2.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [ad_add, ad_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, mem_centralizer_iff2.1 (hUCondition i') w j', ad_mulVec_self, ad_mul_vec_antisymm w a, c w j', c z i']
  letI := LT.hModLoc D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.isKilling_of_period D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : SquareMatrix D.n ℚ) x, M.map κ *ᵥ permutationTags (countable_algebraicClosure_rat x) = permutationTags (countable_algebraicClosure_rat (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, permutationTags, countable_algebraicClosure_rat, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, permutationTags, countable_algebraicClosure_rat])).trans
    (adjoint_map_ringHom D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : Vec2 D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (permutationTags (countable_algebraicClosure_rat x)) = 0) → ∀ x ∈ degreeBlock U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have hAdZero4 : ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, mem_centralizer_iff2.1 (hUCondition k) z j]; ext; simp [permutationTags, countable_algebraicClosure_rat]) x i))
  have k : ∀ M : SquareMatrix D.n ℚ, (∀ a, IsKilledByAd D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ degreeBlock U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (hUCondition j))).1]; ext; simp [permutationTags, countable_algebraicClosure_rat]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ adLinear D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (permutationTags (countable_algebraicClosure_rat w)) = ad D.L ℂ (permutationTags (countable_algebraicClosure_rat w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (hUCondition j))).2]) ) x i))⟩
  have := commute_of_cartan_derivations ⟨degreeBlock U, fun i j => (hAdZero4 _ i _ j).symm.subst (motive := (· ∈ degreeBlock U)) (zero_mem _)⟩ hAdZero4 (fun z q => mem_rationalSpan_iff_forall_functional.2 fun φ => n _ fun x i => by
      have := mem_rationalSpan_iff_forall_functional.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [ad_mul_vec_antisymm, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ permutationTags (countable_algebraicClosure_rat x)))
      rw [ad_mul_vec_antisymm z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem map_functional_mul_rat {n : ℕ} (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (g : SquareMatrix n firstCoordsSubmodule) : (ratMatrixToAlgebra A * g).map φ = A * g.map φ ∧ (g * ratMatrixToAlgebra A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, ratMatrixToAlgebra, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem commute_of_functional_maps_commute {n : ℕ} {g g' : SquareMatrix n firstCoordsSubmodule} (h : ∀ φ ψ : firstCoordsSubmodule →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ firstCoordsSubmodule
  have e : ∀ g : SquareMatrix n firstCoordsSubmodule, ∃ s : Finset _, g = ∑ i ∈ s, b i • ratMatrixToAlgebra (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← ratEmbed_mul, ← ratEmbed_mul, h]) _).smul_right _
theorem congr_commute (hStabFixes3 : StabilizerFixesCentralizerModLevel) (hSpecialPair : TranscendenceStatement) {D : Datum2} {C : D.ThetaFamilyData} {σ τ y u v} (cm : D.IsSpecialPoint y) (m : C.GaloisCompatibleData σ y y u) (m' : C.GaloisCompatibleData τ y y v) :
    ∀ N, 0 < N → sameValueAt N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.GaloisCompatibleData σ y y u → ∀ (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) a, IsKilledByAd D y a → (smooth_hypersurfaces_result u - 1).map φ *ᵥ a = 0 ∧ Commute ((smooth_hypersurfaces_result u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_vec a a
    have f := (transports_iff_limMatrix w.c).1 ⟨d, A, A, p, e, e, fun N q i => hStabFixes3 D C σ y u m A (by
      rw [e, show countable_algebraicClosure_rat ((d : ℚ) • a) = (d : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [countable_algebraicClosure_rat], mulVec_smul, show _ *ᵥ countable_algebraicClosure_rat a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (map_functional_mul_rat φ _ _).1, ← (map_functional_mul_rat φ _ _).2, ← adjoint_ratEmbed, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (smooth_hypersurfaces_result u - 1) *ᵥ auxWidth a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize smooth_hypersurfaces_result u - 1 = g at this
    simpa [mulVec, dotProduct, auxWidth, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := commute_of_functional_maps_commute fun φ ψ => hSpecialPair D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [congr_iff_limMatrix_eq ((action_entry_compatible m).mul (action_entry_compatible m')) ((action_entry_compatible m').mul (action_entry_compatible m)), limMatrix_mul, limMatrix_mul]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem kerFixedField (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem special_point_theta_algebraic (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) {D : Datum2} (C : D.ThetaFamilyData) {y} (cm : D.IsSpecialPoint y) : HasBoundedAnnihilatingPolynomial C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C three_pos dvd_rfl cm i j)⟩

theorem special_residues_of_inputs : SpecialResiduesFromInputs := by
  classical
  intro idealUnit frameworkInput inertia_of_inputs fr hStabFixes3 hSpecialPair D C y p v cm hp
  have al := special_point_theta_algebraic idealUnit frameworkInput inertia_of_inputs C cm
  obtain ⟨k, _, hk⟩ := kerFixedField (thetaQuotientSet C 3 y)
  obtain ⟨t, ta, hAdZero4⟩ := exists_algebraic_point_separating hp v.V v.lt k
  refine ⟨insert t (thetaQuotientSet C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := exists_trivial_action_of_fixed_theta idealUnit three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := pow_mem6 q j
  generalize Q ^ j = M at q'
  have o : C.GaloisCompatibleData (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (PrimeFiltrationFamily.arithmeticAction_one_apply y).symm, fun _ _ => congr_refl2⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.GaloisCompatibleData g.toRingEquiv y y u → C.GaloisCompatibleData g'.toRingEquiv y y u' →
      C.GaloisCompatibleData (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.GaloisCompatibleData g.toRingEquiv y y u ∧ C.GaloisCompatibleData g⁻¹.toRingEquiv y y u' ∧ sameValueAt M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := exists_trivial_action_of_fixed_theta idealUnit three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, congr_one_mul_comm (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := hAdZero4 ⟨⟨⟨{g | ∃ u, C.GaloisCompatibleData g.toRingEquiv y y u ∧ sameValueAt M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using sameValueAt_mul2 b d⟩⟩, _, o, congr_refl2⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, congr_one_of_mul_congr_one b (congr_one_mul_comm (d M q'.1))⟩⟩ (thetaQuotientSet C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have hTripleQPos := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (exists_trivial_action_of_fixed_theta idealUnit hTripleQPos (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (coherent_congr_one_iff_of_dvd (action_entry_compatible e.1) hTripleQPos (Dvd.intro_left _ rfl)).2
        (sameValueAt_of_dvd (Dvd.intro_left _ rfl) e.2)⟩, (ord2 hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', sameValueAt_trans (sameValueAt_mul2 (sameValueAt_trans (sameValueAt_mul2 (congr_commute hStabFixes3 hSpecialPair cm a c M q'.1) congr_refl2) ?_) congr_refl2) d⟩
        simpa only [mul_assoc, mul_one] using sameValueAt_mul2 (congr_refl2 (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact sameValueAt_trans (congr_of_compatible fr m' m q'.1) c

theorem pointToModel_smul {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {g : T.G} {γ : IntGL D.n} (h : 1 * o.mat g = queryKey γ.1 * 1) (x : T.X) :
    point2 (D' := D) o 1 (g • x) = act2 γ (point2 (D' := D) o 1 x) := (pointToModel_smul_of_intertwine h x).trans (mulVec_castInt_eq _ _)
theorem gradingRep_of_identity_isogeny {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {g : T.G} {γ : IntGL D.n} {N : ℕ} {A} (l : GradingRep (D' := D) o 1 N A) (h : 1 * o.mat g = queryKey γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.level2 N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (intMatrixToRat_injective (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem good_reduction_residues_of_inputs : GoodReductionResiduesFromInputs := by
  classical
  intro idealUnit inertia_of_inputs frameworkInput hAuxInput sg fr ta st sp monoElt hVanishing15 pathValue D C
  obtain ⟨T, o, m, is⟩ := expTower hAuxInput C
  obtain ⟨hInitialCondition, hSizeCondition, -, -, hExistsA⟩ := monoElt T D D o 1 C m (hkBound5 D) is
  obtain ⟨ζ, hZetaMem, hVanishing15⟩ := hVanishing15 T D D o 1 C m (hkBound5 D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (frameworkInput D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_realSpan_top⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := hInitialCondition c cm.1
  replace r₀ := r₀ (special_point_theta_algebraic idealUnit frameworkInput inertia_of_inputs C cm)
  refine large_primes_mono_imp (large_primes_and_max (sg T m o.can.1) (large_primes_and_max ((sp T m m).2 x₀ r₀) (large_primes_valid_act D.n three_pos))) ?_
  rintro p V hp - ⟨hPCondition, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := pathValue D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, hXVCondition⟩ : ∃ x, point2 o 1 x = y ∧ m.CoordinatesIn AlgNumbers x ∧ m.CoordinateFamily V x := by
    obtain ⟨x, rfl, r⟩ := hInitialCondition y al.1
    obtain ⟨t, a, b⟩ := exists_rescale_good_and_algebraic (r al) (((hSizeCondition x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, pointToModel_units_smul t x, b, a⟩
  refine ⟨insert ζ (s ∪ thetaQuotientSet C 3 (point2 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := exists_trivial_action_of_fixed_theta idealUnit three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have theta_structure_properties := bounded_mul6 a3 (pow_mem6 q j)
  have hPointCondition := bounded_mul6 a3 theta_structure_properties
  obtain ⟨A, lv, l, hAForPoints⟩ := hExistsA _ theta_structure_properties.1 (Dvd.intro _ rfl)
  have hPathInput := ta T m V p hPCondition A l (hAForPoints p hp theta_structure_properties)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ hPointCondition).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, hPhiCondition, hPhiTransform, co, mv⟩ := hVanishing15 σ _ _ u₀ _ A (f ζ (by simp) hZetaMem) k₀ theta_structure_properties.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (correspondenceOfDatum C).tot _ σ _ _ u₀ hPointCondition.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := exists_congr_relating_targets k k'
  obtain ⟨g, hg⟩ := (monoElt T D D o 1 C m (hkBound5 D) is).2.2.1 _ _ (exists_denomIso_of_mem_congruence b).choose_spec
  have a := (is.level2 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (pointToModel_smul hg x ▸ k') (sameValueAt_trans c' c₀) fun i => (ev_smul_of_mem a i).trans (f _ (by simp) (isAlgebraic_ev r _)).symm
  have := congr_one_of_mem_congruence (gradingRep_of_identity_isogeny lv hg ((fr T m V p hPCondition A).1 l.op l.le hPathInput g a x ⟨hXVCondition.smul a, hXVCondition, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (isAlgebraic_ev r b) (ev_mem hXVCondition.1 t)) ((st T m V p hPCondition A σ Φ x₀ l hPathInput hPhiCondition i hPhiTransform co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (isAlgebraic_ev r₀ _)).symm) b t).2.2 _ (hXVCondition.smul a))
    rwa [map_sub (T.ev _), m1 b (m.mem_integral_iff.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have hQPowDvdTripleTriple : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (coherent_congr_one_iff_of_dvd (action_entry_compatible k) hPointCondition.1 hQPowDvdTripleTriple).2 (congr_one_of_mul_congr_one (sameValueAt_of_dvd (Dvd.intro_left _ rfl) this) (sameValueAt_of_dvd hQPowDvdTripleTriple (sameValueAt_trans (sameValueAt_symm (e _ hPointCondition.1)) (sameValueAt_trans c' c₀))))

theorem level_witness_of_inputs : LevelWitnessFromInputs := by
  classical
  intro idealUnit hAuxConstruction sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have theta_structure_properties := Nat.mul_pos three_pos q0
  refine ⟨3 * q, theta_structure_properties, large_primes_mono_imp sp fun p V hp _ sp h s y un => by_contra fun hContra3 => ?_⟩
  obtain ⟨k, _, hk⟩ := kerFixedField (insert (C.ζ 3) s)
  obtain ⟨π, hPiMem, p0, p1, hπ⟩ := exists_uniformizer5 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, HasBoundedAnnihilatingPolynomial C y → baseDim (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, UniformResiduesBelowDepth V C (3 * q) (insert (C.ζ 3) s) y → ¬ inSomeLocalChart (p := p) ⟨V, h⟩ C y → baseDim (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u hContra3 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => hContra3 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := Siegel2.ValuationGaloisDescent.exists_poly_derivation_extends k (Siegel2.ValuationGaloisDescent.isAut_of Siegel2.F.complex_extensions_and_independence) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => theta_quotient_eq_of_compatible three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u hContra3 dp
      obtain ⟨α, b, k, hAlphaCondition, le, hWitnessConclusion⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (uniformResidues_translate idealUnit hAuxConstruction k theta_structure_properties (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (coherent_congr_one_iff_of_dvd (action_entry_compatible m) (pow_pos theta_structure_properties 2) d).2 (sameValueAt_of_dvd d (c 2))) (mt hWitnessConclusion hContra3) hAlphaCondition) 2)
  obtain ⟨j, n, w⟩ := exists_dominant_index V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y un.1.1
  have dp : baseDim (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := norm_le_of_scaled_bound2 hp V h (al _ _ un.1 dp) (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k hPiMem) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (mono32 (Finset.subset_insert _ _) un) hContra3 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end PureShimura2.isBoundedMeasurable2
