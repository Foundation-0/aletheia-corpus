/- Reading edition
Restates the full reduction, level three Galois lift, uniform residue, level witness and
Hecke bound statements with uniform growth bounds, proving each from the corresponding
inputs.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.R.ReductionEquivalenceTransport

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart)
variable {T : AuxiliaryBounds} {D D' : Datum2} {o : TorsionExponents T D} {α : weights5 D'.n D.n ℚ} {C : D'.ThetaFamilyData} {m : T.termModel} {x : T.X} {g g' : T.G} {γ γ' : IntGL D'.n}
theorem uniform_full_reduction_of_ground {ℱ : ℕ → ℕ} (hGround8 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (sp : PureShimuraBounds2.M.ReductionDenominatorBound ℱ) : PureShimuraBounds2.M.GoodReductionOutsideModelBound (PureShimuraBounds2.hxPolar ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  PureShimuraBounds2.M.large_primes_mono_imp (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (hGround8.hMax2 2)
theorem uniform_level3_galois_lift (S : Scheme2) : PureShimuraBounds2.M.Level3GaloisActionLift S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨b1, b2, -⟩ := model_projection_properties T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.positivePowerValues_transport
  obtain ⟨Φ, isFormula_set_eq, hFixedPair, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have hEvEquivariant : ∀ {x x'}, T.SingleStepContraction σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.z_mem_invariants i g (l.le a), hFixedPair]
  have key : ∀ x x' v, C.GaloisCompatibleData σ (point2 (D' := D) o 1 x) (point2 (D' := D) o 1 x') v → sameValueAt (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.SingleStepContraction σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (sameValueAt_trans b (sameValueAt_symm c))
    simpa [unit_eq_one_of_coords_fixed fun i => (hEvEquivariant q i).trans (e i).symm] using q
  refine ⟨Φ, isFormula_set_eq, hFixedPair, fun f r g a => eq_of_agree_on_eigenvectors fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := exists_conj_preimage2 inverse_matching_holds (T := correspondenceOfDatum C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (b2 x').1
  obtain ⟨x, rfl, -⟩ := b1 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.level2 _).1 (inv_mem a)
  have hEvConj : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [ev_smul_z, ← hEvEquivariant q i]
  rw [← pointToModel_units_smul (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (sameValueAt_trans e c) hEvConj _ (m.mem_integral_iff.1 (l.diagonal_equalizer_stable ⊤ a (mem_B_top_of_invariant r))).1, ev_rho, ev_rho]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (congr_one_conj_of_mul_eq_one γ.mul_inv (sameValueAt_trans e c)) (fun i => by rw [ev_smul_of_mem (inv_mem a), ev_smul_of_mem (inv_mem a), hEvConj]) f r).symm
  rw [pointToModel_smul_of_intertwine w, pointToModel_smul_of_intertwine w, mulVec_castInt_eq, mulVec_castInt_eq]
  exact action_compatible ((inverse_matching_holds _ (correspondenceOfDatum C) _ _ _ _ n).2.2.1 γ t).2 t
end PureShimura2.isBoundedMeasurable2
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart SubFamily)
theorem uniform_good_reduction_residues {ℱ : ℕ → ℕ} {S : Scheme2} (hGround8 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (idealUnit : Siegel2.F.GaloisTransitivity) (fr : explicitStabilizerConstants) (ta : KummerInertiaRootGeneration) (st : vanishingCriterion) (monoElt : ModelProjectionProperties) (hVanishing15 : Level3GaloisActionLift) (unitaryLieAlgebra : SpecialPointsUniformResidues)
    (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (sg : PureShimuraBounds2.M.GoodReductionOutsideModelBound ℱ) (selectionMatrix : PureShimuraBounds2.M.BoundedSpecialPointAndAdmissibleData ℱ) (hk : PureShimuraBounds2.M.DomainModelTransitionAndLift ℱ S) : PureShimuraBounds2.M.UniformResiduesForCoprimeLevels (PureShimuraBounds2.hxPolar ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := hGround8.selectCoordinateBlock s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree e₀ s₀ PureShimuraBounds2.M.logT_three2
  have is := z₀.is
  obtain ⟨b1, b2, -, -, hExistsA⟩ := monoElt T D D o 1 C m (hkBound5 D) is
  obtain ⟨ζ, hZetaMem, hVanishing15⟩ := hVanishing15 T D D o 1 C m (hkBound5 D) is
  obtain ⟨c, cm, cs⟩ := (selectionMatrix D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.inner_frame_apply_eq_matrix_sum).2 c cm cs
  obtain rfl : point2 (D' := D) o 1 x₀ = c := q
  have r₀ := xs.embed2
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (sg T m _ z₀.hasBoundedModelData) (PureShimuraBounds2.M.large_primes_and_max xs.point2 (PureShimuraBounds2.M.large_primes_valid_act hGround8 R D.n three_pos))) ?_
  rintro p V hp - ⟨hRelation3, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := unitaryLieAlgebra D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, hXVCondition⟩ : ∃ x, point2 o 1 x = y ∧ m.CoordinatesIn AlgNumbers x ∧ m.CoordinateFamily V x := by
    obtain ⟨x, rfl, r⟩ := b1 y al.1
    obtain ⟨t, a, b⟩ := exists_rescale_good_and_algebraic (r al) (((b2 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, pointToModel_units_smul t x, b, a⟩
  refine ⟨insert ζ (s ∪ thetaQuotientSet C 3 (point2 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := exists_trivial_action_of_fixed_theta idealUnit three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have theta_structure_properties := bounded_mul6 a3 (pow_mem6 q j)
  have hPointCondition := bounded_mul6 a3 theta_structure_properties
  obtain ⟨A, lv, l, hAForPoints⟩ := hExistsA _ theta_structure_properties.1 (Dvd.intro _ rfl)
  have intervalProjection2 := ta T m V p hRelation3 A l (hAForPoints p hp theta_structure_properties)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ hPointCondition).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, isFormula_set_eq, hFixedPair, co, mv⟩ := hVanishing15 σ _ _ u₀ _ A (f ζ (by simp) hZetaMem) k₀ theta_structure_properties.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (correspondenceOfDatum C).tot _ σ _ _ u₀ hPointCondition.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := exists_congr_relating_targets k k'
  obtain ⟨g, hg⟩ := (monoElt T D D o 1 C m (hkBound5 D) is).2.2.1 _ _ (exists_denomIso_of_mem_congruence b).choose_spec
  have a := (is.level2 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (pointToModel_smul hg x ▸ k') (sameValueAt_trans c' c₀) fun i => (ev_smul_of_mem a i).trans (f _ (by simp) (isAlgebraic_ev r _)).symm
  have := congr_one_of_mem_congruence (gradingRep_of_identity_isogeny lv hg ((fr T m V p hRelation3 A).1 l.op l.le intervalProjection2 g a x ⟨hXVCondition.smul a, hXVCondition, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (isAlgebraic_ev r b) (ev_mem hXVCondition.1 t)) ((st T m V p hRelation3 A σ Φ x₀ l intervalProjection2 isFormula_set_eq i hFixedPair co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (isAlgebraic_ev r₀ _)).symm) b t).2.2 _ (hXVCondition.smul a))
    rwa [map_sub (T.ev _), m1 b (m.mem_integral_iff.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have hQPowDvdTripleTriple : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (coherent_congr_one_iff_of_dvd (action_entry_compatible k) hPointCondition.1 hQPowDvdTripleTriple).2 (congr_one_of_mul_congr_one (sameValueAt_of_dvd (Dvd.intro_left _ rfl) this) (sameValueAt_of_dvd hQPowDvdTripleTriple (sameValueAt_trans (sameValueAt_symm (e _ hPointCondition.1)) (sameValueAt_trans c' c₀))))
theorem uniform_level_witness {ℱ : ℕ → ℕ} {S : Scheme2} (hGround8 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (idealUnit : Siegel2.F.GaloisTransitivity) (normExponent : boundedWeightRealization) (sp : PureShimuraBounds2.M.SimilitudeValuationSquaring ℱ S) : PureShimuraBounds2.M.LevelWitnessToGoodReduction (PureShimuraBounds2.hxPolar ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := hGround8.selectCoordinateBlock s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have theta_structure_properties := Nat.mul_pos three_pos q0
  have := hGround8.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, theta_structure_properties, PureShimuraBounds2.M.large_primes_mono_imp sp fun p V hp _ sp h s y un => by_contra fun hContra3 => ?_⟩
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
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (uniformResidues_translate idealUnit normExponent k theta_structure_properties (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (coherent_congr_one_iff_of_dvd (action_entry_compatible m) (pow_pos theta_structure_properties 2) d).2 (sameValueAt_of_dvd d (c 2))) (mt hWitnessConclusion hContra3) hAlphaCondition) 2)
  obtain ⟨j, n, w⟩ := exists_dominant_index V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y un.1.1
  have dp : baseDim (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := norm_le_of_scaled_bound2 hp V h (al _ _ un.1 dp) (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k hPiMem) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (mono32 (Finset.subset_insert _ _) un) hContra3 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end PureShimura2.isBoundedMeasurable2
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T PureShimura2.ModPFrobenius
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart SubFamily ShiftChainCondition SubFamilyIsogenyCompatible)
variable {T : AuxiliaryBounds} {D D' E : Datum2} {o : TorsionExponents T D} {m m' : T.termModel} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem uniform_good_reduction_hecke_bounds {ℱ : ℕ → ℕ} {S : Scheme2} (hGround8 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (ignoreExtra : LevelThreeActsFreely) (fr : explicitStabilizerConstants) (ta : KummerInertiaRootGeneration) (bv : ReductionTransferUnderTranslation) (h2 : LevelTransport) (monoElt : ModelProjectionProperties)
    (b2 : ReductionMatchesSubfamily) (normExponent : boundedWeightRealization) (unitaryLieAlgebra : SpecialPointsUniformResidues) (hDim10 : PureShimuraBounds2.M.ExistsJointDomainModels ℱ S) (d1 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (sg : PureShimuraBounds2.M.GoodReductionOutsideModelBound ℱ) (hCore15 : PureShimuraBounds2.M.UniformResiduesForCoprimeLevels ℱ S) (dl : PureShimuraBounds2.M.LevelWitnessToGoodReduction ℱ S) : PureShimuraBounds2.M.GoodReductionAndHeckeBounds (PureShimuraBounds2.hxPolar ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := hGround8.selectCoordinateBlock s₀.1
  have := s₀.2.1.1
  have hDefinable : ∀ D D' : Datum2, PureShimuraBounds2.isBoundedDatum D R → PureShimuraBounds2.isBoundedDatum D' R → PureShimuraBounds2.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, IsBoundedIsogeny D D' d α → HasBoundedAnnihilatingPolynomial (S.C D) y → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y →
      inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D') (translateWitt α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (hCore15 D _ R rfl s₀) (PureShimuraBounds2.M.large_primes_and_max k (PureShimuraBounds2.M.large_primes_valid_act hGround8 (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have hThreeMulDSqPos := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ thetaQuotientSet (S.C D) (3 * d ^ 2) y)) _ (uniformResidues_translate idealUnit normExponent e q (Finset.mem_insert_self _ _)
      (mono32 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := exists_trivial_action_of_fixed_theta idealUnit hThreeMulDSqPos (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact sameValueAt_trans (congr_of_compatible ignoreExtra n' n hThreeMulDSqPos) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, IsBoundedIsogeny D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : Place2 p) {N}, TaggedIndex m v.V p →
      N ∈ coprimeLevelSet D'.n p → 3 ∣ N → ∃ A, GradingRep o α N A ∧ m.logT A ∧ m.EtaleIdentityChart v.V A ∧ ∀ x x', SubFamily v C N 0 (point2 o α x) (point2 o α x') ↔
        ∃ s s' : ℂˣ, m.sameValueAt v.V A (s • x) (s' • x') := fun h is p v N hRelation3 al t =>
    let ⟨A, a, b, c⟩ := (monoElt _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ hRelation3 A b (c p hRelation3.1 al)
    ⟨A, a, b, e, b2 _ _ _ _ _ _ _ h is p v N A hRelation3 al.1 t a e⟩
  have t1 : PureShimuraBounds2.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ coprimeLevelSet D.n p, ShiftChainCondition (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.slotDegree rfl s₀ PureShimuraBounds2.M.logT_three2
    have is := z₀.is
    obtain ⟨c1, -, hIdentitySpec, -⟩ := monoElt T D D o 1 _ m (hkBound5 D) is
    refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (sg T m _ z₀.sz.2.2.2.1) (PureShimuraBounds2.M.large_primes_valid_act hGround8 R D.n three_pos)) fun p V _ _ ⟨hRelation3, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.level2 g).symm
    obtain ⟨A, l, n, intervalProjection2, k⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 (bounded_mul6 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, normProduct.ratMatrixToComplex (queryKey γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p hRelation3 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.level2 g).1 a
      exact ⟨γ, b, pointToModel_smul e x ▸ (k _ _).2 ⟨s, s', T.stabilizer_proj_eq_of_cond_indep g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := hIdentitySpec _ _ (exists_denomIso_of_mem_congruence a).choose_spec
      have b := (is.level2 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((pointToModel_smul e x).symm ▸ sp)
      exact gradingRep_of_identity_isogeny l e ((fr T m V p hRelation3 A).1 n.op n.le intervalProjection2 g b _ (sameValue_smul_of_scalar n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : PureShimuraBounds2.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max k (PureShimuraBounds2.M.large_primes_valid_act hGround8 (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := unitaryLieAlgebra D (S.C D) y p ⟨V, h⟩ (((frameworkInput D).2.1 y i).2 z) hp; a h s y (u Q b)
  have hDefinableD : PureShimuraBounds2.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, IsBoundedIsogeny D D' d α → (∀ y, inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D') (translateWitt α y)) ∧
      ∀ M ∈ coprimeLevelSet D.n p, d ∈ coprimeLevelSet D.n p → ∀ y y', SubFamily (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        SubFamily (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (translateWitt α y) (translateWitt α y') := by
    by_cases ex : ∃ α d, IsBoundedIsogeny D D' d α
    swap
    · exact PureShimuraBounds2.M.large_primes_of_forall fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : Datum2, weights5 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := hDim10 D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨hkBound5 D, s₀, PureShimuraBounds2.M.logT_three2⟩, h₀, s₁, PureShimuraBounds2.M.logT_three2⟩)
    obtain ⟨m, z₀⟩ : ∃ m, PureShimuraBounds2.M.Support2 (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, PureShimuraBounds2.M.Support2 (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := monoElt T D D o 1 _ m (hkBound5 D) is
    obtain ⟨-, hAlphaSpec, -⟩ := monoElt T D D' o α₀ _ m' h₀ is'
    refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (PureShimuraBounds2.M.large_primes_and_max (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (PureShimuraBounds2.M.large_primes_and_max (PureShimuraBounds2.M.large_primes_and_max (hDefinable D D' s₀ s₁) (hDefinable D' D s₁ s₀)) (PureShimuraBounds2.M.large_primes_valid_act hGround8 R D.n three_pos)))
      fun p V _ _ ⟨⟨hRelation3, hTargetCondition⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := exists_inverse_denomIso h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := exists_inverse_denomIso k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (isogeny_trans k k₀)
    have e1 : α₀ * o.mat g = α * (1 : SquareMatrix D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : SquareMatrix D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g hRelation3 fun x r a => ((hAlphaSpec _).2.2.2 p ⟨V, h⟩).2 ((pointToModel_smul_of_intertwine e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ hTargetCondition fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((pointToModel_smul_of_intertwine e2 x).symm ▸ f' h d β _ k' ((hAlphaSpec x).2.1 r)
      (((hAlphaSpec x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.CoordinateFamily V (s • x)) ↔ ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.stabilizer_proj_eq_of_cond_indep, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact pointToModel_smul_of_intertwine e1 x ▸ ((hAlphaSpec _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (equivariantBasisChange_of_height k).2.1
    obtain ⟨A, l, n1, intervalProjection2, hLevelASpec⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 (bounded_mul6 (bounded_mul6 a3 al) (pow_mem6 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', hLevelAuxCondition, -, hLevelAuxSpec⟩ := lv h₀ is' ⟨V, h⟩ hTargetCondition (n ▸ bounded_mul6 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', hLevelBCondition, et', -⟩ := lv h₀ is' ⟨V, h⟩ hTargetCondition (n ▸ bounded_mul6 a3 (pow_mem6 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (hLevelASpec x x').1 sp
    rw [← pointToModel_smul_of_intertwine e1, ← pointToModel_smul_of_intertwine e1]
    refine (hLevelAuxSpec _ _).2 ⟨s, s', ?_⟩
    rw [← T.stabilizer_proj_eq_of_cond_indep, ← T.stabilizer_proj_eq_of_cond_indep]
    exact equiv_translate_of_transition (h2 T m m' V p g A B o.can.1 hRelation3 hTargetCondition n1.le hLevelBCondition.le intervalProjection2 et' (fun a r => hLevelAuxCondition.le (conj_mem_of_intertwine e1 k l l' a r))
      (by simpa only [inv_inv] using conj_mem_of_intertwine e2 k' l'' is.level2) q) (conj_mem_of_intertwine e1 k l l') c
  refine PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_and_max t1 (PureShimuraBounds2.M.large_primes_and_max t2 hDefinableD))) fun p v hp ⟨b1, b2, hThird⟩ => ?_
  exact ⟨fun M al => ⟨b1 v.lt M al, fun d ad α y y' k => (hThird v.lt d α k).2 M al ad y y'⟩, fun d α y k => (hThird v.lt d α k).1 y, b2 v.lt⟩
end PureShimura2.isBoundedMeasurable2
