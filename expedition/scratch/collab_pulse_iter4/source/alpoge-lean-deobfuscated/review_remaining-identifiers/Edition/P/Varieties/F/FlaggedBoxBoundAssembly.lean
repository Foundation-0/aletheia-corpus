/- Reading edition
Defines the general position condition on a homogeneous polynomial system and
derives it uniformly from definability. Combines the resulting Jacobian and projection
bounds with integral model estimates to obtain a computable finiteness bound.
-/

import P.Varieties.D.DerivationFrameProgramStatements
import P.Varieties.D.DefinabilityOfFiltrationApproach
import P.Varieties.F.FiltrationApproachAssembly
import P.Varieties.H.HeightRelationAssembly

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C
open Filter hiding map

namespace ProjectiveVarieties2.K.GeneralPosition2

def GeneralPositionStatement (D : SystemData3) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, JacobianMinorLocalGeneration (D.N - (D.n + 1)) D.d e D.G) → IsPrimeToDegree k D.G → HasSeparatingSections D.n D.d D.a D.e D.G →
  SupportedWithPowers (rangeWithZero D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedJacobianData E k D.y τ ∧ HasBoundedProjection D.n k D.G D.y τ

theorem all : CoreFoundations → IntegralLogTensorExpansion → SectionsImplyGeneralType → PrimeIffPrimeToDegree → RationalFrameIntegrality → JacobianDataOfFrames → EventuallyBoundedProjection → IntegralModelWitnesses → E.HasEventualBound GeneralPositionStatement := by
  rintro o fb hThirdHyp ii hFrameIntegrality hJacobianData bi hEighthHyp ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, JacobianMinorLocalGeneration (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, IsPrimeToDegree k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ HasSeparatingSections n d a e G ∧ SupportedWithPowers (rangeWithZero y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have hStep := (o.isSmooth_iff_imported N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ hStep).2 h2
  have fa : IsSmoothCanonical n d 0 0 G := ⟨hG, hStep, 0, (o.recursionAux N d ℂ _ G hG n 0 0 0 hN hStep).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces2.Vojta.EventualFormRepresentation.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → rangeWithZero (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O hZeroMem l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, hZeroMem, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := BaseFieldDescent.dropUnit (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := BaseFieldDescent.lift (K := K)
  have f₀ := BaseFieldDescent.weightedColumnBlocks o.hGluingAux _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.periodExport N n d K _ G₀ f₀ (BaseFieldDescent.prob o.field o.gen φ _ (by rwa [BaseFieldDescent.coeffMap_comp, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.areaExport N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := BaseFieldDescent.exists_fin_transcendenceBasis (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.left_supplement_of_base ℂ R₂ (o.areaExport N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, hOneLeIOne, hAlphaLe, hOneLeSecond, hValEqOne⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (hThirdHyp N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, hBase70, fr⟩ := hFrameIntegrality K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) hOneLeIOne hAlphaLe fun O hO => by
      have h := hValEqOne O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ hasIntegralModel (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (hEighthHyp.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := hJacobianData _ K p M z τ f top hOneLeIOne hBase70 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (quarterMin _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) hOneLeSecond
  rw [BaseFieldDescent.coeffMap_comp, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨hFirstK, hSecondK⟩, hPLeK⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, hPLeK, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, hFirstK E⟩, hSecondK⟩⟩


theorem interp : CoreFoundations → GeneralTypeYieldsSections → PrimeIffPrimeToDegree → JacobianParameterHeightBound → ProjectionHeightModel → IntegralModelWitnesses → UniformlyBounded2 GeneralPositionStatement → IntegralModelHeightRelation := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, hChProp, hh⟩ ⟨hBase, pb, hb⟩ ⟨r1, ce, hCeComputable, r2⟩ generalPosition_of_inputs2
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.addClosure _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := generalPosition_of_inputs2 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, hgFirst, hgSecond, hgThird⟩ := o.valuationInput (fun u => (2 * u) ^ ch u)
    ((o.addClosure _ _).2 ((o.addClosure _ _).2 (Computable.const 2) Computable.id).2.1 hChProp).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, hCeComputable.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => hBase (s₂ σ) * (g (s₂ σ) + 1), ((o.addClosure _ _).2 (pb.comp p2) (ad (hgFirst.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 hKSpec gt go
  have nN := ((o.additionLawsExistIff N n K _).2 ((o.additionLawsExistIff N n K _).1 d 0 0 hKSpec).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, hRest⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have hR1 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [rangeWithZero, Set.image_insert_eq, map_zero, ← Set.range_comp] at hR1
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have hSat := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 hKSpec
  rw [SizeBound2.saturation_map_saturation_eq o] at hSat
  have pr : (hom_isSaturated (gen (quarterMin φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := hKSpec.integral ℂ φ
    rwa [← SizeBound2.saturation_map_saturation_eq o, ← show P = hom_isSaturated _ from Ideal.ext b]
  have ga : HasSeparatingSections n d (cm σ) e (quarterMin φ G) := by
    obtain ⟨hBase70, R, _, _, x, g1, g2, hGtSpec, hGtRest⟩ := gt
    obtain ⟨⟨R', _, _, j, hSpec⟩, up⟩ := (o.areaExport N d K R _ G x hBase70.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j hGtSpec hSpec
    obtain ⟨z, hz⟩ := SizeBound2.exists_fin_transcendenceBasis (hSpec.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.latticeInput ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.areaExport N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) hSat (b.2 hGtRest) e fun l => ?_
    obtain ⟨q, -, u⟩ := hR1.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, hkBound, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), quarterMin φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.isSmooth_iff_imported N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga hR1
  obtain ⟨τ, rfl, hTransfer⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 hTransfer hRest a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine SizeBound2.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((hgThird (s₁ σ + k + k)).trans (hgSecond (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi
attribute [local irreducible] JacobianMinorLocalGeneration IsPrimeToDegree HasSeparatingSections HasBoundedJacobianData HasBoundedProjection HasBoundedIdealRepresentation HasBoundedDegreeCoeffsIn withJacobianMinors rangeWithZero IsDefinablePolynomialFamily Complexes.FirstOrder3.AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex HomogeneousSelfMap

theorem generalPosition_of_inputs2 : SearchFoundations → SectionDefinability → ProjectionDefinability → UniformOverData GeneralPositionStatement := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : GaloisBasis := o.toDefinabilityToolkit.toGaloisBasis
  have y := sort_fin2 K hN
  have s1 : bigN Γ fun z => (D z).s + 1 := isNat_add2 K hs (constants6 1)
  have n1 : bigN Γ fun z => (D z).n + 1 := isNat_add2 K hn (constants6 1)
  have hc : bigN Γ fun z => (D z).N - ((D z).n + 1) := isNat_sub K hN n1
  have hFinS := sort_fin2 K s1
  have hFinT := sort_fin2 K hT
  have a1 := isFormula_and2 K (hLogNorm3 K (constants6 1) ha) (hLogNorm3 K n1 hN)
  have sz := (o.searchInput.1 Γ _ hFinT).1 (fun z => (D z).y) hy
  have m := index_projection_morphism K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b hbMem hb => (o.searchInput.1 (Γ.finiteIndex fun z => Fin ((D z).s + 1)) _ (hOrth3 K m y)).2 Z (fun z => (D z.1).G z.2) b hbMem hG hb
  have a2 := isFormula_forall_index3 K hFinS (q (fun _ => Set.univ) (fun z => (D z.1).d) (LadderCompactness.unit_univ_has_local_expansion K _) (is_nat_comp K m hd :)).2.2.1
  have a3 := DiagonalCoefficientSums.forall_le_definable K hk (Φ := fun z e => JacobianMinorLocalGeneration ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e he2 =>
    (o.jointSearchAux Δ _ (hOrth3 K c hFinS) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (is_nat_comp K c hN :) (LadderCompactness.hPointwise6 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (is_nat_comp K c hc :) (is_nat_comp K c hd :) he2).1
  have g := gt Γ _ hFinS (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have hGk := (g k hn hd ha hk).1
  have hGe := (g (fun z => (D z).e) hn hd ha he).2
  have hEst := isFormula_forall_index3 K hFinS (q (fun z => rangeWithZero (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ rangeWithZero (D z).y}) sz :) (is_nat_comp K m he :)).2.1
  have sg := (o.searchAux.2 Γ _ hFinS (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have hEstY := is_index_sum K hFinS (lift6 K (isType_fin_arrow K hFinS hc) (isType_fin_arrow K y hc))
  have a7 := hActive K y (Φ := fun z l => HasBoundedIdealRepresentation (rangeWithZero (D z).y) (D z).e (withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.searchAux.1 Δ _ (hOrth3 K c y)
    have x := p.1 l hl
    exact o.searchInput.2.1 Δ _ (hOrth3 K c hEstY) (fun b => (D (σ b)).N) (fun b => withJacobianMinors ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (is_nat_comp K c hN :)
      (LadderCompactness.hPointwise6 K c (G := fun z => withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => rangeWithZero (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ rangeWithZero (D z).y}) sz :) (is_nat_comp K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (is_nat_comp K c he :))
  have hUniform := isFormula_exists_le K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, HasBoundedJacobianData (E z) (k z) (D z).y τ ∧ HasBoundedProjection (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => is_formula_exists_vector K (sort_fin2 K hp) (Φ := fun b τ => HasBoundedJacobianData (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      HasBoundedProjection (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := computable_comp3 K c c'
      have v := isVector_pullback K u (x := fun z => (D z).y) hy
      have p' := is_nat_comp K c' hp
      exact isFormula_and2 K (o.extensionSearchResults Θ _ (hOrth3 K u hFinT) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (is_nat_comp K u hE :)
        (is_nat_comp K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (is_nat_comp K u hs :) (is_nat_comp K u hN :) (is_nat_comp K u hn :) (is_nat_comp K u hd :)
        (is_nat_comp K u ha :) (is_nat_comp K u hb :) (is_nat_comp K u he :) (is_nat_comp K u hT :) (is_nat_comp K u hk :) (LadderCompactness.hPointwise6 K u (G := fun z => (D z).G) hG :) v
        (isVector_pullback K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact isFormula_congr (isFormula_imp K a1 (isFormula_imp K a2 (isFormula_imp K a3 (isFormula_imp K hGk (isFormula_imp K hGe (isFormula_imp K (isFormula_and2 K hEst a7) hUniform)))))) fun _ => Iff.rfl

end

theorem combine_explicit_coordinate_bounds (o : CoreFoundations) (f : SearchFoundations) (q : ProofRoadmap) (equation4 : E.ComputableFormRepresentationBound) (fb : IntegralLogTensorExpansion) (hFrameIntegrality : RationalFrameIntegrality) (hJacobianData : JacobianDataOfFrames)
    (ch : JacobianParameterHeightBound) : MainTheorems.ComputableFinitenessBound :=
  have ga := q.gauge o
  have sz := q.jointInput2 o (interp o (q.asympLift o ga (q.foundation o)) (q.baseTheory o) ch (q.auxCount o) (q.auxFinite o)
    (equation4 _ (generalPosition_of_inputs2 f (q.branchA f) (q.branchC f)) (all o fb (q.asympRestrict o ga) (q.baseTheory o) hFrameIntegrality hJacobianData (q.auxSize o) (q.auxFinite o))))
    (q.joint o)
  q.effective o sz (q.finiteness2 o sz) (q.tailBound2 o) (q.explicitConst o) (q.explicitBound o)

end ProjectiveVarieties2.K.GeneralPosition2
