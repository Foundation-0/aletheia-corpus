/- Reading edition
Proves eventual compatibility of residue spans with products and powers along the prime
filter and assembles these with Cartier operators into the frame reduction bound.
-/

import P.AdditionalResults.V.ValuationBoundsForGradedSubmodules
set_option autoImplicit false

namespace DerivationHeights.ModPReduction.GradedModuleValuations
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter BoundContext Submodule
noncomputable section
instance self5 : boundedStrip 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem eventually_prime2 : ∀ᶠ p in primesAtTop, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem primeFilter_neBot : primesAtTop.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem reduce_one3 : residueImage2 W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem reduce_surjective2 : Function.Surjective (residueImage2 W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem algebraMap_reduce [Algebra K K'] [o : Corresponds W W'] (a : K) : algebraMap (upperThreshold W) (upperThreshold W') (residueImage2 W a) = residueImage2 W' (algebraMap K K' a) := o.bounded_of_le9.2 a
end

variable {W : ValuationFamily 𝕜} (reductionAxioms_holds : ReductionAxioms 𝕜) (hW : IntegralChangeOfBasis W)
include reductionAxioms_holds hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [boundedStrip 𝕜 K] [Algebra 𝕜 K'] [boundedStrip 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem eventually_reduceSpan_prod (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)],
    residueImageSpan (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, residueImageSpan (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(reductionAxioms_holds W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, reduce_one3, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((reductionAxioms_holds W hW K K').2.2.2 _ _ (f i) (fg_finset_prod s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem eventually_reduceSpan_span_pow {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W K' p)],
    residueImageSpan (W K p) (W K' p) (span K s ^ j) = span _ (residueImage2 (W K' p) '' s) ^ j := by
  filter_upwards [eventually_reduceSpan_prod reductionAxioms_holds hW (Finset.range j) fun _ => fg_span (R := K) f, (reductionAxioms_holds W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : IsPlaneNorm} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [boundedStrip 𝕜 Ω] [Algebra 𝕜 Y] [boundedStrip 𝕜 Y] [Algebra 𝕜 R] [boundedStrip 𝕜 R] [Algebra 𝕜 L] [boundedStrip 𝕜 L] {S : FrameSetup2 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [boundedStrip 𝕜 Ω] [Algebra 𝕜 Y] [boundedStrip 𝕜 Y] [Algebra 𝕜 R] [boundedStrip 𝕜 R] in
variable (S) in
theorem eventually_reduce_generator_span (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W 𝕜 p) (W L p)], residueImageSpan (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (residueImage2 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (residueImage2 (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((reductionAxioms_holds W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (fg_finset_prod Finset.univ g)).1, eventually_reduceSpan_span_pow reductionAxioms_holds hW 𝕜 f j,
    eventually_reduceSpan_prod reductionAxioms_holds hW Finset.univ g, eventually_all.2 fun i => eventually_reduceSpan_span_pow reductionAxioms_holds hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [FrameSetup2.G, a.1, b, c, Set.image_insert_eq, reduce_one3, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem reduce2 [IsScalarTower 𝕜 Ω L] (rat : RationalCurveNotGeneralType) (sec : CartierProductStatement) (reduction_of_axioms : ReductionPreservesFrame 𝕜) (h : S.withinBounds 𝕜) {a n e s c r : ℕ} (f : S.Full2 a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W 𝕜 p) (W L p)] [Corresponds (W Ω p) (W L p)] C, IsCartierOperator2 p (residueImage2 (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (upperThreshold (W Ω p)) (C '' (residueImageSpan (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        residueImageSpan (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      residueImageSpan (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.slotDegree
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in primesAtTop, ∃ β, CompatibleReduction (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (reductionAxioms_holds W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.bounded_of_le9⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (reductionAxioms_holds W hW Ω R).1, (reductionAxioms_holds W hW Ω Y).1, (reductionAxioms_holds W hW Y R).1, (reductionAxioms_holds W hW 𝕜 Ω).1, (reductionAxioms_holds W hW 𝕜 Y).1,
    (reductionAxioms_holds W hW 𝕜 R).1, reduction_of_axioms W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : primesAtTop ≤ atTop), eventually_prime2,
    eventually_reduce_generator_span reductionAxioms_holds hW S ι X (ν.q * s) a, eventually_reduce_generator_span reductionAxioms_holds hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    eventually_reduceSpan_prod reductionAxioms_holds hW Finset.univ fun i => (E_fg (S := S) n a).map (ι i).toLinearMap,
    ((reductionAxioms_holds W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (reductionAxioms_holds W hW Ω R).2.2.1 _ (Set.finite_range X),
    eventually_reduceSpan_span_pow reductionAxioms_holds hW Ω fx c, eventually_reduceSpan_span_pow reductionAxioms_holds hW Ω fx (s + c)] with p hβ one_mem_pow2 hIntegral80 hEqFirst3 hEqSecond2 hEqThird hTripleEq sp hTransfer56 hp g1 g2 hProdEq27 b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨⟨_⟩, -⟩ := hEqFirst3
  obtain ⟨⟨_⟩, -⟩ := hEqSecond2
  obtain ⟨⟨_⟩, -⟩ := hEqThird
  obtain ⟨⟨_⟩, _, _⟩ := hTripleEq
  obtain ⟨S', ok, coordTransforms, intervalProj, evalCoeffs, ex, pairingBound⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → upperThreshold (W R p) →ₐ[upperThreshold (W Ω p)] upperThreshold (W L p), ∀ i g, ι' i (residueImage2 _ g) = residueImage2 _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := reduce_surjective2 _ c
      rw [algebraMap_reduce, algebraMap_reduce]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (upperThreshold (W 𝕜 p)) (upperThreshold (W Ω p)) (upperThreshold (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := reduce_surjective2 _ c
    rw [algebraMap_reduce, algebraMap_reduce, algebraMap_reduce, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (upperThreshold (W L p)) ∘ S'.t = residueImage2 _ ∘ algebraMap Ω L ∘ S.t := by
    rw [intervalProj]
    exact funext fun i => algebraMap_reduce _ _
  have hGReduce : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (upperThreshold (W 𝕜 p)) (residueImage2 _ ∘ X) j j' =
      span _ (insert 1 (Set.range (residueImage2 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (residueImage2 (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ residueImage2 _ ∘ X = residueImage2 _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [FrameSetup2.G, e1, e2]
  have eZ : residueImage2 (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change residueImage2 _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [evalCoeffs, Function.comp_apply, algebraMap_reduce, hι']
  have hSpanEq : S'.V = span _ (residueImage2 (W R p) '' Set.range S.x) := by rw [FrameSetup2.V, ex, Set.range_comp]
  have := sec ν p a n hp (upperThreshold (W 𝕜 p)) _ _ _ S' ok (hTransfer56 hp _ _ _ _ S' ok coordTransforms) (upperThreshold (W L p)) m ι' l (residueImage2 _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [hSpanEq, Set.range_comp, ← b2.1, ← first_index_card_le_two_pow_T, ← first_construction_cost_le_size, ← b1.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← hGReduce, ← hGReduce, ← ex, this, hProdEq27]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pairingBound, residueImageSpan, residueImageSpan, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end DerivationHeights.ModPReduction.GradedModuleValuations

namespace DerivationHeights.ModPReduction
open DerivationHeights.Frame2 hiding boundedStrip ValuationFamily IntegralChangeOfBasis DefiningMatrixHeightBound ForAllFieldPairs ReductionAxioms degreeTraceAndFrameReduction ReductionPreservesFrame Good IsUniformizingCoord ForAllGaloisExtensions boundedRepresentatives DescendingChainBound EquationHeightBound LogDerivativeBound2 productSpaceJacobianBound cartierReductionImpliesProductBound stabilityAndProductBoundImplyMatrix
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter BoundContext Submodule GradedModuleValuations
theorem frame_reduction_assembly : cartierReductionImpliesProductBound 𝕜 := by
  rintro cartierExists rat sec ⟨W, hW⟩ reductionAxioms_holds residueTrace reduction_of_axioms con val cut indexEmbed ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, hBasisSpec⟩ hs hX
    hb right_base_of_compatible_forms
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have hEventually := (eventually_all_finset _).2 fun r hr => reduce2 reductionAxioms_holds hW ι rat sec reduction_of_axioms h f hX (hI r hr)
  have fU := fg_finset_prod Finset.univ fun i => (E_fg (S := S) n a).map (ι i).toLinearMap
  have hGenSpace := G_fg (k := 𝕜) (S := S) ι X (ν.q * s) a
  have hGenFamily := fun r => G_fg (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have hShiftApply := fun O u i D fr coordWeight w e => valuation_bound_of_frame2 (O := O) (u := u) (D := D) (i := i) ι indexEmbed h fr coordWeight hs hb right_base_of_compatible_forms (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in primesAtTop, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have hRelation : Good W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [hEventually, (reductionAxioms_holds W hW Ω L).1] with p hSpanLe15 o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((reductionAxioms_holds W hW Ω L).2.1 p U (C g)).1 ((hSpanLe15 r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ hBasisSpec hs hGenSpace hGenFamily
  obtain ⟨M, ⟨⟨hMFg, hSubsetU, hMProp⟩, hMinimal⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    Good W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ hBasisSpec hs hGenSpace hGenFamily M₀ Ω U f₀ fU g₀ hRelation⟩
  refine ⟨M, le_antisymm (span_le.2 hSubsetU) ?_, fun g hg O u i D fr coordWeight => ?_⟩
  · have hSpanFg : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := hMFg
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := primeFilter_neBot
    obtain ⟨p, hSpanLe15, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, hPLeft, hPRight, pp, gp, j, r, hr, hj⟩ := (hEventually.and ((reductionAxioms_holds W hW Ω L).1.and ((reductionAxioms_holds W hW 𝕜 L).1.and
      (((reductionAxioms_holds W hW Ω L).2.2.2 _ _ fU hSpanFg).1.and (((residueTrace W hW L L).2 _ _ D₀ hBasisSpec).and (eventually_prime2.and (Eventually.and hMProp hp))))))).exists
    obtain ⟨D', fr', -⟩ := hPRight
    obtain ⟨C, hC⟩ := cartierExists p (upperThreshold (W 𝕜 p)) _ _ _ D' pp fr'
    refine hPLeft.2.2 ((hSpanLe15 r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, maxValuation2 O (ι j ∘ X) ^ a)
    obtain ⟨hLift, al⟩ := hShiftApply O u i D fr coordWeight w e
    refine (val W hW L _ _ D₀ s _ I _ hBasisSpec hs hGenSpace hGenFamily M O u i D w hMFg hMProp fr coordWeight hLift al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 hMFg
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (hMinimal ⟨hMFg.of_le lt.le, Set.Subset.trans lt.le hSubsetU, g'⟩ a1.le) a1.not_ge
end DerivationHeights.ModPReduction
