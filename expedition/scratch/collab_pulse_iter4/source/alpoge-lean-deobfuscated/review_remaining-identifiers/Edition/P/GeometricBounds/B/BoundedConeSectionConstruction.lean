/- Reading edition
Combines point expansion descent, ordered root selection and bounded nonzero sections to
construct a cone section with controlled degrees and algebraic size.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.GeometricBounds.S.ScaledPointAlgebraicSize
import P.GeometricBounds.S.ScaledGeneratorMembership
import P.GeometricBounds.G.GrowthFunctionIterateBounds

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm


section
variable {n : ℕ}

private theorem algOfSize_mono48 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem point_expansion_mono {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators g z) : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => algOfSize_mono48 h (hw l), hgen⟩

private theorem graded_family_mono8 {X : DifferentialField n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.StructuralData g e) :
    X.StructuralData g' e := ⟨he.1.trans h, fun i => algOfSize_mono48 h (he.2 i)⟩

private theorem map_aeval_int13 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem exists_preimage_of_range_eq_field {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem self_le_apply10 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem le_iterate5 {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (self_le_apply10 hG b).trans (ih (G b))

private theorem iterate_le_iterate8 {G : ℕ → ℕ} (hG : Good G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact le_iterate5 hG d _

end


theorem cone_section_from_bounded_section : ConeSectionFromBoundedSection := by
  intro hEval hScale hAuxPolynomial G G' hLift hSize hSub hIteratedEstimate hInvariant s n Q X x hEstimates hRatCase hRInput
  have hG := hLift.1
  obtain ⟨hQs, hRData, hSl, hRF⟩ := id hRInput
  obtain ⟨hPAux, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id hSl
  have hxF : X.StructuralData s x := (hRF _ (hEstimates.point X.K x hPAux).1).1
  have hWPos : 0 < Q.W := hEstimates.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have hNLe : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := hRData.2.1
  obtain ⟨i, F, hi, hF0, hFSpec, hRepresentationBound⟩ := hAuxPolynomial Q n s (s * ((n + 5) * Q.E + 1)) X x hEstimates hRatCase hSl
  obtain ⟨exponent, he0, hEStep, hExponentBound9, hWeightBound12, hsum⟩ := GrowthIterateBounds.import_level_bounds hG (i := i) hQs hns hi hWPos
  set M := (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have hIterLe : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => iterate_le_iterate8 hG hk
  have hPowOne : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.scale_transfer_props (a : X.K)⁻¹ x)
  have hMemKOfMemGen : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.scale_transfer_props a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have hGenOfMemK : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.scale_transfer_props a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have hScaledPowMem : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.scale_transfer_props a⁻¹ x) :=
    fun a ha p k => ScaledGenerators.pow_mul_scale_mem_gen hScale hEstimates hPAux hp₀ hx₀ ha p k
  have hPowMemK : ∀ p, Q.pow x p ∈ K₀ := fun p => hMemKOfMemGen _ fun a ha => by
    simpa using hScaledPowMem a ha p 0
  have hTauMem : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact hPowMemK p
  obtain ⟨B, ιB, hImageBound, hBAux⟩ := (hEval n X).2 K₀ hTauMem
  choose scaleFactor23 hScaleEq30 using fun p => exists_preimage_of_range_eq_field ιB hBAux (hPowMemK p)
  obtain ⟨preimage, hPreimageEq⟩ := exists_preimage_of_range_eq_field ιB hBAux (hMemKOfMemGen F fun a ha => hFSpec a ha)
  have hSizeIff : ∀ g b, AlgOfSize2 g B.τ b ↔ AlgOfSize2 g X.τ (ιB b) := fun g b =>
    (((hEval n X).1 B ιB hImageBound).2.2.1 g b).symm
  have hPowSize : ∀ p, AlgOfSize2 (G s) X.τ (Q.pow x p) := ScaledPointSizeBounds.alg_of_size_system_pow hSize hWs hxF.2
  have haS : ∀ a, AlgOfSize2 s X.τ a → ∀ p, AlgOfSize2 s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    algOfSize_mono48 hWeightBound12 (ScaledPointSizeBounds.alg_of_size_pow_mul_pow hSize hWs hxF.2 ha p e)
  let liftedLambda : Set (Extension5 B) := {C | HasBoundedFieldGenerators s₁ C.Y.τ ∧ C.Y.StructuralData s₁ C.t ∧ AlgOfSize2 s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.HasDivisorialBound C.t M (C.a * C.ι (scaleFactor23 i * preimage))}
  let admissibleRays : Set (Extension5 B) := {C | C ∈ liftedLambda ∧ ∀ i, C.Y.HasUnitDivisorialBound C.t M (C.a * C.ι (scaleFactor23 i * preimage))}
  have hTupleTransfer : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize2 s X.τ a →
      X.StructuralData (G s) t → (∀ O, ContainsRationalsAndCoordinates O t → Q.ImportedBelow x O a) →
      (⟨X, ιB, hImageBound, r, t, Q.pow x p * a ^ e⟩ : Extension5 B) ∈ liftedLambda := by
    intro p a r t hp ha hRadiusSpec5 ht hValBound20
    refine ⟨point_expansion_mono (hIterLe 0 (by norm_num)) hRData, graded_family_mono8 (hIterLe 1 (by norm_num)) ht, haS a hRadiusSpec5 p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (hRepresentationBound p i').1 O a ha hO (hValBound20 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (scaleFactor23 i' * preimage) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W) * F := by
      rw [map_mul, hScaleEq30, hPreimageEq]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have hPointTransfer : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize2 s X.τ a →
      z ∈ Q.forms2 x → aeval (Q.scale_transfer_props a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : DifferentialField n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (scaleFactor24 : Y.K),
        Q.IsRescaledChartLift ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι scaleFactor24 = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', scaleFactor24⟩ : Extension5 B) ∈ admissibleRays := by
    intro p a z l hp ha hRadiusSpec5 hz hδ
    have hsub : ∀ y ∈ gen (Q.scale_transfer_props a⁻¹ x), y ∈ gen (Fin.append (Q.scale_transfer_props a⁻¹ x) (Q.scale_transfer_props a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.scale_transfer_props a⁻¹ x) (Q.scale_transfer_props a⁻¹ z.2)) := fun l =>
      hsub _ (hGenOfMemK _ (hTauMem l) a ha)
    obtain ⟨Y, ι, hYSpec, hRange⟩ := (hEval n X).2 _ hτ₁
    have hScaleSurj : ∀ q, ∃ b, ι b = Q.scale_transfer_props a⁻¹ x q := fun q => exists_preimage_of_range_eq_field ι hRange
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have hLiftZ : ∀ q, ∃ b, ι b = Q.scale_transfer_props a⁻¹ z.2 q := fun q => exists_preimage_of_range_eq_field ι hRange
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using hScaleSurj
    choose z' hz' using hLiftZ
    obtain ⟨scaleFactor24, hPowerUpper⟩ := exists_preimage_of_range_eq_field ι hRange (hsub _ (hScaledPowMem a ha p (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i)))
    obtain ⟨κ, hKappa18⟩ := ScaledGenerators.exists_lift_of_range_subset ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [hBAux] at this; exact this
      rw [hRange]; exact hsub _ (hGenOfMemK _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, hKappa18]
      exact (congrFun hImageBound l).trans (congrFun hYSpec l).symm)
    have hCompX2 : ι ∘ x' = Q.scale_transfer_props a⁻¹ x := funext hx'
    have hCompZ : ι ∘ z' = Q.scale_transfer_props a⁻¹ z.2 := funext hz'
    have hEvalComm : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.scale_transfer_props a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [map_aeval_int13, hCompZ]
    have hAdmissible65 : Q.IsRescaledChartLift ι x a z l x' z' := ⟨hYSpec, ha, hz, hCompX2, hCompZ, fun h => hδ (by rw [← hEvalComm, h, map_zero])⟩
    have hTY : ∀ g b, AlgOfSize2 g Y.τ b ↔ AlgOfSize2 g X.τ (ι b) := fun g b =>
      (((hEval n X).1 Y ι hYSpec).2.2.1 g b).symm
    obtain ⟨hScaledSize, hScaledRest⟩ := ScaledPointSizeBounds.alg_of_size_scaled_point hG hSize hEstimates hQs (hRF z hz).1.2 hRadiusSpec5
    have hreg : ∀ i', Y.HasUnitDivisorialBound (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (scaleFactor24 * κ (scaleFactor23 i' * preimage)) := by
      intro i'
      refine (hRepresentationBound p i').2 Y ι a z l x' z' _ hAdmissible65 ?_
      rw [map_mul, hPowerUpper, hKappa18, map_mul, hScaleEq30, hPreimageEq, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, scaleFactor24, hAdmissible65, ScaledGenerators.gen_append_eq_top_of_range ι _ _ x' z' hRange hCompX2 hCompZ, hKappa18, hPowerUpper, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact point_expansion_mono (hIterLe 1 (by norm_num)) (hSub s n Y X ι hYSpec hRData)
    · refine ⟨hNLe.trans (hIterLe 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, hEvalComm]
        exact algOfSize_mono48 (hIterLe 4 (by norm_num)) (hScaledRest _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact algOfSize_mono48 (hIterLe 4 (by norm_num)) (hScaledSize q)
    · rw [hTY, hPowerUpper]; exact haS a hRadiusSpec5 p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← hPowerUpper]; exact (congrArg ι (show scaleFactor24 = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have hOneSize : AlgOfSize2 s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := hPAux.2
  have hScaleOne : Q.scale_transfer_props (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.scale_transfer_props]
  have hNonempty : admissibleRays.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := hPointTransfer p₀ 1 (Q.base, x) l₀ (by rw [hPowOne]; exact one_ne_zero)
      one_ne_zero hOneSize (hEstimates.point X.K x hPAux).1 (by rw [hScaleOne]; exact hl₀)
    exact ⟨_, hC⟩
  let P : SectionProblem n :=
    { B := B, N := Q.N, y := scaleFactor23, m := M, log := liftedLambda, reg := admissibleRays
      one := ⟨p₀, ιB.injective (by rw [hScaleEq30, hPowOne, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [hScaleEq30, hp]; exact (congrFun hImageBound l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := hNonempty
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', hOprime⟩ := ((hEval n X).1 B ιB hImageBound).2.2.2 O
        obtain ⟨a, r, c, ha0, hRadiusSpec5, -, hTransferBound, hBoundC, hValBound20, -⟩ :=
          hIteratedEstimate s n Q X x O'.ValueGroup (fun y => O'.valuation y) hEstimates hRInput
        refine ⟨_, hTupleTransfer p₀ a r _ (by rw [hPowOne]; exact one_ne_zero) ha0 hRadiusSpec5 hTransferBound hValBound20, O', ⟨fun q => ?_, fun k => ?_⟩, hOprime⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← hOprime] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (hBoundC k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (hBoundC k).2 }
  have hP : P.Size2 s₁ := ⟨point_expansion_mono (hIterLe 1 (by norm_num)) (hSub s n B X ιB hImageBound hRData),
    ⟨(Nat.le_succ _).trans (hNLe.trans (hIterLe 0 (by norm_num))),
      fun p => (hSizeIff _ _).2 (by rw [hScaleEq30]; exact algOfSize_mono48 (hIterLe 1 (by norm_num)) (hPowSize p))⟩,
    hExponentBound9, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have hPreNe : preimage ≠ 0 := fun h => hF0 (by rw [← hPreimageEq, h, map_zero])
  have hScaledY2 : ∀ k, P.IsGlobalSection 1 (P.y k * preimage) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', hLBound, hFprime, hDegree, hPolyBound9, hPolyInvariant⟩ := hInvariant s₁ n P preimage hP hPreNe hScaledY2
  have hLLe : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact hFprime
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos exponent hLBound, Nat.mul_pos he0 hLBound, hLBound, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L hLLe).trans ((iterate_le_iterate8 hG (by norm_num : 14 ≤ 99)).trans (hLift.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ hEStep
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => hDegree (ιB.injective (by rw [h, map_zero]))
  · refine algOfSize_mono48 ?_ ((hSizeIff _ _).1 hPolyBound9)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (iterate_le_iterate8 hG (by norm_num : 11 ≤ 99)).trans (hLift.2 s)
  · intro p a ha hp hRadiusSpec5
    refine ⟨fun r t ht hValBound20 => ?_, fun z hz l hδ => ?_⟩
    · have hC := hTupleTransfer p a r t hp ha hRadiusSpec5 (graded_family_mono8 (self_le_apply10 hG s) ht) hValBound20
      have h := hPolyInvariant.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, scaleFactor24, hAdmissible65, hgen, hKappa18, hPowerUpper, hC⟩ := hPointTransfer p a z l hp ha hRadiusSpec5 hz hδ
      refine ⟨Y, ι, x', z', scaleFactor24 ^ L * κ F', hAdmissible65, hgen, ?_, hPolyInvariant.2 _ hC⟩
      rw [map_mul, map_pow, hPowerUpper, hKappa18]; ring

end ArithmeticCore.MilnorWood2.Cone
