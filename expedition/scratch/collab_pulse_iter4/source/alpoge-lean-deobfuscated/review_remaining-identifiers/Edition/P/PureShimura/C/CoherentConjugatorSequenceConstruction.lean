/- Reading edition
Defines when a coherent sequence of integer matrices exists that is compatible modulo each
level, respects the Lie bracket, and intertwines Galois-twisted congruence elements, and
shows such sequences exist from rational projection data.
-/

import P.PureShimura.K.KillingDualReconstruction
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.KillingDualReconstruction.Assembly8
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra ProjectionLimits
def hasCoherentConjugatorFamily (D : Datum2) (e : SquareMatrix D.n ℝ) (N₀ : ℕ) : Prop := ∀ M ν, 0 < M → 3 ∣ M → AuxiliaryBounds D e ν →
  (∀ γ ∈ D.level2 3, ∃ β ∈ D.level2 (N₀ * M), ν (N₀ * M) (castMap2 γ) = castMap2 (β * γ)) → ∃ u : ℕ → SquareMatrix D.n ℤ, sameValueAt M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, sameValueAt N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : SquareMatrix D.n ℤ, sameValueAt N (v * u N) 1) ∧
      ∀ γ ∈ D.level2 3, ∀ β : IntGL D.n, 3 ∣ N → ν N (castMap2 γ) = castMap2 β → sameValueAt N (u N * γ.1) (β.1 * u N)
theorem coherent_conjugators_of_projection (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) {D : Datum2} {e : SquareMatrix D.n ℝ} {π : SquareMatrix D.n ℚ}
    {V} (t : D.IsMinimalLie V D.y₀) (s : D.subspaceSlice V D.y₀ = D.X) (h : RationalProjectionPair e π) (hFlatRep : ∀ v, π *ᵥ v ∈ V) {n : Fin D.n → ℕ} {c : ∀ i, Fin (n i) → ℚ}
    {g : ∀ i, Fin (n i) → SquareMatrix D.n ℚ} {γ : ∀ i, Fin (n i) → IntGL D.n} (hg : ∀ i, ∑ j, c i j • g i j = ad D.L ℚ (π *ᵥ Pi.single i 1))
    (gammaMatrix : ∀ i j, γ i j ∈ D.level2 3) (embed12 : ∀ i j, castMap2 (γ i j) - 1 = g i j) {N₀ : ℕ} (hPos13 : 0 < N₀) {C : ∀ i, Fin (n i) → SquareMatrix D.n ℤ}
    (hC : ∀ i j, queryKey ℚ (C i j) = (N₀ * c i j) • (killingMatrix2 D.L ℚ)⁻¹) : hasCoherentConjugatorFamily D e N₀ := by
  intro M ν M0 hNuProp T H
  have hProdPos := mul_pos hPos13 M0
  have hThreeDvd : 3 ∣ N₀ * M := dvd_mul_of_dvd_right hNuProp _
  have gi : ∀ {A B : SquareMatrix D.n ℤ}, queryKey ℚ A = queryKey ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N hPos13 ModularTransformationAxioms γ m => (T.int N hPos13 ModularTransformationAxioms γ m).1
  have hCongrLift : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.level2 3, ∀ β : IntGL D.n, ν N (castMap2 γ) = castMap2 β → sameValueAt N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [sameValueAt_iff_reduce_eq, gi (d2.trans (map_mul (queryKey ℚ) _ _).symm), map_mul, congr_one_of_mem_congruence d1, one_mul]
  have hDiffDiv : ∀ N, 0 < N → ∀ γ ∈ D.level2 3, ∃ t : SquareMatrix D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, hBetaMem, hBetaEq⟩ := H γ m
    have := sameValueAt_iff_reduce_eq.1 (hCongrLift _ _ (mul_pos hProdPos a) hThreeDvd (dvd_mul_right _ N) γ m _ hBetaEq)
    rw [Units.val_mul, map_mul, congr_one_of_mem_congruence hBetaMem, one_mul, ← sameValueAt_iff_reduce_eq] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using hDiffDiv
  obtain ⟨u, hu⟩ : ∃ u : ℕ → SquareMatrix D.n ℤ, ∀ N, u N = 1 + M • termValue C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [sameValueAt_iff_reduce_eq, hu, hu, map_add, map_add, map_nsmul, map_nsmul, traceContraction_map, traceContraction_map]
    congr 3
    funext i j
    refine (sameValueAt_iff_reduce_eq.1 fun k l => ?_).symm
    have := hCongrLift _ _ (mul_pos hProdPos a) (hThreeDvd.mul_right N) (mul_dvd_mul_left _ d) _ (gammaMatrix i j) _
      (hB _ (mul_pos hProdPos a') (hThreeDvd.mul_right N) _ (gammaMatrix i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (gammaMatrix i j), hτ N' a _ (gammaMatrix i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 hProdPos.ne') this
  have hDvdFactorial : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, hWidthBound, hDistBound, hWeightsSpec⟩ := powAct hIdempotentExists flip_conjugate_holds el fx slotDegree minLie frameworkInput h t s hFlatRep T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos hProdPos m.factorial_pos, hThreeDvd.mul_right _⟩) fun N a => (hDvdFactorial N a).mono fun m d => d.mul_left _
  have hIntertwine : ∀ γ ∈ D.level2 3, matrix_point_norm_two_sided.mapMatrix (matrixOfSequence fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * queryKey ReducedSequenceQuotient γ.1 := fun γ m =>
    (hWeightsSpec _ ((el D).2.2.1 γ m) (intSequenceHom.mapMatrix (matrixOfSequence _)) fun k => (hB _ (mul_pos hProdPos k.factorial_pos) (hThreeDvd.mul_right _) γ m).symm).trans
      (congrArg _ (mapMatrix_cast (algebraMap ℚ ReducedSequenceQuotient) _))
  have sq : ∀ {A A' : SquareMatrix D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : matrix_point_norm_two_sided.mapMatrix (matrixOfSequence fun m => u m.factorial) = w := by
    rw [show (matrixOfSequence fun m => u m.factorial) = 1 + M • termValue C fun i j => matrixOfSequence fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, traceContraction_map]; exact hu _, map_add, map_one, map_nsmul, traceContraction_map,
      traceContraction_recovers C hPos13 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (ratMatrixMap ReducedSequenceQuotient) (hg i)
    rw [ratMap_ad_eq_ad_map, ← mapMatrix_mulVec_comp, comp_single_one2, map_sum] at e1
    have e2 : (w - 1) * ratMatrixMap ReducedSequenceQuotient π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at hDistBound
      rw [sub_mul, one_mul, hDistBound]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, ad_sub]
    refine (isUnit_of_isAutomorphism hWidthBound).mul_right_cancel ?_
    rw [sub_mul, ← hWidthBound.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (matrixOfSequence fun m => τ m.factorial (γ i j)) = (matrixOfSequence fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      queryKey _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, mapMatrix_cast]; exact (hτ _ m.factorial_pos _ (gammaMatrix i j)).symm,
      map_sub, mapMatrix_cast, map_smul, ← embed12, map_sub, map_one, show ratMatrixMap ReducedSequenceQuotient (castMap2 (γ i j)) = _ from mapMatrix_cast (algebraMap ℚ ReducedSequenceQuotient) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, hIntertwine _ (gammaMatrix i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (hControl5 N m).mapMatrix (matrixOfSequence fun m => u m.factorial) = queryKey (ZMod N) (u N) :=
    (hDvdFactorial N a).mono fun m d => (sameValueAt_iff_reduce_eq.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β ModularTransformationAxioms k => ?_⟩
  · have := hWidthBound.2 (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x)
    rw [mapMatrix_mulVec_comp, ← ad_map_ringHom matrix_point_norm_two_sided, ← ad_map_ringHom matrix_point_norm_two_sided, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (hFirstCond this a)).exists
    rw [map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, a1, ringHom_intCast_comp] at a2
    rw [sameValueAt_iff_reduce_eq, map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, a2]
  · have e1 : ratMatrixMap ReducedSequenceQuotient π *ᵥ (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [ringHom_intCast_comp, ← ringHom_intCast_comp (algebraMap ℚ ReducedSequenceQuotient)]
      exact (mapMatrix_mulVec_comp _ _ _).trans ((congrArg (algebraMap ℚ ReducedSequenceQuotient ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (matrix_point_norm_two_sided ∘ Int.castRingHom _ ∘ x)) hDistBound
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, mapMatrix_mulVec_comp] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_norm_eq (congrFun this i) a)).exists
    have a3 := congrFun (mapMatrix_mulVec_comp (hControl5 N m) (matrixOfSequence fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, ringHom_intCast_comp, mapMatrix_mulVec_comp] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (harm.killingMatrix2 hWidthBound.2 (mul_nonsing_inv _ hWidthBound.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← matrix_point_norm_two_sided.map_det, ← map_mul,
      show killingMatrix2 D.L ReducedSequenceQuotient = (algebraMap ℚ ReducedSequenceQuotient).mapMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ ReducedSequenceQuotient) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (eventually_eq_of_norm_eq (y := 1) ((((killing_det_ne_zero D.mem).isUnit.map (algebraMap ℚ ReducedSequenceQuotient)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one matrix_point_norm_two_sided).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [sameValueAt_iff_reduce_eq, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := hIntertwine γ m
    rw [← mapMatrix_cast matrix_point_norm_two_sided, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((hDvdFactorial N a).and f1).and (hFirstCond this a)).exists
    rw [map_mul, map_mul, a1, mapMatrix_cast] at a2
    rw [sameValueAt_iff_reduce_eq, map_mul, map_mul, ← a2, ← sameValueAt_iff_reduce_eq.1 (hCongrLift N _ (mul_pos hProdPos l.factorial_pos) ModularTransformationAxioms (a0.mul_left _) γ m β k)]
    rfl

end PureShimura2.scaleFactor5.KillingDualReconstruction.Assembly8
