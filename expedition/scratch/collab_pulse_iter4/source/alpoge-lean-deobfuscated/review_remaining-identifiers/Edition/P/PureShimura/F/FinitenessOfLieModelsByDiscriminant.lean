/- Reading edition
Characterizes Lie structure maps through Kronecker products of structure constants,
transports structures along rational changes of basis, and proves finitely many models
occur for a fixed Killing discriminant.
-/

import P.PureShimura.P.PadicFrameReductionData
import P.PureShimura.S.Sl2FrameExponentialCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.C
open Matrix PureShimura2.L PureShimura2.R PureShimura2.E.TorsionApproximation
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker
variable {n : ℕ} {L L' : LieLattice2 n}

section
variable {R : Type} [CommRing R] {g g' : SquareMatrix n R}
variable (L L') in
def isEquivariant (g : SquareMatrix n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem ad_single_mul_eq_struct_kron (g : SquareMatrix n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (mulSpec L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, mulSpec, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem isLieMap_iff_kron : isEquivariant L L' g ↔ g * mulSpec L R = mulSpec L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * mulSpec L R) k (i, j) := fun i k j => by
    simp [ad, mulSpec, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, ad_single_mul_eq_struct_kron], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, ad_single_mul_eq_struct_kron])
theorem isEquivariant.ad_mulVec_eq_conj (h : isEquivariant L L' g) (e : g * g' = 1) (x : Vec2 n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem isEquivariant.killingMatrix2 (h : isEquivariant L L' g) (e : g * g' = 1) : gᵀ * killingMatrix2 L' R * g = killingMatrix2 L R := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, h.ad_mulVec_eq_conj e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem det_mem_subring5 {S : Subring R} (h : Support2 S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem isEquivariant.periodPoints2 {g g' : SquareMatrix n ℝ} (a : isEquivariant L L' g) (e : g * g' = 1) {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) : g *ᵥ y ∈ periodPoints2 L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.ad_mulVec_eq_conj e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura2.killingMatrix2 L ℝ * twistMatrix L y) * g').PosDef at this
    change (-(PureShimura2.killingMatrix2 L' ℝ * twistMatrix L' (g *ᵥ y))).PosDef
    have t : twistMatrix L' (g *ᵥ y) = g * twistMatrix L y * g' := by
      simp only [twistMatrix, a.ad_mulVec_eq_conj e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.killingMatrix2 e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem isEquivariant.realMatrix_and_inv {α α' : SquareMatrix n ℚ} (a : isEquivariant L L' α) (e : α * α' = 1) : isEquivariant L L' (realMatrix α) ∧ realMatrix α * realMatrix α' = 1 :=
  ⟨isLieMap_iff_kron.2 (by ext k p; simpa [mul_apply, mulSpec, realMatrix] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (isLieMap_iff_kron.1 a) k p)),
    (map_mul (ratMatrixCastHom ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem isEquivariant.equivariantBasisChange {α α' : SquareMatrix n ℚ} (a : isEquivariant L L' α) (e : α * α' = 1) {J J'} (h : J ∈ PureShimura2.periodPoints2 L) (h' : J' ∈ PureShimura2.periodPoints2 L') (p : realMatrix α *ᵥ J ∈ hermitianDomain2 L' J') :
    Datum2.EquivariantBasisChanges ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change realMatrix α *ᵥ x ∈ hermitianDomain2 L' J'
  rw [hermitianDomain2, connectedComponentIn_eq p]
  have s : (realMatrix α).mulVec '' PureShimura2.periodPoints2 L ⊆ PureShimura2.periodPoints2 L' := by rintro _ ⟨v, m, rfl⟩; exact (a.realMatrix_and_inv e).1.periodPoints2 (a.realMatrix_and_inv e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (realMatrix α).mulVec)
    (realMatrix α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem exists_lie_transport {e e' : SquareMatrix n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * mulSpec L ℚ * (e ⊗ₖ e)) k p) : ∃ L', mulSpec L' ℤ = β ∧ isEquivariant L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → SquareMatrix n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [ad_single_mul_eq_struct_kron]
  have hSumAd : ∀ x : Vec2 n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_ad_linear, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [ad_mul_vec_antisymm, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (hSumAd _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, ad_bracket_eq_commutator, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (hSumAd _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem trace_block_square (h : (killingMatrix2 L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (killingMatrix2 L ℝ ⊗ₖ killingMatrix2 L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ)) (d • mulSpec L ℝ) 0 * fromBlocks 0 (-(K * (mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ)) (d • mulSpec L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * killingMatrix2 L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ * mulSpec L ℝ) (i, j) (i', j') =
      -(killingMatrix2 L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (ad_skew_killing _)]
    simp [ad, mulSpec, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ * mulSpec L ℝ) (i, j) (i', j') = -killingMatrix2 L ℝ i i' := fun i i' => by
    have := killing_eq_trace_ad_mul (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ * mulSpec L ℝ)).trace = -n := by
    generalize (mulSpec L ℝ)ᵀ * killingMatrix2 L ℝ * mulSpec L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : SquareMatrix n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • mulSpec L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem conjugated_structure_bounded (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : Datum2, D.n = n → (killingMatrix2 D.L ℤ).det = Δ →
    ∀ P y, D.IntegralChangeOfBasis P c y → ∀ i j, |(P⁻¹.1 * mulSpec D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := haStep hFrame7 ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have hCastKillingMatrix : intMatrixToReal2 (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℝ := by ext; simp [intMatrixToReal2, killingMatrix2]
  have hMapTensorSelf : ∀ A : SquareMatrix D.n ℤ, intMatrixToReal2 (A ⊗ₖ A) = intMatrixToReal2 A ⊗ₖ intMatrixToReal2 A := fun A => by ext; simp [intMatrixToReal2]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (killingMatrix2 D.L ℤ).det ^ D.n * (killingMatrix2 D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (killingMatrix2 D.L ℝ ⊗ₖ killingMatrix2 D.L ℝ) * intMatrixToReal2 K' = (d : ℝ) • 1 :=
    ⟨(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det, adjugate (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (killingMatrix2 D.L ℤ).det ≠ 0 := fun e => killing_det_ne_zero (R := ℝ) D.mem (by rw [← hCastKillingMatrix, intMatrixToReal2, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← hCastKillingMatrix, ← hMapTensorSelf, ← intCastMatrix_mul, mul_adjugate]
      generalize (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det = e
      ext a b; simp only [intMatrixToReal2, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (mulSpec D.L ℤ)ᵀ * killingMatrix2 D.L ℤ)) (d • mulSpec D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : intMatrixToReal2 A = fromBlocks 0 (-(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ)) ((d : ℝ) • mulSpec D.L ℝ) 0 := by
    rw [hA, ← hCastKillingMatrix]; ext (a | a) (b | b) <;> simp [intMatrixToReal2, mulSpec, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← trace_block_square (killing_det_ne_zero D.mem) hK, ← eA] at hN
  have p := PrimeFiltrationFamily.mem_period_points_of_mem_domain hy
  have hChiSquared := ((mulVec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ w).1
  have hChiIterate := ((mulVec_eq_zero_of_det_ne_zero _ _ _ _ _ m0 ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ (pow_pos hc 2) hChiSquared).1 _ m0 (min_le_right _ _))).2 _ χ
    ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.twistedKillingForm y = -((twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ) := by rw [twist_transpose_killing p]; rfl
  have hTwistedKillingSymm : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef hy).1
  have a1 : ((d : ℝ) • mulSpec D.L ℝ)ᵀ * D.twistedKillingForm y = (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) * -(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ) := by
    rw [q, show ∀ X : SquareMatrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intMatrixToReal2 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (mulSpec D.L ℝ), ← isHom_iff_structureMatrix.1 (isAut_involution p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) 0 0 (D.twistedKillingForm y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show intMatrixToReal2 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (intMatrixToReal2 P.1 ⊗ₖ intMatrixToReal2 P.1) 0 0 (intMatrixToReal2 P.1) by
        ext (a | a) (b | b) <;> simp [intMatrixToReal2]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, intMatrixToReal2] using hChiIterate) (by
      have := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, hTwistedKillingSymm, transpose_transpose] at a2
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem specialization4 (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (LieLattice2 n × Vec2 n ℝ), 𝒟.Finite ∧
    ∀ (L : LieLattice2 n) J (h : J ∈ periodPoints2 L), (killingMatrix2 L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ periodPoints2 p.1) (κ : IntGL n), Datum2.EquivariantBasisChanges ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (castMap2 κ) := by
  obtain ⟨c, hc, H⟩ := finite_order_congruent_four_eq_id gatherAt routing_lower_bound n
  obtain ⟨N, hN⟩ := conjugated_structure_bounded mulVec_eq_zero_of_det_ne_zero hFrame7 n Δ hc
  choose! y hy using fun (L : LieLattice2 n) (h : (periodPoints2 L).Nonempty) => h
  have f : {L : LieLattice2 n | (periodPoints2 L).Nonempty ∧ ∀ i j, |mulSpec L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => mulSpec L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (finite_fiber2 (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ Datum2.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (PrimeFiltrationFamily.twisted_killing_posDef m)
  obtain ⟨L', e, a⟩ := exists_lie_transport (L := L) (cast_integral_matrix_inv_products (R := ℚ) P).1 (β := P⁻¹.1 * mulSpec L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, mulSpec, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (cast_integral_matrix_inv_products (R := ℚ) P).2
  have p := (a.realMatrix_and_inv i).1.periodPoints2 (a.realMatrix_and_inv i).2 h
  obtain ⟨Y, -, z, hTraceBounds, topGram, hActiveSpec⟩ := isActiveSlot (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨hTraceBounds, topGram⟩, rfl⟩, hTraceBounds, P⁻¹,
    a.equivariantBasisChange i h hTraceBounds (hActiveSpec ▸ exp_ad_mem_hermitianDomain Y (mem_connectedComponentIn hTraceBounds))⟩

theorem exists_rational_approximant (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ periodPoints2 L) (g : SquareMatrix n ℚ_[ℓ]) (u : IsUnit g) (a : harm L g) : ∃ (L' : LieLattice2 n) (J : Vec2 n ℝ)
    (h : J ∈ periodPoints2 L') (e : ℕ) (A A' : SquareMatrix n ℤ) (α : SquareMatrix n ℚ), Datum2.EquivariantBasisChanges ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (killingMatrix2 L' ℤ).det = (killingMatrix2 L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : SquareMatrix n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : SquareMatrix n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := localShiftPoint i
  replace b := norm_le_one_iff_supported_padicInt.1 b
  replace b' := norm_le_one_iff_supported_padicInt.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => exists_int_of_norm_le_one (structureData_mem_of_supported (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := structureData_mem_of_supported (L := L) (T := 0) b b' (.inl (k, p))
    rwa [structureData_invariant_of_aut a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← map_structureData] at this)
  obtain ⟨L', -, a'⟩ := exists_lie_transport (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.realMatrix_and_inv j').1.periodPoints2 (a'.realMatrix_and_inv j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.killingMatrix2 i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : SquareMatrix n ℚ, (ratMatrixCastHom ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := exists_int_of_norm_le_one (det_mem_subring5 s) (by
    have : ‖_‖ ≤ 1 := det_mem_subring5 b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := exists_int_of_norm_le_one (det_mem_subring5 s') (by
    have : ‖_‖ ≤ 1 := det_mem_subring5 b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : SquareMatrix n ℚ, Support2 (integersAwayFrom ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : SquareMatrix n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.equivariantBasisChange j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : LieLattice2 n, (killingMatrix2 L ℚ).det = (killingMatrix2 L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.killingMatrix2 j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end PureShimura2.baseMultiplicity.C
