/- Reading edition
Studies the block matrix P⊗P ⊕ P and an integral structure-constant block commuting with
it, proves nondegeneracy of Killing tensor products, and relates integral denominators to
p-adic integrality away from p.
-/

import P.PureShimura.A.AdelicDenominatorBoundsForMatrices
import P.PureShimura.O.OrbitTransitivityDischarge

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open L (harm twistMatrix isAut_involution)
open R (mulSpec isHom_iff_structureMatrix)
open Siegel2 (intMatrixToReal2 LaurentPoly)
open Transfer4 (queryKey Lower2)
open scoped Kronecker
variable {n : ℕ} {Λ : LieLattice2 n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : SquareMatrix n S}

theorem haStep (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → intMatrixToReal2 Z = P' * A * P → LaurentPoly c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.haStep hFrame7 κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : intMatrixToReal2 (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have e3 : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, e3]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem isHom_intMatrixToReal (f : S →+* S') (h : harm Λ P) : harm Λ (P.map f) := isHom_iff_structureMatrix.2 (by
  ext k p; simpa [mul_apply, mulSpec] using congrArg f (congrFun (congrFun (isHom_iff_structureMatrix.1 h) k) p))
abbrev PairSumIndex (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def AdmissibleSubspaceSequence (P : SquareMatrix n S) : Matrix (PairSumIndex n) (PairSumIndex n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem tensorBlock_mul : AdmissibleSubspaceSequence (P * Q) = AdmissibleSubspaceSequence P * AdmissibleSubspaceSequence Q := by simp [AdmissibleSubspaceSequence, fromBlocks_multiply, mul_kronecker_mul]
theorem tensorBlock_mul_eq_one (h : P * Q = 1) : AdmissibleSubspaceSequence P * AdmissibleSubspaceSequence Q = 1 := by rw [← tensorBlock_mul, h, AdmissibleSubspaceSequence, one_kronecker_one, fromBlocks_one]
theorem tensorBlock_map (f : S →+* S') : (AdmissibleSubspaceSequence P).map f = AdmissibleSubspaceSequence (P.map f) := by ext (a | a) (b | b) <;> simp [AdmissibleSubspaceSequence]
theorem tensorBlock_transpose : (AdmissibleSubspaceSequence P)ᵀ = AdmissibleSubspaceSequence Pᵀ := by ext (a | a) (b | b) <;> simp [AdmissibleSubspaceSequence]
theorem mem_matrix_of_mem {A : Subring S} (h : P ∈ A.matrix) : AdmissibleSubspaceSequence P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def adjugateKroneckerKilling := adjugate (killingMatrix2 Λ S ⊗ₖ killingMatrix2 Λ S)
variable (Λ S) in
def matchesActivity : Matrix (PairSumIndex n) (PairSumIndex n) S := fromBlocks 0 (-(adjugateKroneckerKilling Λ S * (mulSpec Λ S)ᵀ * killingMatrix2 Λ S)) ((killingMatrix2 Λ S ⊗ₖ killingMatrix2 Λ S).det • mulSpec Λ S) 0
theorem structureBlock_map (f : S →+* S') : (matchesActivity Λ S).map f = matchesActivity Λ S' := by
  have k : f.mapMatrix (killingMatrix2 Λ S ⊗ₖ killingMatrix2 Λ S) = killingMatrix2 Λ S' ⊗ₖ killingMatrix2 Λ S' := by ext; simp [killingMatrix2]
  rw [matchesActivity, matchesActivity, adjugateKroneckerKilling, adjugateKroneckerKilling, ← k, ← f.map_adjugate, ← f.map_det]
  generalize killingMatrix2 Λ S ⊗ₖ killingMatrix2 Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [mulSpec, killingMatrix2, mul_apply]
theorem structureBlock_mem_subring_matrix (A : Subring S) : matchesActivity Λ S ∈ A.matrix := structureBlock_map (Int.castRingHom S) ▸ fun i j => intCast_mem A (matchesActivity Λ ℤ i j)
theorem det_killing_kronecker_ne_zero {F : Type} [Field F] [CharZero F] (D : Datum2) : (killingMatrix2 D.L F ⊗ₖ killingMatrix2 D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.killing_det_ne_zero D.mem)) (pow_ne_zero _ (L.killing_det_ne_zero D.mem))
theorem structureBlock_commutes_tensorBlock (u : IsUnit (killingMatrix2 Λ S ⊗ₖ killingMatrix2 Λ S)) (h : harm Λ P) (e : P * Q = 1) : matchesActivity Λ S * AdmissibleSubspaceSequence P = AdmissibleSubspaceSequence P * matchesActivity Λ S := by
  have k1_2 : killingMatrix2 Λ S * P = Qᵀ * killingMatrix2 Λ S := by
    nth_rewrite 2 [← h.killingMatrix2 e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have k2 : (P ⊗ₖ P) * adjugateKroneckerKilling Λ S = adjugateKroneckerKilling Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, k1_2, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, adjugateKroneckerKilling, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [matchesActivity, AdmissibleSubspaceSequence, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    isHom_iff_structureMatrix.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k2, Matrix.mul_assoc _ _ P, k1_2, Matrix.mul_assoc _ _ (mulSpec Λ S)ᵀ, ← transpose_mul,
    ← isHom_iff_structureMatrix.1 (h.inv2 e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem structureBlock_transpose_commutes_form (D : Datum2) : (matchesActivity D.L ℝ)ᵀ * AdmissibleSubspaceSequence (D.twistedKillingForm D.y₀) = AdmissibleSubspaceSequence (D.twistedKillingForm D.y₀) * matchesActivity D.L ℝ := by
  have q : D.twistedKillingForm D.y₀ = -((twistMatrix D.L D.y₀)ᵀ * killingMatrix2 D.L ℝ) := by rw [R.twist_transpose_killing D.mem]; rfl
  have hTransposeEq : (D.twistedKillingForm D.y₀)ᵀ = D.twistedKillingForm D.y₀ := D.mem.2.1
  have a1 : ((killingMatrix2 D.L ℝ ⊗ₖ killingMatrix2 D.L ℝ).det • mulSpec D.L ℝ)ᵀ * D.twistedKillingForm D.y₀ =
      (D.twistedKillingForm D.y₀ ⊗ₖ D.twistedKillingForm D.y₀) * -(adjugateKroneckerKilling D.L ℝ * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ) := by
    rw [q, show ∀ X : SquareMatrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjugateKroneckerKilling D.L ℝ),
      adjugateKroneckerKilling, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (mulSpec D.L ℝ), ← isHom_iff_structureMatrix.1 (isAut_involution D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, hTransposeEq, transpose_transpose] at a2
  simp only [matchesActivity, AdmissibleSubspaceSequence, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def segmentProfile (f : S →+* S') : (SquareMatrix n S)ˣ →* (SquareMatrix n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : Datum2)
def BoundedRepresentation (P : (SquareMatrix D.n ℚ)ˣ) : Prop := (∃ N, Lower2 N P.1) ∧ ∀ l : PrimesAwayFromP 0, ∃ g k : (SquareMatrix D.n ℚ_[l.1.1])ˣ, harm D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ segmentProfile (Rat.castHom _) P = g * k
def BoundedRepresentatives (c : ℝ) := {P // BoundedRepresentation D P ∧ ∃ χ, LaurentPoly c ((segmentProfile (Rat.castHom ℝ) P).1ᵀ * D.twistedKillingForm D.y₀ * (segmentProfile (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem finite_range_scaled_killing (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : BoundedRepresentatives D c => P.1⁻¹.1 * mulSpec D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := haStep hFrame7 (PairSumIndex D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matchesActivity D.L ℝ * matchesActivity D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (PairSumIndex D.n) (PairSumIndex D.n) ℤ =>
    (killingMatrix2 D.L ℚ ⊗ₖ killingMatrix2 D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, hPCond⟩, χ, w⟩, rfl⟩
  have hChiSquared := ((mulVec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ w).1
  have hChiIterate := ((mulVec_eq_zero_of_det_ne_zero _ _ _ _ _ m0 ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ (pow_pos hc 2) hChiSquared).1 _ m0 (min_le_right _ _))).2 _ χ
    ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (AdmissibleSubspaceSequence P⁻¹.1 * matchesActivity D.L ℚ * AdmissibleSubspaceSequence P.1).map (Rat.castHom F) =
      AdmissibleSubspaceSequence (segmentProfile (Rat.castHom F) P)⁻¹.1 * matchesActivity D.L F * AdmissibleSubspaceSequence (segmentProfile (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, tensorBlock_map, tensorBlock_map, structureBlock_map]; rfl
  obtain ⟨Z, hCastZ⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = AdmissibleSubspaceSequence P⁻¹.1 * matchesActivity D.L ℚ * AdmissibleSubspaceSequence P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      not_dvd_den_of_norm_le_one (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := hPCond ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (mem_matrix_of_mem b') (structureBlock_mem_subring_matrix (Λ := D.L) _)) (mem_matrix_of_mem b)
        rw [← one_mul (matchesActivity _ _), ← tensorBlock_mul_eq_one g.inv_mul, mul_assoc (AdmissibleSubspaceSequence g⁻¹.1), ← structureBlock_commutes_tensorBlock ((isUnit_iff_isUnit_det _).2 (det_killing_kronecker_ne_zero D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (AdmissibleSubspaceSequence g.1), ← tensorBlock_mul, ← tensorBlock_mul, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (tensorBlock_mul_eq_one (Units.mul_inv _)) (by rw [← y, ← hCastZ]; ext; simp [intMatrixToReal2])
      (by rw [tensorBlock_transpose, ← tensorBlock_mul, ← tensorBlock_mul]; exact hChiIterate) (by
        have : 0 < (D.twistedKillingForm D.y₀).det := D.mem.2.det_pos
        rw [AdmissibleSubspaceSequence, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (structureBlock_transpose_commutes_form D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [hCastZ, AdmissibleSubspaceSequence, matchesActivity, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (det_killing_kronecker_ne_zero (F := ℚ) D)]
theorem intGL_has_denominator_one (γ : IntGL n) : Lower2 1 (segmentProfile (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem padicInt_matrix_of_denominator_coprime {N : ℕ} {P : (SquareMatrix n ℚ)ˣ} (h : Lower2 N P.1) (l : PrimesAwayFromP 0) (c : N.Coprime l.1.1) :
    (segmentProfile (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (segmentProfile (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (levelBounded_iff.1 (denominator_bound_of_rat (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(natSmul_iff h.1).1 this.1, (natSmul_iff h.1).1 this.2⟩
theorem BoundedRepresentation.mul {P} (h : BoundedRepresentation D P) (γ : IntGL D.n) : BoundedRepresentation D (P * segmentProfile (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, Lower2.lower_mul a (intGL_has_denominator_one γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := padicInt_matrix_of_denominator_coprime (intGL_has_denominator_one γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem base_proof {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : harm D.L a.1) (d : LevelBounded N a) : ∃ P, BoundedRepresentation D P ∧ LevelBounded 1 (a⁻¹ * toAdelicUnits p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ LevelBounded N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.exists_coprime_same_norm hp d.1
    have : ∀ (q : PrimesAwayFromP p) (b : SquareMatrix D.n (HasBoundedProjectiveCoords p)), densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • b) → densityProperty q 1 ((M : HasBoundedProjectiveCoords p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.pos_self_pairing q d.1).ne', natSmul_iff d.1] at k
      rwa [← mul_inv_cancel₀ (K.pos_self_pairing q m0).ne', natSmul_iff m0, e]
    exact ⟨M, c, levelBounded_iff.2 ⟨m0, fun q => ((levelBounded_iff.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := exists_int_matrix_congr (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, e3⟩ := PureShimura2.Reduction16.exists_matrix_gcd_decomposition B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • queryKey P * (N : ℚ)⁻¹ • queryKey Y' = 1 := by
    rw [smul_mul_smul_comm, ← castIntMatrix_mul, ← e3, ← Nat.cast_pow, castIntMatrix_natCast_smul, K.castIntMatrix_one, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (SquareMatrix D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have hMatrixSpec : Lower2 N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : diagonalRatCastHom p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (diagonalRatCastHom p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : SquareMatrix D.n ℚ, auxWidth p ((N : ℚ)⁻¹ • A) = diagonalRatCastHom p (N : ℚ)⁻¹ • auxWidth p A := fun A => Matrix.ext fun i j => map_mul (diagonalRatCastHom p) _ _
  obtain ⟨E, hE⟩ : ∃ E, auxWidth p (queryKey B) - (N : HasBoundedProjectiveCoords p) • a.1 = (N : HasBoundedProjectiveCoords p) ^ 2 • E :=
    ⟨diagonalRatCastHom p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have hAllQ : ∀ q, densityProperty q 1 E := fun q => (natSmul_iff (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := HasBoundedProjectiveCoords p), ← hE]; exact congruentMod_iff_entry_bounds.1 hB q)
  let φ : SquareMatrix D.n ℤ →+* SquareMatrix D.n (HasBoundedProjectiveCoords p) := (diagonalRatCastHom p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨k1_2, k2⟩ := PureShimura2.Reduction16.scaled_inverse_identities (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (HasBoundedProjectiveCoords p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (toAdelicUnits p P₀).inv_mul)
  have k : LevelBounded 1 (a⁻¹ * toAdelicUnits p P₀) := denominator_one_iff_local_bounds.2 fun q =>
    ⟨local_bound_of_eq ((congrArg (a⁻¹.1 * ·) (s _)).trans k1_2) <| (int_matrix_entries_norm_le_one X).add (((levelBounded_iff.1 d).2 q).2.densityOne_mul (((hAllQ q).densityOne_mul (int_matrix_entries_norm_le_one X)).add (int_matrix_entries_norm_le_one Y))),
      local_bound_of_eq ((congrArg (· * a.1) (s _)).trans (k2.trans (sub_eq_add_neg _ _))) <| (int_matrix_entries_norm_le_one X').add ((int_matrix_entries_norm_le_one Y').densityOne_mul (hAllQ q)).neg2⟩
  refine ⟨P₀, ⟨⟨N, hMatrixSpec⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (padicInt_matrix_of_denominator_coprime hMatrixSpec l (e ▸ c)).1, (padicInt_matrix_of_denominator_coprime hMatrixSpec l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨segmentProfile f a, segmentProfile f (a⁻¹ * toAdelicUnits p P₀), isHom_intMatrixToReal f h, (denominator_one_iff_local_bounds.1 k ⟨l.1, e⟩).1, (denominator_one_iff_local_bounds.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem auxGen_of_components (reduceModHom : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) : FiniteRationalRepresentatives := fun D => by
  obtain ⟨c, hc, H⟩ := R.finite_order_congruent_four_eq_id reduceModHom routing_lower_bound D.n
  let ρ := segmentProfile (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, BoundedRepresentation D P → ∃ (γ : IntGL D.n) (y : BoundedRepresentatives D c), y.1 = P * segmentProfile (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (segmentProfile (Rat.castHom ℝ) (segmentProfile (Int.castRingHom ℚ) γ)).1 = intMatrixToReal2 γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, Datum2.twistedKillingForm] using w
  cases isEmpty_or_nonempty (BoundedRepresentatives D c)
  · refine ⟨1, ∅, by simp, fun p N a hp idealUnit d => ?_⟩
    obtain ⟨a, rfl⟩ := idealUnit.1
    obtain ⟨P, g, -⟩ := base_proof hp idealUnit.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : BoundedRepresentatives D c => y.1⁻¹.1 * mulSpec D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → harm D.L (a.1 * b.1⁻¹).1 := fun a b e => isHom_iff_structureMatrix.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, harm D.L (ρ _).1 := fun y => isHom_intMatrixToReal _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z hOneLeZ2 dvd_of_hat_eq_zero hBaseEq8 using fun y => R.orbitTransitivity_holds _ _ _ D.mem _ ((h1 y).periodPoints2 (Units.mul_inv _) D.mem)
  have hComponentImage := fun y => (hBaseEq8 y).symm ▸ L.exp_ad_mem_hermitianDomain (Y y) (mem_connectedComponentIn (hOneLeZ2 y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((finite_range_scaled_killing mulVec_eq_zero_of_det_ne_zero hFrame7 hc).prod (R.finite_fiber2 D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, hOneLeZ2 y, dvd_of_hat_eq_zero y⟩)
  choose M hM using fun y : BoundedRepresentatives D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp idealUnit d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact Lower2.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := idealUnit.1
  obtain ⟨P, g, k⟩ := base_proof hp idealUnit.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : harm D.L (ρ _).1 := isHom_intMatrixToReal _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.inv_mulVec_mem_domain (h1 y) (Units.mul_inv _) D.mem (hComponentImage y) (e2 ▸ hComponentImage x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := Lower2.lower_mul (hM y) (Lower2.inv2 (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.absoluteHeight_iff.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.mulVec_mem_domain_of_translate a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.inv2 (Units.mul_inv _), fun _ => R.inv_mulVec_mem_domain a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (denominator_bound_of_rat (intGL_has_denominator_one γ))).of_dist_le2 (y := a⁻¹ * toAdelicUnits p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem reduction_from_matrix_bound (torus_fixing_statement : TorusFixesAndRegularElement) : AdjointGenerated := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (torus_fixing_statement D 𝔱 x m).2
  obtain ⟨P, e⟩ := PureShimura2.Reduction16.exists_polynomial_eq_of_commute (f := toLin' (ad D.L ℚ (matrixCentralizer t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => PrimeFiltrationFamily.trace_form_nondegenerate ⟨m.1.1, m.1.2.1, fun v k => by
      rw [commute_of_mem_realSpan m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.killing_ad_mulVec_left, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end PureShimura2.LatticeModel.Reduction16
