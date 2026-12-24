/- Reading edition
Studies Lie subalgebras of mixed dimension g+r built from blocks (a, v, S), relating
membership, brackets with period graphs and real or complex spans to compatibility
conditions on a base point.
-/

import P.MixedShimura.R.RationalSpanBaseChangeLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.FieldDegreeStatement
open Matrix Complex Siegel2 MixedShimura2.ParabolicLieAlgebraBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : Sub r} {T T' : CoordinateFamily (g + r)}

def HasLieBlockDecomposition (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, toSubmodule2 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def hPos13 (𝔥 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) (T : CoordinateFamily (g + r)) : Prop :=
  Siegel2.TorsionMatrixCompatibility 𝔥 (tau2 T) ∧ (∀ b ∈ B, hcLe2 (tau2 T) * realMatrix b ∈ baseChangeSubmodule ℝ B ∧ scaledBoxBudget (lowerUnit T) (realMatrix b) ∈ baseChangeSubmodule ℝ L) ∧ ∀ a ∈ 𝔥, toR a * lowerUnit T ∈ baseChangeSubmodule ℝ B

theorem HasLieBlockDecomposition.complex_block_mem_iff (h : HasLieBlockDecomposition 𝔩 𝔥 B L) {a : MatrixFamily g ℝ} {v : IsPowerProductForm g r ℂ} {S : ReducedFourVertexData r ℂ} :
    toSubmodule2 0 (local_rules a) v S ∈ MixedShimura2.degreeBlock 𝔩 ↔ a ∈ project2 𝔥 ∧ v ∈ baseChangeSubmodule ℂ B ∧ S ∈ baseChangeSubmodule ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (of_real_matrix_mem_complex_span_iff (U := 𝔥.toSubmodule)))
  refine (mem_rationalSpan_iff_functionals (U := 𝔩.toSubmodule)).trans ?_
  simp only [mem_rationalSpan_iff_functionals, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (toSubmodule2 0 (local_rules a) v S).map φ = _ from map_lie_block_matrix φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem toC_blockMatrix_cast (c : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    toC (toSubmodule2 c a v S) = toSubmodule2 (c : ℂ) (local_rules (toR a)) (local_rules (realMatrix v)) (local_rules (realMatrix S)) :=
  (map_lie_block_matrix (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, realMatrix, toR])

theorem of_real_matrix_mul5 {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : local_rules (x * y) = local_rules x * local_rules y :=
  Matrix.map_mul (f := ofRealHom)
theorem of_real_matrix_sub2 {m n : Type} (x y : Matrix m n ℝ) : local_rules (x - y) = local_rules x - local_rules y := by ext; simp [local_rules]
theorem complexify_zero {m n : Type} : local_rules (0 : Matrix m n ℝ) = 0 := by ext; simp [local_rules]
theorem realMatrix_zero {m n : Type} : realMatrix (0 : Matrix m n ℚ) = 0 := by ext; simp [realMatrix]
theorem cast_pairing_eq (v w : IsPowerProductForm g r ℝ) : local_rules (scaledBoxBudget v w) = scaledBoxBudget (local_rules v) (local_rules w) := map_symplectic_bracket3 ofRealHom v w
theorem realMatrix_mem_realSpan {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : realMatrix A ∈ baseChangeSubmodule ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem lie_mul_mem_realSpan (h : IsSplitGadget 𝔥 B L) {a : MatrixFamily g ℝ} {v : IsPowerProductForm g r ℝ} (ha : a ∈ project2 𝔥) (hWitness : v ∈ baseChangeSubmodule ℝ B) : a * v ∈ baseChangeSubmodule ℝ B := by
  refine map_mem_of_mem_rationalSpan (U := 𝔥.toSubmodule) (V := baseChangeSubmodule ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine map_mem_of_mem_rationalSpan (V := baseChangeSubmodule ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) hWitness
  exact (congrArg (· ∈ baseChangeSubmodule ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (realMatrix_mem_realSpan (h.2.2.1 A hA b hb))
theorem pairing_mem_realSpan (h : IsSplitGadget 𝔥 B L) {v w : IsPowerProductForm g r ℝ} (hWitness : v ∈ baseChangeSubmodule ℝ B) (hw : w ∈ baseChangeSubmodule ℝ B) : scaledBoxBudget v w ∈ baseChangeSubmodule ℝ L := by
  refine map_mem_of_mem_rationalSpan (V := baseChangeSubmodule ℝ L) ((pairingBilinearMap ℝ).flip w) (fun A hA => ?_) hWitness
  refine map_mem_of_mem_rationalSpan (V := baseChangeSubmodule ℝ L) (pairingBilinearMap ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ baseChangeSubmodule ℝ L) (map_symplectic_bracket3 (Rat.castHom ℝ) A b)).mp (realMatrix_mem_realSpan (h.2.2.2 A hA b hb))
theorem hPos13.complex_structure_mul_mem (h : hPos13 𝔥 B L T) {b : IsPowerProductForm g r ℝ} (hb : b ∈ baseChangeSubmodule ℝ B) : hcLe2 (tau2 T) * b ∈ baseChangeSubmodule ℝ B :=
  map_mem_of_mem_rationalSpan (V := baseChangeSubmodule ℝ B) (mulLeftLinearMap _ ℝ (hcLe2 (tau2 T))) (fun b hb => (h.2.1 b hb).1) hb
theorem hPos13.bracket_mem_real_span (h : hPos13 𝔥 B L T) {b : IsPowerProductForm g r ℝ} (hb : b ∈ baseChangeSubmodule ℝ B) : scaledBoxBudget (lowerUnit T) b ∈ baseChangeSubmodule ℝ L :=
  map_mem_of_mem_rationalSpan (V := baseChangeSubmodule ℝ L) (pairingBilinearMap ℝ (lowerUnit T)) (fun b hb => (h.2.1 b hb).2) hb
theorem hPos13.v (h : hPos13 𝔥 B L T) {a : MatrixFamily g ℝ} (ha : a ∈ project2 𝔥) : a * lowerUnit T ∈ baseChangeSubmodule ℝ B :=
  map_mem_of_mem_rationalSpan (U := 𝔥.toSubmodule) (V := baseChangeSubmodule ℝ B) (mulRightLinearMap _ ℝ (lowerUnit T)) h.2.2 ha
theorem infinitesimal_symplectic_commutator {a b : MatrixFamily g ℝ} (ha : IsInfinitesimallySymplectic a) (hb : IsInfinitesimallySymplectic b) : IsInfinitesimallySymplectic (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [IsInfinitesimallySymplectic, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem property_of_mem_span (h : IsSymplecticLieSubalgebra 𝔥) {a : MatrixFamily g ℝ} (ha : a ∈ project2 𝔥) : IsInfinitesimallySymplectic a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact map_infinitesimal_symplectic (Rat.castHom ℝ) (h A hA)
  | zero => exact is_symplectic_lie_zero2
  | add x y _ _ a b => rw [IsInfinitesimallySymplectic, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : coefficientNorm2) (m1 : LieBlockAlgebraStatement) (hTransport14 : ComplexStructureEquivariance) (hT : T ∈ siegelBlockMatrices g r)
include m1 in
theorem mk_decomposed_and_parabolic (ε : Bool) (h : IsSplitGadget 𝔥 B L) : HasLieBlockDecomposition (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, IsParabolicInfinitesimal A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', hWitness, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (lie_block_eq_iff _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, hWitness, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (block_condition_iff_decomposition m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 hTransport14 hT
theorem exists_bracket_graph_blockVector (c : ℂ) {a : MatrixFamily g ℝ} (ha : IsInfinitesimallySymplectic a) (b : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ) :
    ∃ X Y, ⁅inducedMap T, toSubmodule2 c (local_rules a) b S⁆ = toSubmodule2 0 (local_rules (hcLe2 (tau2 T) * a - a * hcLe2 (tau2 T))) X Y := by
  rw [of_real_matrix_sub2, of_real_matrix_mul5, of_real_matrix_mul5, (hTransport14 g r T hT).2.2.1]
  exact ⟨_, _, lie_bracket_lie_block _ _ _ _ _ _ m1 (map_infinitesimal_symplectic ofRealHom ((l1 g).1 (tau2 T) hT.2).2.1) (map_infinitesimal_symplectic ofRealHom ha)⟩

theorem lie_bracket_block_formula {a : MatrixFamily g ℝ} (ha : IsInfinitesimallySymplectic a) (b : IsPowerProductForm g r ℝ) (S : ReducedFourVertexData r ℂ) : ⁅inducedMap T, toSubmodule2 0 (local_rules a) (local_rules b) S⁆ =
    toSubmodule2 0 (local_rules (hcLe2 (tau2 T) * a - a * hcLe2 (tau2 T)))
      (-(I • local_rules (a * lowerUnit T) - local_rules (a * (hcLe2 (tau2 T) * lowerUnit T))) - (I • local_rules b - local_rules (hcLe2 (tau2 T) * b)))
      (I • local_rules (scaledBoxBudget (lowerUnit T) b) - local_rules (scaledBoxBudget (hcLe2 (tau2 T) * lowerUnit T) b) - (2 * I) • S) := by
  rw [(hTransport14 g r T hT).2.2.1, lie_bracket_lie_block _ _ _ _ _ _ m1 (a := local_rules _) (a' := local_rules a)
    (map_infinitesimal_symplectic ofRealHom ((l1 g).1 (tau2 T) hT.2).2.1) (map_infinitesimal_symplectic ofRealHom ha)]
  congr 1
  · rw [of_real_matrix_sub2, of_real_matrix_mul5, of_real_matrix_mul5]
  · simp only [of_real_matrix_mul5, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [cast_pairing_eq]
    simp [pairing_eq_bilinear_map]

theorem compatible_of_decomposed (hd : HasLieBlockDecomposition 𝔩 𝔥 B L) (h : TorsionMatrixCompatibility 𝔩 T) : hPos13 𝔥 B L T := by
  have sp : IsSymplecticLieSubalgebra 𝔥 := fun a ha => (symplectic_lie_and_symm_of_block_condition m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.complex_block_mem_iff.1 ((congrArg (· ∈ MixedShimura2.degreeBlock 𝔩)
    (lie_bracket_block_formula l1 m1 hTransport14 hT (a := toR a) (map_infinitesimal_symplectic (Rat.castHom ℝ) (sp a ha)) (realMatrix b) 0)).mp (by
      simpa only [toC_blockMatrix_cast, Rat.cast_zero, realMatrix_zero, complexify_zero, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, hZeroMem13, hZeroCase⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : MatrixFamily g ℚ) = 0 from realMatrix_zero, Matrix.zero_mul, complexify_zero, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, I_smul_sub_mem_complex_span_iff] at hZeroMem13 hZeroCase
    exact ⟨hZeroMem13.2, hZeroCase.1⟩
  · have hZeroMem13 := (k a ha 0 (zero_mem _)).2.1
    simp only [realMatrix_zero, Matrix.mul_zero, complexify_zero, smul_zero, sub_zero, neg_mem_iff, I_smul_sub_mem_complex_span_iff] at hZeroMem13
    exact hZeroMem13.1

omit m1 hTransport14 in
theorem hPos13.shifted_mem_lattice_of_mem (h : hPos13 𝔥 B L T) {b : IsPowerProductForm g r ℝ} (hb : b ∈ baseChangeSubmodule ℝ B) : MixedShimura2.scaledBoxBudget (hcLe2 (tau2 T) * lowerUnit T) b ∈ baseChangeSubmodule ℝ L := by
  rw [bracket_mul_eq_neg_bracket_mul ((l1 g).1 (tau2 T) hT.2).2.1]
  exact neg_mem (h.bracket_mem_real_span (h.complex_structure_mul_mem hb))

theorem mk_compatible_of_conditions (ht : IsSplitGadget 𝔥 B L) (h : hPos13 𝔥 B L T) : TorsionMatrixCompatibility (mk false 𝔥 B L) T := by
  refine ⟨hT, (mk_decomposed_and_parabolic m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, toC_blockMatrix_cast, Rat.cast_zero, ← Ring.lie_def, lie_bracket_block_formula l1 m1 hTransport14 hT (a := toR a) (map_infinitesimal_symplectic (Rat.castHom ℝ) (ht.1 a ha)),
    (mk_decomposed_and_parabolic m1 _ ht).1.complex_block_mem_iff]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (I_smul_sub_mem_complex_span_iff.2 ⟨h.2.2 a ha, ?_⟩)) (I_smul_sub_mem_complex_span_iff.2 ⟨realMatrix_mem_realSpan hb, (h.2.1 b hb).1⟩),
    sub_mem (I_smul_sub_mem_complex_span_iff.2 ⟨(h.2.1 b hb).2, h.shifted_mem_lattice_of_mem l1 hT (realMatrix_mem_realSpan hb)⟩) (Submodule.smul_mem _ _ (of_real_matrix_mem_complex_span (realMatrix_mem_realSpan hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.complex_structure_mul_mem (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem admissible_split_iff (ht : IsSplitGadget 𝔥 B L) : IsAdmissibleExtension (mk true 𝔥 B L) T ↔ Siegel2.IsAdmissibleExtension 𝔥 (tau2 T) ∧ lowerUnit T ∈ baseChangeSubmodule ℝ B ∧ hSignSq T ∈ baseChangeSubmodule ℂ L := by
  have w : I • toC (toSubmodule2 1 0 (0 : IsPowerProductForm g r ℚ) 0) ∈ degreeBlock (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have hTwoINeZero : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [IsAdmissibleExtension, ← Submodule.sub_mem_iff_left _ w, (hTransport14 g r T hT).2.2.1, toC_blockMatrix_cast, smul_to_submodule _ _ _ _ _ m1, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : MatrixFamily g ℚ) = 0 from realMatrix_zero, realMatrix_zero, complexify_zero, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (mk_decomposed_and_parabolic m1 _ ht).1.complex_block_mem_iff, I_smul_sub_mem_complex_span_iff]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ hTwoINeZero).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (of_real_matrix_mem_complex_span (pairing_mem_realSpan ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := lie_mul_mem_realSpan ht a.2.2 b
  exact ⟨hT, (mk_decomposed_and_parabolic m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (of_real_matrix_mem_complex_span (pairing_mem_realSpan ht b c)))⟩

theorem graph_sub_mem_iff (hd : HasLieBlockDecomposition 𝔩 𝔥 B L) (ht : IsSplitGadget 𝔥 B L) (h : hPos13 𝔥 B L T) (hT' : T' ∈ siegelBlockMatrices g r) : inducedMap T' - inducedMap T ∈ degreeBlock 𝔩 ↔
    tau2 T' ∈ Siegel2.lieLocus 𝔥 (tau2 T) ∧ lowerUnit T' - lowerUnit T ∈ baseChangeSubmodule ℝ B ∧ hSignSq T' - hSignSq T ∈ baseChangeSubmodule ℂ L := by
  rw [(hTransport14 g r T hT).2.2.1, (hTransport14 g r T' hT').2.2.1, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, sub_self, ← of_real_matrix_sub2, hd.complex_block_mem_iff,
    sub_sub_sub_comm, ← smul_sub, ← of_real_matrix_sub2, ← of_real_matrix_sub2, I_smul_sub_mem_complex_span_iff, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← of_real_matrix_sub2,
    show tau2 T' ∈ Siegel2.lieLocus 𝔥 (tau2 T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : hcLe2 (tau2 T') * lowerUnit T' - hcLe2 (tau2 T) * lowerUnit T ∈ baseChangeSubmodule ℝ B := by
    convert add_mem (add_mem (h.v a) (h.complex_structure_mul_mem b)) (lie_mul_mem_realSpan ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : scaledBoxBudget (lowerUnit T') (hcLe2 (tau2 T') * lowerUnit T') - scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T) ∈ baseChangeSubmodule ℝ L := by
    convert add_mem (sub_mem (h.bracket_mem_real_span c) (h.shifted_mem_lattice_of_mem l1 hT b)) (pairing_mem_realSpan ht b c) using 1
    rw [pairing_skew (hcLe2 (tau2 T) * lowerUnit T)]
    simp only [pairing_eq_bilinear_map, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (of_real_matrix_mem_complex_span d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end MixedShimura2.FieldDegreeStatement
