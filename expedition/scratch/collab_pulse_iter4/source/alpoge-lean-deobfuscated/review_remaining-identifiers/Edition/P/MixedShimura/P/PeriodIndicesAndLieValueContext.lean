/- Reading edition
Relates period quotient and inclusion matrices to two rank indices of Lie subspaces,
identifies their kernels with ad J eigenspaces, builds a block value context, and
characterizes admissibility through index comparisons.
-/

import P.MixedShimura.T.ThetaCoefficientCounting
import P.MixedShimura.L.LieBlockEigenspaceDimensions

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.scaleFactor5
open Matrix Complex Siegel2 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def stackIdentityZero (G : ℕ) : Matrix (SymplecticIndex G) (Fin G) ℂ := fromRows 1 0
def hSum8 (G : ℕ) : Matrix (Fin G) (SymplecticIndex G) ℂ := fromCols 0 1
def offDiagonalBlock (Δ : CoordinateFamily G) : MatrixFamily G ℂ := fromBlocks 0 Δ 0 0

theorem period_inclusion_partition_unity (T : CoordinateFamily G) : stackIdentityZero G * periodGraphQuotient T + periodGraphInclusion T * hSum8 G = 1 := by
  rw [stackIdentityZero, hSum8, periodGraphQuotient, periodGraphInclusion, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem quotient_mul_inclusion_eq_zero2 (T : CoordinateFamily G) : periodGraphQuotient T * periodGraphInclusion T = 0 := by simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]
theorem bracket_self_eq_zero (Δ : CoordinateFamily G) : offDiagonalBlock Δ * offDiagonalBlock Δ = 0 := by simp [offDiagonalBlock, fromBlocks_multiply]
theorem bracket_neg (Δ : CoordinateFamily G) : offDiagonalBlock (-Δ) = -offDiagonalBlock Δ := by simp [offDiagonalBlock, fromBlocks_neg]
theorem quotient_translate (T Δ : CoordinateFamily G) : periodGraphQuotient (T + Δ) = periodGraphQuotient T * (1 - offDiagonalBlock Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, periodGraphQuotient, periodGraphQuotient, offDiagonalBlock, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem inclusion_translate (T Δ : CoordinateFamily G) : periodGraphInclusion (T + Δ) = (1 + offDiagonalBlock Δ) * periodGraphInclusion T := by
  rw [Matrix.add_mul, Matrix.one_mul, periodGraphInclusion, periodGraphInclusion, offDiagonalBlock, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def hAtZero3 (T : CoordinateFamily G) : MatrixFamily G ℂ →ₗ[ℂ] CoordinateFamily G where
  toFun A := periodGraphQuotient T * A * periodGraphInclusion T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def periodGraphPairMap (T : CoordinateFamily G) : MatrixFamily G ℂ →ₗ[ℂ] Matrix (Fin G) (SymplecticIndex G) ℂ × Matrix (SymplecticIndex G) (Fin G) ℂ where
  toFun A := (periodGraphQuotient T * A, A * periodGraphInclusion T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem tagIndex_eq_finrank_map (U : Submodule ℂ (MatrixFamily G ℂ)) (T : CoordinateFamily G) : exists_lift_embedding U T = finrank ℂ (U.map (hAtZero3 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (hAtZero3 T)))
theorem pairIndex_eq_finrank_map (U : Submodule ℂ (MatrixFamily G ℂ)) (T : CoordinateFamily G) : periodGraphPairRank U T = finrank ℂ (U.map (periodGraphPairMap T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (periodGraphPairMap T)))
theorem mixed_dim_eq_kernel_add_projected (𝔩 : Lie G) (T : CoordinateFamily G) : MixedShimura2.hFinMod 𝔩 T = exists_lift_embedding (MixedShimura2.degreeBlock 𝔩) T := by
  rw [tagIndex_eq_finrank_map, MixedShimura2.degreeBlock, Submodule.map_span, Set.image_image]
  rfl

theorem finrank_map_add_ker3 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem kernels_eq_eigen_kernels (T : CoordinateFamily G) (J : MatrixFamily G ℂ) (h1 : J * periodGraphInclusion T = I • periodGraphInclusion T) (h2 : periodGraphQuotient T * J = -I • periodGraphQuotient T) (h3 : J * J = -1) :
    LinearMap.ker (hAtZero3 T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (periodGraphPairMap T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (SymplecticIndex G) n ℂ), periodGraphQuotient T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => eq_zero_of_smul_eq_zero i0 ?_⟩
    · have : Z = periodGraphInclusion T * (hSum8 G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← period_inclusion_partition_unity T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (periodGraphQuotient T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : MatrixFamily G ℂ, Z * periodGraphInclusion T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => eq_zero_of_smul_eq_zero i0 ?_⟩
    · have : Z = Z * stackIdentityZero G * periodGraphQuotient T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← period_inclusion_partition_unity T, Matrix.mul_add, ← Matrix.mul_assoc Z (periodGraphInclusion T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * periodGraphInclusion T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have hMulJJ : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show periodGraphQuotient T * A * periodGraphInclusion T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [ad_apply2, mul_sub, sub_mul, l1, hMulJJ, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (periodGraphQuotient T * A, A * periodGraphInclusion T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, hMulJJ, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := eq_zero_of_smul_eq_zero i0 (by linear_combination (norm := module) -a - b)
    exact ⟨eq_zero_of_smul_eq_zero two_ne_zero (by linear_combination (norm := module) c + h),
      eq_zero_of_smul_eq_zero two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (MatrixFamily G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : CoordinateFamily G) (h : offDiagonalBlock Δ ∈ U) :
    exists_lift_embedding U (T + Δ) ≤ exists_lift_embedding U T ∧ periodGraphPairRank U (T + Δ) ≤ periodGraphPairRank U T := by
  have e := bracket_self_eq_zero Δ
  have st : ∀ A ∈ U, (1 - offDiagonalBlock Δ) * A * (1 + offDiagonalBlock Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (offDiagonalBlock Δ) (ad (offDiagonalBlock Δ) A) = (2 : ℂ) • -(offDiagonalBlock Δ * A * offDiagonalBlock Δ) := by
      rw [two_smul]
      simp only [ad_apply2]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ad_apply2]
    noncomm_ring
  have e1 : (1 + offDiagonalBlock Δ) * (1 - offDiagonalBlock Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [tagIndex_eq_finrank_map, pairIndex_eq_finrank_map]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show periodGraphQuotient T * ((1 - offDiagonalBlock Δ) * A * (1 + offDiagonalBlock Δ)) * periodGraphInclusion T = periodGraphQuotient (T + Δ) * A * periodGraphInclusion (T + Δ)
    simp only [quotient_translate, inclusion_translate, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (SymplecticIndex G) ℂ × Matrix (SymplecticIndex G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (SymplecticIndex G) ℂ × Matrix (SymplecticIndex G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - offDiagonalBlock Δ), (1 + offDiagonalBlock Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show periodGraphQuotient T * ((1 - offDiagonalBlock Δ) * A * (1 + offDiagonalBlock Δ)) * (1 - offDiagonalBlock Δ) = periodGraphQuotient (T + Δ) * A
      simp only [quotient_translate, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + offDiagonalBlock Δ) * ((1 - offDiagonalBlock Δ) * A * (1 + offDiagonalBlock Δ) * periodGraphInclusion T) = A * periodGraphInclusion (T + Δ)
      simp only [inclusion_translate, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem toC_mul3 (A B : MatrixFamily G ℚ) : MixedShimura2.toC (A * B) = MixedShimura2.toC A * MixedShimura2.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem toC_sub2 (A B : MatrixFamily G ℚ) : MixedShimura2.toC (A - B) = MixedShimura2.toC A - MixedShimura2.toC B := by ext; simp [MixedShimura2.toC]

theorem ad_mem_degreeBlock (𝔩 : Lie G) : ∀ A ∈ MixedShimura2.degreeBlock 𝔩, ∀ B ∈ MixedShimura2.degreeBlock 𝔩, ad A B ∈ MixedShimura2.degreeBlock 𝔩 := by
  have k : ∀ A : MatrixFamily G ℂ, (∀ B ∈ 𝔩, ad A (MixedShimura2.toC B) ∈ MixedShimura2.degreeBlock 𝔩) → ∀ B ∈ MixedShimura2.degreeBlock 𝔩, ad A B ∈ MixedShimura2.degreeBlock 𝔩 := fun A h =>
    show MixedShimura2.degreeBlock 𝔩 ≤ (MixedShimura2.degreeBlock 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (MixedShimura2.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, toC_sub2, toC_mul3, toC_mul3, ad_apply2]⟩) A a)
  rwa [ad_apply2, neg_sub] at this

theorem span_le_conj_span (𝔩 : Lie G) : MixedShimura2.degreeBlock 𝔩 ≤ conjugateMatrixSubspace (MixedShimura2.degreeBlock 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [conjMatrix, MixedShimura2.toC])

theorem J_map2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem map_preserves {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : MatrixFamily G R} (h : IsInfinitesimallySymplectic a) : IsInfinitesimallySymplectic (a.map f) := by
  have := congrArg (fun A : MatrixFamily G R => A.map f) h
  simpa only [IsInfinitesimallySymplectic, Matrix.map_add _ (map_add f), Matrix.map_mul, J_map2, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def symplecticLieSubmodule (G : ℕ) : Submodule ℂ (MatrixFamily G ℂ) where
  carrier := {a | IsInfinitesimallySymplectic a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, IsInfinitesimallySymplectic, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [IsInfinitesimallySymplectic]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem ext_via_reindex {R : Type} {A B : MatrixFamily (g + r) R} (h : ∀ x y, A (e3 g r x) (e3 g r y) = B (e3 g r x) (e3 g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  exact h i j

theorem blockElement_reindex_apply {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : MixedShimura2.ReducedFourVertexData r R) (x y) :
    toSubmodule2 c a v S (e3 g r x) (e3 g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [toSubmodule2, matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem toSubmodule_map {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (s : MixedShimura2.ReducedFourVertexData r R) :
    (toSubmodule2 c a v s).map f = toSubmodule2 (f c) (a.map f) (v.map f) (s.map f) := by
  refine ext_via_reindex fun x y => ?_
  rw [Matrix.map_apply, blockElement_reindex_apply, blockElement_reindex_apply, ← J_map2 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def blockElementLinear (g r : ℕ) (R : Type) [Field R] : (R × MatrixFamily g R × IsPowerProductForm g r R × MixedShimura2.ReducedFourVertexData r R) →ₗ[R] MatrixFamily (g + r) R where
  toFun p := toSubmodule2 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := ext_via_reindex fun x y => by
    simp only [Matrix.add_apply, blockElement_reindex_apply]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := ext_via_reindex fun x y => by
    simp only [Matrix.smul_apply, blockElement_reindex_apply]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def altBilinear (g r : ℕ) (R : Type) [Field R] : IsPowerProductForm g r R →ₗ[R] IsPowerProductForm g r R →ₗ[R] MixedShimura2.ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun p p' q => by simp only [scaledBoxBudget, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [scaledBoxBudget, smul_sub])
  (fun p q q' => by simp only [scaledBoxBudget, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [scaledBoxBudget, smul_sub])

theorem exists_block_form_of_parabolic (m1 : LieBlockAlgebraStatement) {A : MatrixFamily (g + r) ℚ} (h : IsParabolicInfinitesimal A) : ∃ c a v S, IsInfinitesimallySymplectic a ∧ A = toSubmodule2 c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, k1_2, -, k2⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, k1_2, k2⟩

def toValueContext2 (m1 : LieBlockAlgebraStatement) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, IsParabolicInfinitesimal A) : HermitianLieData (SymplecticIndex (g + r)) (SymplecticIndex g) (Fin r) where
  el := blockElementLinear g r ℂ
  scaledBoxBudget := altBilinear g r ℂ
  sp := symplecticLieSubmodule g
  h := MixedShimura2.degreeBlock 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (blockElementLinear g r ℂ)).symm)).2
  monoElt c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := toSubmodule_map (starRingEnd ℂ) c a b S
  ad_mem a h a' h' := by
    have k : IsInfinitesimallySymplectic a := h
    have k' : IsInfinitesimallySymplectic a' := h'
    show IsInfinitesimallySymplectic (a * a' - a' * a)
    simp only [IsInfinitesimallySymplectic, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : MixedShimura2.degreeBlock 𝔥 ≤ ((symplecticLieSubmodule g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (blockElementLinear g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := exists_block_form_of_parabolic m1 (hp B b)
        exact ⟨(_, _, _, _), map_preserves (Rat.castHom ℂ) k, (toSubmodule_map (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := ad_mem_degreeBlock 𝔥
  hc := span_le_conj_span 𝔥

theorem local_rules_mul {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : local_rules (A * B) = local_rules A * local_rules B :=
  Matrix.map_mul (f := ofRealHom)

theorem complex_structure_eigen_relations (hLiftMem9 : ComplexStructureEquivariance) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T ∧ periodGraphQuotient T * inducedMap T = -I • periodGraphQuotient T ∧ inducedMap T * inducedMap T = -1 := by
  obtain ⟨d, k, -⟩ := hLiftMem9 g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : CoordinateFamily (g + r), fromCols (0 : CoordinateFamily (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) =
        -I • fromCols (0 : CoordinateFamily (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : periodGraphQuotient T * periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = -I • (periodGraphQuotient T * periodBasisMatrix T) := by
      rw [periodBasisMatrix, mul_fromCols, quotient_mul_inclusion_eq_zero2]
      exact z _
    rw [inducedMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [inducedMap]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (periodBasisMatrix T * D) * u' * (D * (periodBasisMatrix T)⁻¹) + periodBasisMatrix T * this * (periodBasisMatrix T)⁻¹ - u

theorem exists_structure_data (l1 : coefficientNorm2) (m1 : LieBlockAlgebraStatement) (hLiftMem9 : ComplexStructureEquivariance) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, IsParabolicInfinitesimal A) {T : CoordinateFamily (g + r)}
    (h : T ∈ siegelBlockMatrices g r) : ∃ x y, (toValueContext2 m1 𝔥 hp).ComplexStructureData (inducedMap T) (local_rules (hcLe2 (tau2 T))) x y := by
  obtain ⟨k1_2, k2, -⟩ := (l1 g).1 (tau2 T) h.2
  have sq : local_rules (hcLe2 (tau2 T)) * local_rules (hcLe2 (tau2 T)) = -1 := by
    rw [← local_rules_mul, k1_2]
    ext i j
    simp [local_rules, one_apply, apply_ite]
  refine ⟨_, _, (hLiftMem9 g r T h).2.2.1, (complex_structure_eigen_relations hLiftMem9 h).2.2, sq, by ext; simp [conjMatrix, local_rules], map_preserves ofRealHom k2, ?_⟩
  rw [local_rules_mul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • local_rules (lowerUnit T)

def topLeftLinear (g r : ℕ) (R : Type) [Field R] : MatrixFamily (g + r) R →ₗ[R] MatrixFamily g R where
  toFun := castBlock
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem admissible_iff_index_le (l1 : coefficientNorm2) (exists_singleton_norm_lower_bound : hCoordBounds) (blockLieInput : BlockLieProducts) (m1 : LieBlockAlgebraStatement) (hLiftMem9 : ComplexStructureEquivariance) (hExtInput : WeaklySpecialLatticeStatement) (𝔥 : Lie (g + r)) (T₀ : CoordinateFamily (g + r))
    (h₀ : MixedShimura2.IsAdmissibleExtension 𝔥 T₀) (T : CoordinateFamily (g + r)) (hT : T ∈ siegelBlockMatrices g r) :
    MixedShimura2.IsAdmissibleExtension 𝔥 T ↔ exists_lift_embedding (MixedShimura2.degreeBlock 𝔥) T ≤ exists_lift_embedding (MixedShimura2.degreeBlock 𝔥) T₀ ∧ periodGraphPairRank (MixedShimura2.degreeBlock 𝔥) T ≤ periodGraphPairRank (MixedShimura2.degreeBlock 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := exists_structure_data l1 m1 hLiftMem9 𝔥 hp a1
  obtain ⟨x, y, P⟩ := exists_structure_data l1 m1 hLiftMem9 𝔥 hp hT
  have hRankDecomp : ∀ T ∈ siegelBlockMatrices g r, exists_lift_embedding (MixedShimura2.degreeBlock 𝔥) T + finrank ℂ ((toValueContext2 m1 𝔥 hp).eigenSubmodule (inducedMap T)) = finrank ℂ (MixedShimura2.degreeBlock 𝔥) ∧
      periodGraphPairRank (MixedShimura2.degreeBlock 𝔥) T + finrank ℂ ((toValueContext2 m1 𝔥 hp).AdjointPairs (inducedMap T)) = finrank ℂ (MixedShimura2.degreeBlock 𝔥) := fun T h => by
    obtain ⟨hFirstPremise, hSecondPremise, hThirdPremise⟩ := complex_structure_eigen_relations hLiftMem9 h
    obtain ⟨c1, c2⟩ := kernels_eq_eigen_kernels T _ hFirstPremise hSecondPremise hThirdPremise
    rw [tagIndex_eq_finrank_map, pairIndex_eq_finrank_map, HermitianLieData.eigenSubmodule, HermitianLieData.AdjointPairs, ← c1, ← c2]
    exact ⟨finrank_map_add_ker3 _ _, finrank_map_add_ker3 _ _⟩
  obtain ⟨r1, r2⟩ := hRankDecomp T hT
  obtain ⟨hFirstConsequence, hSecondConsequence⟩ := hRankDecomp T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((hExtInput g r 𝔥 T₀ ⟨a1, hp, fun A a => ad_mem_degreeBlock 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [mixed_dim_eq_kernel_add_projected, mixed_dim_eq_kernel_add_projected] at e
    have := (P₀.composeLeft P h.2.2).1
    omega
  have hf := (P.composeLeft P₀ a3).2 (by omega)
  have hProjectionEq : ∀ (R : Type) [Field R] (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) S, castBlock (toSubmodule2 c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (topLeftLinear g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := exists_block_form_of_parabolic m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := exists_block_form_of_parabolic m1 (hp B b)
        show castBlock (_ * _ - _ * _) = castBlock _ * castBlock _ - castBlock _ * castBlock _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', hProjectionEq, hProjectionEq, hProjectionEq] }
  have hDegreeBlockEqMap : Siegel2.degreeBlock 𝔨 = (MixedShimura2.degreeBlock 𝔥).map (topLeftLinear g r ℂ) := by
    rw [MixedShimura2.degreeBlock, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (topLeftLinear g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ project2 𝔨 ↔ local_rules Y ∈ (MixedShimura2.degreeBlock 𝔥).map (topLeftLinear g r ℂ) := fun Y => by
    have := ((exists_singleton_norm_lower_bound g).2.2 𝔨).1 Y 0
    rw [show Siegel2.toC (0 : MatrixFamily g ℝ) = 0 by ext; simp [Siegel2.toC], smul_zero, add_zero, hDegreeBlockEqMap] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have hKProperty : IsSymplecticLieSubalgebra 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := exists_block_form_of_parabolic m1 (hp A a)
    show IsInfinitesimallySymplectic (castBlock (toSubmodule2 c a' v S))
    rw [hProjectionEq]
    exact k
  have hKAtBase : Siegel2.IsAdmissibleExtension 𝔨 (tau2 T₀) := ⟨a1.2, hKProperty, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact hProjectionEq ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, hKCondition, -⟩ := (blockLieInput g _).2.1 𝔨 hKAtBase
  have hImageCondition := (hKCondition _).1 ((n1 (tau2 T)).2 ⟨hT.2, hKProperty, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (toValueContext2 m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = local_rules (toR A) := (hProjectionEq ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (hProjectionEq ℂ _ _ _ _).trans ?_⟩
    rw [e', ad_apply2, ← local_rules_mul, ← local_rules_mul]
    ext
    simp [local_rules]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 hImageCondition.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (toValueContext2 m1 𝔥 hp).par B b
  have e' : a' = local_rules (hcLe2 (tau2 T)) := (hProjectionEq ℂ c a' v S).symm.trans e
  have w := add_mem b ((toValueContext2 m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((toValueContext2 m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, HermitianLieData.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.mem_hom_iff_intertwines hf (b := v + ((1 + c * I) / 2) • (x₀ - conjMatrix x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - conjMatrix y₀)) ?_
  refine Eq.mp (congrArg (fun p => (toValueContext2 m1 𝔥 hp).el p ∈ (toValueContext2 m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end MixedShimura2.scaleFactor5
