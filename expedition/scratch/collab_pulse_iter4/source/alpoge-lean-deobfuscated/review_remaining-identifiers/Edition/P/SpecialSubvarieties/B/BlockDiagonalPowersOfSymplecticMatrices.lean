/- Reading edition
Builds iterated block-diagonal algebra maps from tuples of matrices into larger matrices,
then proves they are injective, compatible with ring maps and corner extraction, and that
infinitesimal symplecticity holds exactly componentwise.
-/

import P.SpecialSubvarieties.D.DimensionBoundsForDiagonalProducts
import P.MixedShimura.P.ProductsStayInSiegelDomain

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.B
open Matrix Module Complex MixedShimura2 MixedShimura2.BlockLieProducts MixedShimura2.LT.BlockSum
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex IsInfinitesimallySymplectic Lie hcLe2)
open MixedShimura2.periodMatrix3 (shiftedVertexProduct iterProduct_mem_domain)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def blockSumAlgHom (g₁ r₁ g r : ℕ) : (MatrixFamily (g₁ + r₁) R × MatrixFamily (g + r) R) →ₐ[R] MatrixFamily ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => left_auxiliary_condition_proof p.1 p.2, fun _ _ => (blockSum_add_blockSum ..).symm⟩, fun _ _ => (smul_blockSum ..).symm⟩ blockSum_one_one fun _ _ => (symplecticBlockSum_mul ..).symm
theorem subsingleton_eq (A B : MatrixFamily 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def toZeroMatrix (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] MatrixFamily 0 R := AlgHom.ofLinearMap 0 (subsingleton_eq R _ _) fun _ _ => subsingleton_eq R _ _
def intStep {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def blockSumEmbedding : (j : ℕ) → (Fin j → MatrixFamily (g + r) R) →ₐ[R] MatrixFamily (g * j + r * j) R
  | 0 => toZeroMatrix R _
  | j + 1 => (blockSumAlgHom R (g * j) (r * j) g r).comp (intStep R (blockSumEmbedding j))
def blockDiagEmbedding : (j : ℕ) → (Fin j → MatrixFamily g R) →ₐ[R] MatrixFamily (g * j) R
  | 0 => toZeroMatrix R _
  | j + 1 => (blockSumAlgHom R (g * j) 0 g 0).comp (intStep R (blockDiagEmbedding j))
variable {R}
theorem funext_of_init_eq_last_eq {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem blockPow_injective : ∀ j, Function.Injective (blockSumEmbedding (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := blockSum_injective (g₁ := g * j) (r₁ := r * j) h; funext_of_init_eq_last_eq (blockPow_injective j this.1) this.2
theorem squareBlockPow_injective : ∀ j, Function.Injective (blockDiagEmbedding (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := blockSum_injective (g₁ := g * j) (r₁ := 0) (r := 0) h; funext_of_init_eq_last_eq (squareBlockPow_injective j this.1) this.2
theorem symplectic_components_of_blockPow : ∀ j (A : Fin j → MatrixFamily (g + r) R), IsInfinitesimallySymplectic (blockSumEmbedding R j A) → ∀ i, IsInfinitesimallySymplectic (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (blockSum_form_condition_iff (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨symplectic_components_of_blockPow j (Fin.init A) this.1, this.2⟩
theorem squareBlockPow_symplectic_of_components : ∀ j (A : Fin j → MatrixFamily g R), (∀ i, IsInfinitesimallySymplectic (A i)) → IsInfinitesimallySymplectic (blockDiagEmbedding R j A)
  | 0, _, _ => subsingleton_eq R _ _
  | j + 1, A, h => (blockSum_form_condition_iff (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨squareBlockPow_symplectic_of_components j (Fin.init A) fun _ => h _, h _⟩
theorem components_fix_low_of_blockPow (c : R) : ∀ j (A : Fin j → MatrixFamily (g + r) R), (∀ k, blockSumEmbedding R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (blockSum_low_action_iff (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨components_fix_low_of_blockPow c j (Fin.init A) this.1, this.2⟩
theorem map_left_auxiliary (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) : castBlock (left_auxiliary_condition_proof A B) = left_auxiliary_condition_proof (r₁ := 0) (r := 0) (castBlock A) (castBlock B) :=
  matrix_ext_of_reindexed_entries (r₁ := 0) (r := 0) fun u v => by
    have hSumCastAdd : ∀ u : SymplecticIndex g₁ ⊕ SymplecticIndex g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (symplecticSumEquiv g₁ 0 g 0 u) =
        symplecticSumEquiv g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((sumEquiv_inl_inl _).trans (congrArg Sum.inl (boxComm_inl_castAdd (r₁ := 0) a)))).trans ((sumEquiv_inl_inl _).trans (congrArg Sum.inl (boxComm_inl_castAdd a))).symm,
        (congrArg _ ((sumEquiv_inl_inr _).trans (congrArg Sum.inr (boxComm_inl_castAdd (r₁ := 0) a)))).trans ((sumEquiv_inl_inr _).trans (congrArg Sum.inr (boxComm_inl_castAdd a))).symm,
        (congrArg _ ((sumEquiv_inr_inl _).trans (congrArg Sum.inl (boxComm_inr_castAdd (r := 0) a)))).trans ((sumEquiv_inr_inl _).trans (congrArg Sum.inl (boxComm_inr_castAdd a))).symm,
        (congrArg _ ((sumEquiv_inr_inr _).trans (congrArg Sum.inr (boxComm_inr_castAdd (r := 0) a)))).trans ((sumEquiv_inr_inr _).trans (congrArg Sum.inr (boxComm_inr_castAdd a))).symm]
    refine ((congrArg₂ (left_auxiliary_condition_proof A B) (hSumCastAdd u) (hSumCastAdd v)).trans ((symplecticBlockSum_apply_equiv ..).trans ?_)).trans (symplecticBlockSum_apply_equiv ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem topLeft_blockPow_eq : ∀ j (A : Fin j → MatrixFamily (g + r) R), castBlock (blockSumEmbedding R j A) = blockDiagEmbedding R j fun i => castBlock (A i)
  | 0, _ => subsingleton_eq R _ _
  | j + 1, A => (map_left_auxiliary (blockSumEmbedding R j (Fin.init A)) _).trans (congrArg (left_auxiliary_condition_proof (r₁ := 0) (r := 0) · _) (topLeft_blockPow_eq j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem blockPow_map : ∀ j (A : Fin j → MatrixFamily (g + r) R), (blockSumEmbedding R j A).map f = blockSumEmbedding S j fun i => (A i).map f
  | 0, _ => subsingleton_eq S _ _
  | j + 1, A => (symplecticBlockSum_map f h (blockSumEmbedding R j (Fin.init A)) _).trans (congrArg (left_auxiliary_condition_proof · _) (blockPow_map j _))
theorem squareBlockPow_map : ∀ j (A : Fin j → MatrixFamily g R), (blockDiagEmbedding R j A).map f = blockDiagEmbedding S j fun i => (A i).map f
  | 0, _ => subsingleton_eq S _ _
  | j + 1, A => (symplecticBlockSum_map (r₁ := 0) (r := 0) f h (blockDiagEmbedding R j (Fin.init A)) _).trans (congrArg (left_auxiliary_condition_proof (r₁ := 0) (r := 0) · _) (squareBlockPow_map j _))
end
theorem blockPow_ratCast (A : Fin j → MatrixFamily (g + r) ℚ) : toC (blockSumEmbedding ℚ j A) = blockSumEmbedding ℂ j fun i => toC (A i) := blockPow_map Rat.cast_zero j A
theorem shiftedVertexProduct_injective : ∀ j, Function.Injective (shiftedVertexProduct (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (blockIndexEquiv (g * j) (r * j) g r) _).injective h)
    funext_of_init_eq_last_eq (shiftedVertexProduct_injective j this.1) this.2.2.2
theorem mem_of_shiftedProduct_mem : ∀ j (T : Fin j → CoordinateFamily (g + r)), shiftedVertexProduct j T ∈ siegelBlockMatrices (g * j) (r * j) → ∀ i, T i ∈ siegelBlockMatrices g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (siegelBlockSum_mem_mixed_iff (shiftedVertexProduct j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨mem_of_shiftedProduct_mem j _ this.1, this.2⟩
theorem commutator_pi_single {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem span_bot_eq_partner2 (T : CoordinateFamily (g + r)) : specialHull ⊥ T = MixedShimura2.partner T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem commutator_mem_of_compatible {𝔩 : Lie (g + r)} {T : CoordinateFamily (g + r)} (o : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) : ∀ Z ∈ degreeBlock 𝔩, inducedMap T * Z - Z * inducedMap T ∈ degreeBlock 𝔩 :=
  show degreeBlock 𝔩 ≤ (degreeBlock 𝔩).comap (scaleFactor5.ad (inducedMap T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : MixedShimura3.OptimalSubvarietyInputs)
include a
theorem graph_vertexProduct_eq_blockPow : ∀ j (T : Fin j → CoordinateFamily (g + r)), (∀ i, T i ∈ siegelBlockMatrices g r) → inducedMap (shiftedVertexProduct j T) = blockSumEmbedding ℂ j fun i => inducedMap (T i)
  | 0, _, _ => subsingleton_eq ℂ _ _
  | j + 1, T, h => (complexStructure_siegelBlockSum a.l.hMFourth (shiftedVertexProduct j (Fin.init T)) _ (iterProduct_mem_domain (j + 1) T h)).trans (congrArg (left_auxiliary_condition_proof · _) (graph_vertexProduct_eq_blockPow j _ fun _ => h _))
theorem exists_shiftedProduct_eq : ∀ j, ∀ Z ∈ siegelBlockMatrices (g * j) (r * j), ∀ A, inducedMap Z = blockSumEmbedding ℂ j A → ∃ T, shiftedVertexProduct j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := matrixBlock (g₁ := g * j) (r₁ := r * j) a.l.hMFourth m h
    obtain ⟨T', rfl⟩ := exists_shiftedProduct_eq j s ((siegelBlockSum_mem_mixed_iff s T).1 m).1 _ (blockSum_injective ((complexStructure_siegelBlockSum a.l.hMFourth s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ reindexedBlockDiagonal (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem exists_admissible_extension_criterion : ∃ 𝔨, ∀ Z, MixedShimura2.IsAdmissibleExtension 𝔨 Z ↔ Z ∈ siegelBlockMatrices (g * j) (r * j) ∧ ∃ T, shiftedVertexProduct j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.hMatrixInput (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (blockSumEmbedding ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (blockSumEmbedding ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (blockPow_ratCast A).symm⟩) o.2.2
    exact ⟨o.1, exists_shiftedProduct_eq a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, mem_rationalSpan_iff_forall_functional.2 fun f => ⟨mem_rationalSpan_iff_forall_functional.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (graph_vertexProduct_eq_blockPow a j T (mem_of_shiftedProduct_mem j T m))).trans (blockPow_map f.map_zero j _)).symm⟩⟩
variable {T : Fin j → CoordinateFamily (g + r)}
theorem eval2 {𝔩 : Lie (g * j + r * j)} (o : MixedShimura2.TorsionMatrixCompatibility 𝔩 (shiftedVertexProduct j T)) (i : Fin j) :
    ∃ 𝔨, MixedShimura2.TorsionMatrixCompatibility 𝔨 (T i) ∧ ∀ A, A ∈ degreeBlock 𝔨 ↔ blockSumEmbedding ℂ j (Pi.single i A) ∈ degreeBlock 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((blockSumEmbedding ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => MatrixFamily (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := blockSumEmbedding ℚ j (Pi.single i A)) (y := blockSumEmbedding ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, commutator_pi_single, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ degreeBlock 𝔨 ↔ blockSumEmbedding ℂ j (Pi.single i A) ∈ degreeBlock 𝔩 := fun A => by
    rw [mem_rationalSpan_iff_forall_functional, mem_rationalSpan_iff_forall_functional]
    refine forall_congr' fun f => ?_
    rw [blockPow_map f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : MatrixFamily (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := mem_of_shiftedProduct_mem j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (blockSumEmbedding ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using symplectic_components_of_blockPow j _ s i, c, by simpa only [Pi.single_eq_same] using components_fix_low_of_blockPow c j _ t i⟩
  · have := commutator_mem_of_compatible o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [graph_vertexProduct_eq_blockPow a j T m, ← map_mul, ← map_mul, ← map_sub, commutator_pi_single] at this
theorem conj_mem_degreeBlock2 {𝔩 : Lie (g + r)} {T : CoordinateFamily (g + r)} (o : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) {Z} (z : Z ∈ degreeBlock 𝔩) : (1 + I • inducedMap T) * Z * (1 - I • inducedMap T) ∈ degreeBlock 𝔩 := by
  obtain ⟨-, -, a3⟩ := scaleFactor5.complex_structure_eigen_relations a.l.hMFourth o.1
  have := sub_mem ((degreeBlock 𝔩).smul_mem I (commutator_mem_of_compatible o Z z)) ((degreeBlock 𝔩).smul_mem (2 : ℂ)⁻¹ (commutator_mem_of_compatible o _ (commutator_mem_of_compatible o Z z)))
  generalize inducedMap T = K at a3 this
  have hKMulKMul : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, hKMulKMul, mul_neg]
  module
open MixedShimura3.L (blockKernel mem_block_kernel_iff block_kernel_compatible lie_inf_compatible) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, MixedShimura2.TorsionMatrixCompatibility 𝔩 (T i)) (d : ∀ i k, inducedMap (T i) - inducedMap (T k) ∈ degreeBlock 𝔩) :
    MixedShimura2.hFinMod (MixedShimura2.partner (shiftedVertexProduct j T) ⊓ blockKernel _ _) (shiftedVertexProduct j T) ≤ (g + r) ^ 2 + ∑ i, MixedShimura2.hFinMod (𝔩 ⊓ MixedShimura2.partner (T i) ⊓ blockKernel g r) (T i) := by
  have m := iterProduct_mem_domain j T fun i => (o i).1
  have G := graph_vertexProduct_eq_blockPow a j T fun i => (o i).1
  have b := fun i => (a.l.hMatrixInput g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (diagonalCongruenceSubmodule (fun i => (MixedShimura2.partner (T i)).toSubmodule) 𝔩.toSubmodule).map (blockSumEmbedding ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(MixedShimura2.partner (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have hPartnerLeQ : MixedShimura2.partner (shiftedVertexProduct j T) ≤ 𝔮 := sInf_le (mem_rationalSpan_iff_forall_functional.2 fun f => ⟨fun i => (inducedMap (T i)).map f, fun i => ⟨mem_rationalSpan_iff_forall_functional.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ mem_rationalSpan_iff_forall_functional.1 (d i k) f⟩, by rw [G, blockPow_map f.map_zero]; rfl⟩)
  have hDegreeBlockLeMap : degreeBlock (MixedShimura2.partner (shiftedVertexProduct j T) ⊓ blockKernel _ _) ≤ (diagonalCongruenceSubmodule (fun i => degreeBlock (MixedShimura2.partner (T i) ⊓ blockKernel g r)) (degreeBlock 𝔩)).map (blockSumEmbedding ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := hPartnerLeQ u
      have z := squareBlockPow_injective j (((topLeft_blockPow_eq j A).symm.trans ((mem_block_kernel_iff a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (mem_block_kernel_iff a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (blockPow_ratCast A).symm⟩)
  have N := lie_inf_compatible a ((((a.l.hMatrixInput _ _).2.2 _ m).1).left_combined_of_linear_input a.l) (block_kernel_compatible a m)
  have p := fun i => proj (scaleFactor5.complex_structure_eigen_relations a.l.hMFourth (o i).1).1 (scaleFactor5.complex_structure_eigen_relations a.l.hMFourth (o i).1).2.1
  have P : ∀ A, (1 + I • inducedMap (shiftedVertexProduct j T)) * blockSumEmbedding ℂ j A * (1 - I • inducedMap (shiftedVertexProduct j T)) =
      blockSumEmbedding ℂ j fun i => (1 + I • inducedMap (T i)) * A i * (1 - I • inducedMap (T i)) := fun A => by
    rw [G, ← map_one (blockSumEmbedding ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have hFourNeZero : (4 : ℂ) ≠ 0 := by norm_num
  have := finrank_map_le_of_coord_kernels ((degreeBlock (MixedShimura2.partner (shiftedVertexProduct j T) ⊓ blockKernel _ _)).comap (blockSumEmbedding ℂ j).toLinearMap) (ev (shiftedVertexProduct j T) ∘ₗ (blockSumEmbedding ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => lieTangentSubspace (𝔩 ⊓ MixedShimura2.partner (T i) ⊓ blockKernel g r) (T i)) (fun A u => by
      have := (proj (scaleFactor5.complex_structure_eigen_relations a.l.hMFourth m).1 (scaleFactor5.complex_structure_eigen_relations a.l.hMFourth m).2.1 (blockSumEmbedding ℂ j A)).1
      rw [P, show (fun i => (1 + I • inducedMap (T i)) * A i * (1 - I • inducedMap (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left hFourNeZero) fun k A u z i => by
      obtain ⟨B, v, e⟩ := hDegreeBlockLeMap (conj_mem_degreeBlock2 a N u)
      obtain rfl := blockPow_injective j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [tangentSpace_eq_map_ev]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (mem_rationalSpan_iff_forall_functional.2 fun f => ⟨⟨mem_rationalSpan_iff_forall_functional.1 w f, (mem_rationalSpan_iff_forall_functional.1 (v i).1 f).1⟩, (mem_rationalSpan_iff_forall_functional.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ hFourNeZero]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (hDegreeBlockLeMap.trans LinearMap.map_le_range), ← tangentSpace_eq_map_ev, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem branch_witness_shiftedProduct (m : ∀ i, T i ∈ siegelBlockMatrices g r) : hcLe2 (tau2 (shiftedVertexProduct j T)) = blockDiagEmbedding ℝ j fun i => hcLe2 (tau2 (T i)) := by
  have e : ∀ g r, ∀ T ∈ siegelBlockMatrices g r, castBlock (inducedMap T) = (hcLe2 (tau2 T)).map ofReal := fun g r T h => by
    rw [(a.l.hMFourth g r T h).2.2.1]
    exact ((a.l.hML2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (iterProduct_mem_domain j T m), graph_vertexProduct_eq_blockPow a j T m, topLeft_blockPow_eq, squareBlockPow_map ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end ShimuraComponentBounds.B
