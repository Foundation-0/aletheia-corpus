/- Reading edition
Defines rational matrices with bounded integer entries and proves stability under sums,
products, transposes and block constructions, alongside transport of strict hull
candidates under conjugation.
-/

import P.MixedShimura.B.BlockDiagonalHullsAndParabolics
import P.MixedShimura.E.EffectiveSymplecticProductReduction
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mem_complexification_of_projection_bracket {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, IsParabolicInfinitesimal A) {w : MatrixFamily (g + r) ℚ} (hw : w ∈ 𝔥) (hWidthBound : IsSymplecticLieWithLowScalar (-1) w)
    (hMNonneg24 : castBlock w = 0) {y : MatrixFamily (g + r) ℂ} (hSpan31 : IsSymplecticLieWithLowScalar 0 y) (y2 : castBlock y ∈ baseChangeSubmodule ℂ (𝔥.toSubmodule.map (projectionLinearMap ℚ)))
    (k : y * cast2 ℂ w - cast2 ℂ w * y ∈ MixedShimura2.degreeBlock 𝔥) : y ∈ MixedShimura2.degreeBlock 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (MixedShimura2.degreeBlock 𝔥).map (projectionLinearMap ℂ) :=
    span_induction_cast LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, rat_cast_mem_complexification hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := exists_lowEigen_of_complex_span hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (rat_cast_mem_complexification hw))
  have := mem_complexification_of_zero_projection hw hWidthBound hMNonneg24 (y := y - (A' + e • cast2 ℂ w)) (by simpa using hSpan31.sub2 (he.add ((hWidthBound.cast2 (K := ℂ)).smul e)))
    (by rw [restrict_sub, restrict_add, restrict_smul2, show castBlock A' = castBlock y from a2, show castBlock (cast2 ℂ w) = cast2 ℂ (castBlock w) from rfl, hMNonneg24,
      cast_zero7, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (commutator_mem_complexification2 (fun _ a _ b => commutator_mem a b) _ a3 _ (rat_cast_mem_complexification hw)) using 1
      generalize A' + e • cast2 ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def Frame2.frameLinearMap (F : Frame2) (g r : ℕ) : MatrixFamily g ℚ × MixedShimura2.IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ :=
  ⟨⟨fun p => toSubmodule2 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.blockMatrix_add_smul 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 = 0 := by simpa using (F.blockMatrix_add_smul (-1) 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 0 0).symm
      simpa [z0] using (F.blockMatrix_add_smul t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem Frame2.mk_iff (F : Frame2) {𝔨 : Lie g} {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {L} (hGen17 : IsSplitGadget 𝔨 B L) (A) :
    A ∈ MixedShimura2.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ hGen17).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem split_orbit_inclusion (F : Frame2) (locUnif : LocalUniformization) : PointedDifferentialAlgebra.SplitOrbitInclusion := fun g r T 𝔨 B L hGen17 hBlock hL hB hw T' hT' => by
  have h := hBlock.1
  have pm := (F.partner_admissible h).2.1
  obtain ⟨w, hwSpec, hWidthBound, hMNonneg24, v, e⟩ := F.exists_central_lowEigen_element h
  have hCommutatorMem : ∀ A ∈ MixedShimura2.mk false 𝔨 B L, A * w - w * A ∈ MixedShimura2.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (mem_normalizer_iff3.1 ((F.compatible_iff_partner_le_normalizer h hBlock.2.1).1 hBlock hwSpec) A hA)
  let K := (MixedShimura2.partner T).toSubmodule.comap (F.frameLinearMap g r)
  have hExistsLift : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := lieOfPredicate (fun A => A ∈ symplecticLowScalarLie g r ∧ ∃ m ∈ MixedShimura2.partner T, A - m ∈ modular_uniform_below_budget g (symmetricSpan r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨commutator_mem a a', _, commutator_mem b b', by
        convert sub_mem (F.commutator_mem_unipotent_hull (block_condition_iff_decomposition.2 a) c') (F.commutator_mem_unipotent_hull (pm m' b') c) using 1
        noncomm_ring⟩
    have : specialHull (symmetricSpan r) T ≤ D := sup_le (fun A hA => ⟨block_condition_iff_decomposition.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨block_condition_iff_decomposition.1 ((F.generated_lie_admissible h symmetricSpan_isSymm).2.1 A ((le_sup_right : modular_uniform_below_budget g _ ≤ specialHull _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, hMem⟩ := this (hB b hb)
    obtain ⟨S, -, hSMem⟩ := ((F.m1 g r).2.2.1 _ _).1 hMem
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : MatrixFamily g ℚ × MixedShimura2.IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change toSubmodule2 0 0 b 0 - toSubmodule2 0 0 0 S ∈ _
    rwa [← hSMem, sub_sub_cancel]
  have hLMem : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := hExistsLift b hb
      obtain ⟨S', s'⟩ := hExistsLift b' hb'
      have : toSubmodule2 0 0 b S * toSubmodule2 0 0 b' S' - toSubmodule2 0 0 b' S' * toSubmodule2 0 0 b S ∈ MixedShimura2.partner T := commutator_mem s s'
      rw [F.frame_commutator _ _ _ _ _ _ infinitesimal_symplectic_zero infinitesimal_symplectic_zero] at this
      change toSubmodule2 0 0 0 (scaledBoxBudget b b') ∈ MixedShimura2.partner T
      simpa using this) (hL hS)
  have hBMem : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := hExistsLift b hb
    have s2 : (0, b, scaledBoxBudget b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ MixedShimura2.partner T) (e b S)).mp (commutator_mem s hwSpec)
    obtain ⟨_, -, _, -, S', hSPrimeMem, hSPrimeSpec⟩ := (F.mk_iff hGen17 _).1 (hCommutatorMem _ ((F.mk_iff hGen17 _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at hSPrimeSpec
    convert add_mem (sub_mem (add_mem s s) s2) (hLMem _ hSPrimeMem) using 1
    rw [← (F.frame_components_eq_of_eq hSPrimeSpec).2.2]; simp [two_smul]
  have hDiffEq : castBlock (inducedMap T' - inducedMap T) = local_rules (hcLe2 (tau2 T') - hcLe2 (tau2 T)) := by rw [restrict_sub, real_cast_sub, F.restrict_complexStructure h, F.restrict_complexStructure hT'.1]
  refine ⟨hT'.1, mem_complexification_of_projection_bracket pm hwSpec hWidthBound hMNonneg24 (by simpa using (F.complexStructure_lowEigen hT'.1).sub2 (F.complexStructure_lowEigen h)) ?_
    (span_induction_cast (U := (MixedShimura2.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (cast2 ℂ w) - LinearMap.mulLeft ℂ (cast2 ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := lieOfPredicate (· ∈ (MixedShimura2.partner T).toSubmodule.map (projectionLinearMap ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := block_condition_iff_decomposition.1 (pm A a)
        obtain ⟨_, p'⟩ := block_condition_iff_decomposition.1 (pm A' a')
        exact ⟨_, commutator_mem a a', (restrict_sub _ _).trans (by rw [restrict_mul_of_lowEigen p p', restrict_mul_of_lowEigen p' p]; rfl)⟩)
    have : Siegel2.partner (tau2 T) ≤ I := ((locUnif g).2.2.2.2 _ h.2).2 I ((real_cast_mem_complex_span_iff (U := I.toSubmodule)).1
      (F.restrict_complexStructure h ▸ mem_base_change_iff_forall_linear_map.2 fun l => ⟨_, mem_complexification_iff_forall_linear_map.1 (F.partner_admissible h).2.2 l, rfl⟩))
    rw [hDiffEq]
    refine (real_cast_mem_complex_span_iff (U := I.toSubmodule)).2 (lie_image_span_mono this (hw ⟨hT'.1.2, restrict_mem_realSpan (complexification_mono (liePrime := projectionPreimageLie r 𝔨) (fun A hA =>
      ⟨block_condition_iff_decomposition.1 (hBlock.2.1 A hA), ?_⟩) hT'.2) hDiffEq⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff hGen17 _).1 hA
    rwa [F.projection_frame]
  · change cast2 ℂ A * cast2 ℂ w - cast2 ℂ w * cast2 ℂ A ∈ _
    rw [← cast_mul5, ← cast_mul5, ← cast_sub2]
    obtain ⟨_, p⟩ := block_condition_iff_decomposition.1 (hBlock.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff hGen17 _).1 (hCommutatorMem A hA)
    have := congrArg castBlock s
    rw [F.projection_frame, restrict_sub, restrict_mul_of_lowEigen p hWidthBound, restrict_mul_of_lowEigen hWidthBound p, hMNonneg24, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (hBMem b hb) (hLMem S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact rat_cast_mem_complexification k

def IsStrictHullCandidate (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : CoordinateFamily (g + r)) : Prop := MixedShimura2.TorsionMatrixCompatibility 𝔫 T ∧ MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T ∧
  ¬ MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T
theorem Frame2.strictHullCandidate_transport (F : Frame2) {𝔲 : Sub r} {α : MatrixFamily (g + r) ℚ} (p : IsLowFixingSymplectic α) {𝔫 nPrime : Lie (g + r)} (c : Siegel2.HasBoundedDuplicationModel α 𝔫 nPrime) {T}
    (h : IsStrictHullCandidate 𝔲 𝔫 T) : IsStrictHullCandidate 𝔲 nPrime (rationalSymplecticAction α T) := by
  obtain ⟨a1, a2, a3, hSpec⟩ := F.auxInput6 g r α p
  have m := h.1.1
  refine ⟨((hSpec _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((hSpec _ _ c).2.2 T m).2.2.1, ← ((hSpec _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((hSpec _ _ c).2.2 T m).2.2.1, ← ((hSpec _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ siegelBlockMatrices g r, rationalSymplecticAction α⁻¹ (rationalSymplecticAction α z) = z := fun z hz => by
      rw [← ((F.hPullData g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.routing_lower_bound _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem exists_conj_lie {G : ℕ} {α : MatrixFamily G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, Siegel2.HasBoundedDuplicationModel α a b :=
  ⟨lieOfPredicate (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert commutator_mem h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def HasBoundedIntegralEntries (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem HasBoundedIntegralEntries.up {A : Matrix m n ℚ} (h : HasBoundedIntegralEntries a A) (k : a ≤ b) : HasBoundedIntegralEntries b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem HasBoundedIntegralEntries.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : HasBoundedIntegralEntries (P ^ a) A)
    (k : HasBoundedIntegralEntries (P ^ b) B) : HasBoundedIntegralEntries (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, b1, rfl⟩ := k
  refine ⟨A * B, int_matrix_bound_iff.1 (bound_mono8 (coeff_degree_bound_mul (int_matrix_bound_iff.2 a1) (int_matrix_bound_iff.2 b1)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem HasBoundedIntegralEntries.sub2 {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : HasBoundedIntegralEntries (P ^ a) A) (k : HasBoundedIntegralEntries (P ^ a) B) : HasBoundedIntegralEntries (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, b1, rfl⟩ := k
  refine ⟨A - B, int_matrix_bound_iff.1 (bound_mono8 (isLinearApproach_sub (int_matrix_bound_iff.2 a1) (int_matrix_bound_iff.2 b1)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem HasBoundedIntegralEntries.neg2 {A : Matrix m n ℚ} (h : HasBoundedIntegralEntries a A) : HasBoundedIntegralEntries a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem HasBoundedIntegralEntries.translateWitt {A : Matrix m n ℚ} (h : HasBoundedIntegralEntries a A) : HasBoundedIntegralEntries a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem HasBoundedIntegralEntries.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : HasBoundedIntegralEntries (P ^ a) A) : HasBoundedIntegralEntries (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem bounded_integral_entries_zero : HasBoundedIntegralEntries a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem bounded_integral_entries_symplectic_form : HasBoundedIntegralEntries (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem HasBoundedIntegralEntries.scaledBoxBudget {p q : MixedShimura2.IsPowerProductForm g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (SymplecticIndex g) ≤ P) (h : HasBoundedIntegralEntries (P ^ a) p) (k : HasBoundedIntegralEntries (P ^ a) q) :
    HasBoundedIntegralEntries (P ^ (a + 0 + 1 + a + 1 + 1)) (scaledBoxBudget p q) := ((k.translateWitt.mul hn bounded_integral_entries_symplectic_form).mul hn h).sub2 hP ((h.translateWitt.mul hn bounded_integral_entries_symplectic_form).mul hn k)
theorem HasBoundedIntegralEntries.toSubmodule2 {x : MatrixFamily g ℚ} {v : MixedShimura2.IsPowerProductForm g r ℚ} {S : ReducedFourVertexData r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (SymplecticIndex g) ≤ P) (h1 : HasBoundedIntegralEntries (P ^ a) x)
    (h2 : HasBoundedIntegralEntries (P ^ a) v) (h3 : HasBoundedIntegralEntries (P ^ a) S) : HasBoundedIntegralEntries (P ^ (a + 0 + 1)) (toSubmodule2 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, hTraceBounds, hTopGram⟩ := (h2.translateWitt.mul hn bounded_integral_entries_symplectic_form).neg2
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [MixedShimura2.toSubmodule2, ← hTopGram, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (e3 g r) (e3 g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (e3 g r).surjective i
    obtain ⟨j, rfl⟩ := (e3 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, hTraceBounds]
  · ext i j
    obtain ⟨i, rfl⟩ := (e3 g r).surjective i
    obtain ⟨j, rfl⟩ := (e3 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [matrixBlock]
end

end MixedShimura2.Special2.G
