/- Reading edition
Shows parabolic infinitesimal Lie algebras are closed under joins and normalize the
unipotent block, and compares orbits of normalizers and special hulls, including rank
growth and size bounds.
-/

import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma to_complex_mul {G : ℕ} (A B : MatrixFamily G ℚ) : MixedShimura2.toC (A * B) = MixedShimura2.toC A * MixedShimura2.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma to_complex_sub2 {G : ℕ} (A B : MatrixFamily G ℚ) : MixedShimura2.toC (A - B) = MixedShimura2.toC A - MixedShimura2.toC B := by ext i j; simp [MixedShimura2.toC]
lemma infinitesimal_symplectic_complexification {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, IsInfinitesimallySymplectic A) {X : MatrixFamily G ℂ} (hX : X ∈ degreeBlock 𝔩) : IsInfinitesimallySymplectic X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ a b => unfold IsInfinitesimallySymplectic at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold IsInfinitesimallySymplectic at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : auxiliaryForms)
include l
lemma block_condition_iff_decomposition {A : MatrixFamily (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : MatrixFamily (g + r) ℚ | IsParabolicInfinitesimal A} ↔ IsParabolicInfinitesimal A := by
  obtain ⟨𝔭, h, -⟩ := (l.hMatrixInput g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma sup_parabolic_of_parabolic {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) (b : ∀ A ∈ 𝔨, IsParabolicInfinitesimal A) : ∀ A ∈ 𝔩 ⊔ 𝔨, IsParabolicInfinitesimal A := fun _ h =>
  (block_condition_iff_decomposition l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (block_condition_iff_decomposition l).2 (a A x)) fun A x => (block_condition_iff_decomposition l).2 (b A x)) h)
lemma normalizer_admissible_and_hull_le {𝔲 : Sub r} (hu : depth4 𝔲) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : MixedShimura2.IsAdmissibleExtension (beta2 𝔲 T) T ∧ specialHull 𝔲 T ≤ beta2 𝔲 T :=
  have a := (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : specialHull 𝔲 T ≤ beta2 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (block_condition_iff_decomposition l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (block_condition_iff_decomposition l).1 x.2, le⟩
lemma normalizer_orbit_subset_hull_orbit {𝔲 : Sub r} (hu : depth4 𝔲) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : MixedShimura2.lieLocus (beta2 𝔲 T) T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T := by
  have a := (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := normalizer_admissible_and_hull_le l hu hT
  refine ((l.hPartitionInput g r _ T (b.left_combined_of_linear_input l)).2.2.2.1 _ (a.left_combined_of_linear_input l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T := (((l.hMFourth g r T hT).2.1 _).2 rfl).1
  have e : periodGraphQuotient T = (periodGraphInclusion T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [periodGraphInclusion, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [periodGraphQuotient]
  have L : periodGraphQuotient T * inducedMap T = -(I • periodGraphQuotient T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (infinitesimal_symplectic_complexification (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ degreeBlock (specialHull 𝔲 T), periodGraphQuotient T * (MixedShimura2.toC A * X - X * MixedShimura2.toC A) * periodGraphInclusion T ∈ lieTangentSubspace (specialHull 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← to_complex_mul, ← to_complex_mul, ← to_complex_sub2]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (inducedMap T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma le_normalizer_of_parabolic (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : 𝔩 ≤ (modular_uniform_below_budget g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, hMOneProp, hRProp, -⟩ := l.hML2 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (hMOneProp ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (hRProp 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [IsInfinitesimallySymplectic])]
  exact (hRProp 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [scaledBoxBudget]⟩
lemma sup_admissible_and_rank_increase {𝔲 : Sub r} (hu : depth4 𝔲) {T : CoordinateFamily (g + r)} {𝔩 : Lie (g + r)} (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T)
    (s : MixedShimura2.lieLocus 𝔩 T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T) : MixedShimura2.TorsionMatrixCompatibility (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) T ∧ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T ∧
      (¬ MixedShimura2.lieLocus 𝔩 T ⊆ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T → Module.finrank ℚ 𝔲 < MixedShimura2.hFinMod (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.hMatrixInput g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.hPartitionInput g r _ T h).2.2.2.1 _ (a.left_combined_of_linear_input l)).1
  obtain ⟨n1, e1⟩ := ((l.hPartitionInput g r _ T n).2.2.2.1 _ h).2.2.2.2 (le_normalizer_of_parabolic l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.hPartitionInput g r _ T n).2.2.2.1 _ i).2.2.2.2 (le_normalizer_of_parabolic l 𝔲 i.2.1)
  have hLocus := dim_le_inf_of_subset l h (a.left_combined_of_linear_input l) s
  have hDimMono := locus_dim_mono (show modular_uniform_below_budget g 𝔲 ⊔ 𝔩 ⊓ specialHull 𝔲 T ≤ (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) ⊓ specialHull 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have hDimMonoInf := locus_dim_mono (show modular_uniform_below_budget g 𝔲 ⊓ (𝔩 ⊓ specialHull 𝔲 T) ≤ modular_uniform_below_budget g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.hPartitionInput g r _ T n1).2.2.2.1 _ (a.left_combined_of_linear_input l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.hPartitionInput g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma hull_orbit_eq_of_mem {𝔲 : Sub r} (hu : depth4 𝔲) {p T : CoordinateFamily (g + r)} (hp : p ∈ siegelBlockMatrices g r) (h : T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p) :
    MixedShimura2.lieLocus (specialHull 𝔲 T) T = MixedShimura2.lieLocus (specialHull 𝔲 p) p := by
  have a := (((l.hMatrixInput g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.hMatrixInput g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_right p h)
  have b' := b.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : specialHull 𝔲 T = specialHull 𝔲 p := le_antisymm (sup_le (a'.partner_le l) le_sup_right) (sup_le (b'.partner_le l) le_sup_right)
  rw [e, a.lie_domain_eq_of_admissible a']
lemma exists_size_bound_sup (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → SizeAtMost2 𝔩 N → SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ A ∈ modular_uniform_below_budget g 𝔲, intToRat γ.1 * A * intToRat γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.hOptimalInput g r).1 ℚ).1 _).1 ((l.hOptimalInput g r).2.2.1 γ hγ).1
    have := (((l.hOptimalInput g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [IsInfinitesimallySymplectic])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← rat_matrix_mul, mul_inv_cancel, show intToRat (1 : SubFamily (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [scaledBoxBudget]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.closureProp g r).1 (modular_uniform_below_budget g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have hLieProp := le_normalizer_of_parabolic l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (modular_uniform_below_budget g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((modular_uniform_below_budget g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (hLieProp hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (hLieProp hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : modular_uniform_below_budget g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := modular_uniform_below_budget g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma lattice_bound_of_le {c c' : ℝ} {τ : CoordinateFamily g} (h : IsReduced3 c τ) (hc : c' ≤ c) (c0 : 0 < c') : IsReduced3 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem shearedGrading (q : Siegel2.uniformHeightOrSubspace.FrobeniusCharacterization) (go : unipotentGrowth) (lc : UniformFrobeniusCondition) : LatticeModel := by
  have one : ∀ G, EventuallyOnPositiveMultiples fun M => ∃ c 𝒯, Good G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ Siegel2.uniformHeightOrSubspace.IsCharacteristicCover U := fun G =>
    EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (lattice_bound_of_le x e c0)⟩ }, h.low, h.is_galois_of_algebraic_alg_closed⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => lattice_bound_of_le y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (lattice_bound_of_le x e h.red.1)⟩, h.is_galois_of_algebraic_alg_closed⟩, hq⟩
  intro g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : EventuallyOnPositiveMultiples (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end MixedShimura2.Special2
