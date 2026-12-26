/- Reading edition
Defines statements about bounded integer generators, bounded cell projections and bounded
kernel solutions, then combines them to build bounded compatible subalgebras inside
normalizers for doubled period matrices and paired monodromy data.
-/

import P.MixedShimura.P.ProductActionsOnSiegelPairs
import P.MixedShimura.R.RealSpansOfRationalLieAlgebras

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control modularAction)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def BoundedGeneratorsStatement (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, IsReducedMixedPoint c T → MixedShimura2.IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 N →
  ∃ h : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    MixedShimura2.degreeBlock 𝔥 = Submodule.span ℂ (Set.range fun k => MixedShimura2.toC (intToRat (h k)))
def BoundedCellProjectionStatement (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, IsReduced3 c τ → Siegel2.TorsionMatrixCompatibility 𝔥 τ → IsMinimalLie 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → SpannedByBounded 𝔥.toSubmodule X → ∃ N v, IsCellProjection 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def BoundedKernelSpanStatement (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem abs_sum_mul_le_card_mul {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem eq_zero_of_trace_mul_eq_zero (overflow_le_bucket_capacity : SpecialLieStructure) {𝔩 : Lie g} {τ : CoordinateFamily g} (n : Siegel2.TorsionMatrixCompatibility 𝔩 τ) {y : MatrixFamily g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  cast_injective4 (K := ℝ) (((overflow_le_bucket_capacity g 𝔩 τ n).2.1 (cast2 ℝ y) (rat_cast_mem_base_change (U := 𝔩.toSubmodule) hy) fun Z hDataZ => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (cast2 ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (cast2 ℝ y * cast2 ℝ A).trace = 0
      rw [← cast_mul5, trace_ratCast, h A a, Rat.cast_zero]) hDataZ).trans cast_zero7.symm)
theorem size_at_most_of_row_spans {𝔩 : Lie (g + r)} {N : ℕ} (s : SpannedByBounded 𝔩.toSubmodule N) : SizeAtMost2 𝔩 N := ⟨1, fixes_low_vectors_one, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (conjAct_one A).symm)))⟩
def projectedLie (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) : Lie g := lieOfPredicate (fun a => ∃ A ∈ 𝔮, castBlock A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := block_condition_iff_decomposition.1 (h A a)
    obtain ⟨_, y⟩ := block_condition_iff_decomposition.1 (h B b)
    exact ⟨A * B - B * A, commutator_mem a b, by rw [restrict_sub, restrict_mul_of_lowEigen x y, restrict_mul_of_lowEigen y x]⟩)
theorem Frame2.admissible_projection_of_extension (F : Frame2) {𝔮 : Lie (g + r)} {T : CoordinateFamily (g + r)} (a : MixedShimura2.IsAdmissibleExtension 𝔮 T) : Siegel2.IsAdmissibleExtension (projectedLie 𝔮 a.2.1) (tau2 T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := block_condition_iff_decomposition.1 (a.2.1 A h)
    exact (F.exists_frame_decomposition x).choose_spec.choose_spec.1, (real_cast_mem_complex_span_iff (U := (projectedLie 𝔮 a.2.1).toSubmodule)).1 (mem_base_change_iff_forall_linear_map.2 fun l =>
      ⟨_, mem_complexification_iff_forall_linear_map.1 a.2.2 l, by rw [← F.restrict_complexStructure a.1]; rfl⟩)⟩
theorem Frame2.admissible_of_mem_closure (F : Frame2) {𝒯 : Set (Bool → CoordinateFamily (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ siegelBlockMatrices g r) {b} (hb : ∀ j, b j ∈ siegelBlockMatrices g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) (ad : ∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension 𝔮 (pairedProduct2 T)) : MixedShimura2.IsAdmissibleExtension 𝔮 (pairedProduct2 b) := by
  have c1 : Continuous (pairedConstruction : (Bool → MatrixFamily (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → CoordinateFamily (g + r)) j => inducedMap (T j)) {τ | ∀ j, τ j ∈ siegelBlockMatrices g r} := continuousOn_pi.2 fun j =>
    F.continuousOn_complexStructure2.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.product_mem_and_graph_eq hb).1, p, (F.product_mem_and_graph_eq hb).2 ▸ (MixedShimura2.degreeBlock 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.product_mem_and_graph_eq (h T hT)).2] at this

theorem exists_bounded_difference_subalgebra (F : Frame2) (overflow_le_bucket_capacity : SpecialLieStructure) (minLie : MinimalLieDomainProperties) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : BoundedGeneratorsStatement g r c N X) (h2 : BoundedCellProjectionStatement g c X X₁)
    (h3 : BoundedKernelSpanStatement (SymplecticIndex (g + r) × SymplecticIndex (g + r)) (Fintype.card (SymplecticIndex g × SymplecticIndex g) * (X₁ * X) + X₁ * X) X₃) {a β : CoordinateFamily (g + r)}
    (ha : a ∈ siegelBlockMatrices g r) (hBaseCond : IsReducedMixedPoint c β) (ad : MixedShimura2.IsAdmissibleExtension (beta2 ⊥ a) β) (sz : SizeAtMost2 (beta2 ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ specialHull ⊥ a ∧
      beta2 ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ a) T → inducedMap T - inducedMap β ∈ MixedShimura2.degreeBlock 𝔠) ∧
      SpannedByBounded 𝔠.toSubmodule (Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β hBaseCond ad sz
  have hq : ∀ k, intToRat (h k) ∈ beta2 ⊥ a := fun k => mem_of_cast_mem_span (K := ℂ) (U := (beta2 ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ beta2 ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • intToRat (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (mem_of_cast_mem_span (K := ℂ) ((Submodule.span_le (p := baseChangeSubmodule ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact rat_cast_mem_base_change (Submodule.subset_span ⟨k, rfl⟩)) (e.le (rat_cast_mem_complexification hA))))
  have pb := F.admissible_projection_of_extension ad
  obtain ⟨𝔩, le, hLieProperty, w, nz⟩ := (minLie g _ _).1 (compatible_of_admissible4 pb)
  have hAdmissibleImageMem : ∀ T, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ a) T → tau2 T ∈ Siegel2.lieLocus 𝔩 (tau2 β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.admissible_projection_of_extension k).2.2 pb.2.2⟩
  have am := F.generated_lie_admissible ha bot_is_symmetric
  have pm := F.admissible_projection_of_extension am
  have lm : 𝔩 ≤ projectedLie _ am.2.1 := (((minLie g 𝔩 _).2 hLieProperty).1 _ (hAdmissibleImageMem a (F.normalizer_hull_admissible ha bot_is_symmetric))).2 _ fun Y hY =>
    mem_of_anticomm_complex_structure ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (commutator_mem_realSpan3 (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := block_condition_iff_decomposition.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := block_condition_iff_decomposition.1 (am.2.1 B b)
      exact ⟨_, (mem_beta_iff.1 a').1 B b, by rw [restrict_sub, restrict_mul_of_lowEigen x y, restrict_mul_of_lowEigen y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ hBaseCond.2.1 (compatible_of_admissible4 pb) hLieProperty le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show castBlock (∑ k, x k • intToRat (h k)) = ∑ k, x k • intToRat (castBlock (h k)) from map_sum (projectionLinearMap ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, castBlock (h k), fun i j => hb k _ _, rfl⟩))
  have monoElt : ∀ A ∈ beta2 ⊥ a, ∀ B ∈ beta2 ⊥ a, castBlock (A * B - B * A) = castBlock A * castBlock B - castBlock B * castBlock A := fun A x B y => by
    obtain ⟨_, x⟩ := block_condition_iff_decomposition.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := block_condition_iff_decomposition.1 (ad.2.1 B y)
    rw [restrict_sub, restrict_mul_of_lowEigen x y, restrict_mul_of_lowEigen y x]
  refine ⟨lieOfPredicate (fun A => A ∈ beta2 ⊥ a ∧ castBlock A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨commutator_mem x.1 y.1, monoElt A x.1 B y.1 ▸ commutator_mem x.2 y.2⟩, fun A hA => ?_, fun A x => mem_normalizer_iff3.2 fun B y =>
      ⟨commutator_mem x y.1, monoElt A x B y.1 ▸ mem_normalizer_iff3.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => mem_complexification_iff_forall_linear_map.2 fun l =>
      ⟨mem_complexification_iff_forall_linear_map.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, hLeMul3⟩ := F.exists_neg_one_low_scalar_in_partner ha
    have u0 : u ∈ specialHull ⊥ a := le_sup_left (b := modular_uniform_below_budget g ⊥) u0
    have d := sub_mem hA.1 (F.lie_le_beta ha bot_is_symmetric b)
    obtain ⟨t, x⟩ := block_condition_iff_decomposition.1 (ad.2.1 _ d)
    have y : IsSymplecticLieWithLowScalar 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := mem_of_cast_mem_span (U := (specialHull ⊥ a).toSubmodule) (mem_complexification_of_zero_projection u0 u1 hLeMul3 (by simpa using y.cast2 (K := ℂ)) (by
      change cast2 ℂ (castBlock A - castBlock B + t • castBlock u) = 0
      rw [e, hLeMul3, sub_self, smul_zero, add_zero, cast_zero7]) (by
      rw [← cast_mul5, ← cast_mul5, ← cast_sub2]
      exact rat_cast_mem_complexification ((mem_beta_iff.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.lie_le_beta ha bot_is_symmetric u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ specialHull ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := mem_base_change_iff_forall_linear_map.1 ((real_cast_mem_complex_span_iff (U := 𝔩.toSubmodule)).2 (hAdmissibleImageMem T k).2) l
    rwa [real_cast_sub, ← F.restrict_complexStructure k.1, ← F.restrict_complexStructure ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : SymplecticIndex g × SymplecticIndex g), ∑ k, ((map_mem2 v (castBlock (h k)) - (n : ℤ) • castBlock (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • intToRat (map_mem2 v (castBlock (h k))) - (n : ℚ) • castBlock (∑ k, x k • intToRat (h k))) p.1 p.2 := fun x p => by
    rw [show castBlock (∑ k, x k • intToRat (h k)) = ∑ k, x k • intToRat (castBlock (h k)) from map_sum (projectionLinearMap ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [intToRat, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have hLinearCombinationMem : ∀ x : _ → ℚ, ∑ k, x k • intToRat (map_mem2 v (castBlock (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : SymplecticIndex g × SymplecticIndex g) k => (map_mem2 v (castBlock (h k)) - (n : ℤ) • castBlock (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, hzProperty, hzAux, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => abs_sum_mul_le_card_mul hzProperty fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • intToRat (map_mem2 v (castBlock (h k))) - (n : ℚ) • castBlock (∑ k, (z k : ℚ) • intToRat (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast hzAux (i, j))
      exact sub_eq_zero.1 this ▸ hLinearCombinationMem _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, intToRat, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (abs_sum_mul_le_card_mul (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, eq_zero_of_trace_mul_eq_zero overflow_le_bucket_capacity hLieProperty.1 (sub_mem (hLinearCombinationMem x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show castBlock (∑ k, x k • intToRat (h k)) = ∑ k, x k • intToRat (castBlock (h k)) from map_sum (projectionLinearMap ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem commutator_mem_of_mem_span {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem exists_bounded_least_ad_stable_submodule {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : SpannedByBounded S X) (hW : SpannedByBounded W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      SpannedByBounded U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, hLeMul3, hBracketMem2⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hDataZ⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [hDataZ, hDataZ]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [hDataZ] at hu ⊢
    refine commutator_mem_of_mem_span ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨hLeMul3 _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (abs_sum_mul_le_card_mul (fun t => a' p t) fun t => b' t q) (abs_sum_mul_le_card_mul (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have hWLeZZero : W ≤ Z 0 := hW.trans (by
    rw [hDataZ, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, hJLeCardSq, hZSuccLe⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, hLeMul3, hBracketMem2, ?_⟩
  rw [SpannedByBounded, ← hβ, ← hDataZ]
  exact (hBracketMem2 (Z j) (hWLeZZero.trans (mono j.zero_le)) fun y hy u hu => hZSuccLe (st j y hy u hu)).trans (mono hJLeCardSq)

def rowSchedule (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (SymplecticIndex G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (SymplecticIndex G) ^ 2 * (2 * (X₃ * X))
section
variable (F : Frame2) (overflow_le_bucket_capacity : SpecialLieStructure) (minLie : MinimalLieDomainProperties) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ))
  (h1 : BoundedGeneratorsStatement (g + g) (r + r) c Y X) (h2 : BoundedCellProjectionStatement (g + g) c X X₁) (h3 : BoundedKernelSpanStatement (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r)))
    (Fintype.card (SymplecticIndex (g + g) × SymplecticIndex (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F overflow_le_bucket_capacity minLie h1 h2 h3
theorem exists_bounded_compatible_diagonal {b : CoordinateFamily (g + r)} (hBaseCond : IsReducedMixedPoint c b) {a : Bool → CoordinateFamily (g + r)} (ha : ∀ j, a j ∈ siegelBlockMatrices g r) (sz : SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) Y)
    (ad : MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 fun _ => b)) {𝔞 : Lie (g + r)} (hAdapted18 : MixedShimura2.TorsionMatrixCompatibility 𝔞 (a true))
    (x1 : inducedMap (a true) - inducedMap (a false) ∈ MixedShimura2.degreeBlock 𝔞) : ∃ 𝔫, IsGraphCompatibleModuloLie (beta2 ⊥ (pairedProduct2 a)) 1 𝔫 ∧ SpannedByBounded 𝔫.toSubmodule
      (rowSchedule (g + r) X (Fintype.card (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have hDataOfA := F.product_mem_and_graph_eq ha
  obtain ⟨𝔠, c1, c2, hLieAux, hLieSpec⟩ := exists_bounded_difference_subalgebra F overflow_le_bucket_capacity minLie h1 h2 h3 hDataOfA.1 (((F.hRegular18 g r g r).1 b b).2.1 c hBaseCond hBaseCond) ad sz
  rw [← mul_assoc] at hLieSpec
  generalize Fintype.card (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r))) * X₃ = Z at hLieSpec ⊢
  have cf : 𝔠 ≤ eval2 1 𝔞 := c1.trans (sup_le (F.partner_le_of_graph_mem_complexification hDataOfA.1 (hDataOfA.2 ▸ mem_genericFiber_iff.2 ⟨complexification_mono ((F.compatible_iff_partner_le_normalizer hAdapted18.1 hAdapted18.2.1).1 hAdapted18)
    (F.partner_admissible hAdapted18.1).2.2, by rwa [conjAct_one]⟩)) (lie_span_bot_le _))
  have hExistsParam : ∀ A ∈ 𝔠, ∃ t, IsSymplecticLieWithLowScalar t A := fun A h => block_condition_iff_decomposition.1 ((F.generated_lie_admissible hDataOfA.1 bot_is_symmetric).2.1 A (c1 h))
  have sp : ∀ (φ : MatrixFamily ((g + g) + (r + r)) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : MatrixFamily _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : MatrixFamily _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ intToRat B' = φ (intToRat B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : MatrixFamily _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (hLieSpec.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : MatrixFamily ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : MatrixFamily (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ intToRat B' = blockLinear s s (intToRat B) := fun s B h =>
    ⟨block3 s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, hLeMul3, hBracketMem2, u4⟩ := exists_bounded_least_ad_stable_submodule (S := 𝔠.toSubmodule.map (blockLinear true true) ⊔ 𝔠.toSubmodule.map (blockLinear false false))
    (W := 𝔠.toSubmodule.map (blockLinear true true - blockLinear false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨block3 true true B - block3 false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have hDiagBlockMemSup : ∀ s, ∀ A ∈ 𝔠, block3 s s A ∈ 𝔠.toSubmodule.map (blockLinear true true) ⊔ 𝔠.toSubmodule.map (blockLinear false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (MatrixFamily (g + r) ℚ), (∀ A ∈ 𝔠, block3 true true A - block3 false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, block3 s s A * u - u * block3 s s A ∈ V) → U ≤ V := fun V p q => hBracketMem2 V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := lieOfPredicate (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have hDiagBlockMem : ∀ s, ∀ A ∈ 𝔠, block3 s s A ∈ 𝔑 := fun s A h => hLeMul3 _ (hDiagBlockMemSup s A h)
  have hLeSubmodule : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (hDiagBlockMem _ A h) (hDiagBlockMem _ A h)) fun s A h u hu => commutator_mem (hDiagBlockMem s A h) hu
  have residueUnitAt : U ≤ (lowAnnihilatorLie2 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [conjAct_one] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := hExistsParam A h
      simpa using (x.block3 true).sub2 (x.block3 false)⟩) fun s A h u hu => ⟨mem_normalizer_iff3.1 (by
      cases s
      · simpa only [conjAct_one, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((hExistsParam A h).choose_spec.block3 s).monoElt hu.2⟩
  refine ⟨lieOfPredicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => hLeSubmodule p y q,
    ⟨fun A h => (residueUnitAt h).2, fun T h k => ?_⟩, u4, fun A h => (residueUnitAt h).1⟩
  have hConstData := F.product_mem_and_graph_eq (T := fun _ => b) fun _ => hBaseCond.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, block3 s s A = (inducedMap (T s)).map l - (inducedMap b).map l := fun l =>
    ⟨_, mem_complexification_iff_forall_linear_map.1 (hLieAux _ k) l, fun s => by
      rw [(F.product_mem_and_graph_eq h).2, hConstData.2, map_sub_linear, map_paired_matrix _ (map_zero l), map_paired_matrix _ (map_zero l), block_sub, block_diag, block_diag, if_pos rfl, if_pos rfl]⟩
  refine ⟨mem_complexification_iff_forall_linear_map.2 fun l => mem_normalizer_iff3.2 ?_, mem_complexification_iff_forall_linear_map.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := mem_normalizer_iff3.1 (c2 (mem_complexification_iff_forall_linear_map.1 ad.2.2 l))
    rw [hConstData.2, map_paired_matrix _ (map_zero l)] at j
    generalize (inducedMap b).map l = y at e j
    have hDiagBlockCommutator : ∀ s, ∀ A, block3 s s (pairedConstruction (fun _ => y) * A - A * pairedConstruction fun _ => y) = y * block3 s s A - block3 s s A * y := fun s A => by
      rw [block_sub, block_diag_mul2, block_mul_diag]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : block3 true true _ - block3 false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [hDiagBlockCommutator, hDiagBlockCommutator] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨hDiagBlockMem s A h u hu.1, by
        have := add_mem (hDiagBlockMem s _ (j A h) u hu.1) (hDiagBlockMem s A h (y * u - u * y) hu.2)
        rw [hDiagBlockCommutator] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (hDiagBlockMem true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : block3 true true A - block3 false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← map_sub_linear, ← conjAct_one (inducedMap (T false))] at this
include red
theorem exists_bounded_compatible_twisted {κ : SubFamily (g + r)} (hκ : FixesLowVectors κ) {b : CoordinateFamily (g + r)} (hb : b ∈ siegelBlockMatrices g r) {a : Bool → CoordinateFamily (g + r)}
    (ha : ∀ j, a j ∈ siegelBlockMatrices g r) (sz : SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) Y) (ad : MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 fun j => cond j (act2 κ.1 b) b))
    {𝔞 : Lie (g + r)} (hAdapted18 : MixedShimura2.TorsionMatrixCompatibility 𝔞 (a true)) (x1 : inducedMap (a true) - conjAction3 ℂ κ (inducedMap (a false)) ∈ MixedShimura2.degreeBlock 𝔞) :
    ∃ 𝔫, IsGraphCompatibleModuloLie (beta2 ⊥ (pairedProduct2 a)) κ 𝔫 ∧ SizeAtMost2 𝔫
      (rowSchedule (g + r) X (Fintype.card (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, hBaseCond⟩ := (F.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c red _ (F.action_mem_and_complexStructure hb hκ).1
  have hβ : ∀ j : Bool, FixesLowVectors (cond j γ (γ * κ)) := by rintro (_ | _); exacts [fixes_low_vectors_mul hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, hDeltaSpec⟩ := F.exists_paired_action hβ
  have q := F.conj_normalizer_hull (𝔲 := ⊥) (F.product_mem_and_graph_eq ha).1 d1
  have hDeltaConsequence := F.translateWitt d1 q
  rw [hDeltaSpec a ha] at hDeltaConsequence
  obtain ⟨transportedLie, hTransport⟩ := exists_conjugate_lie2 γ 𝔞
  have hActionDifference : ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → inducedMap (act2 γ.1 (T true)) - inducedMap (act2 (γ * κ).1 (T false)) =
      conjAction3 ℂ γ (inducedMap (T true) - conjAction3 ℂ κ (inducedMap (T false))) := fun T h => by
    rw [(F.action_mem_and_complexStructure (h true) hγ).2, (F.action_mem_and_complexStructure (h false) (fixes_low_vectors_mul hγ hκ)).2, conjAct_sub, ← conjAct_mul]
  obtain ⟨lieWitness2, ⟨p0, hYBounds⟩, s, le⟩ := exists_bounded_compatible_diagonal F overflow_le_bucket_capacity minLie h1 h2 h3 hBaseCond (a := modularAction (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.action_mem_and_complexStructure (ha j) (hβ j)).1) (hDeltaConsequence.1 Y sz) (by
      have := (hDeltaConsequence.2 _).2 ad
      rw [hDeltaSpec _ (by rintro (_ | _); exacts [hb, (F.action_mem_and_complexStructure hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.action_mul12 hb hγ hκ).symm, rfl]) (((F.translateWitt hγ hTransport).2 _).1 hAdapted18) (by
      have := (conj_complex_span_iff hTransport _).1 x1
      rw [← hActionDifference a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := exists_conjugate_lie2 γ⁻¹ lieWitness2
  have hInvTransport := conjugates_of_eq (conjugates_inv cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.translateWitt (fixes_low_inv hγ) cn).1 _ (size_at_most_of_row_spans s),
    fun A h => (mem_iff_conj_mem_of_transport hTransport A).2 (le ((mem_iff_conj_mem_of_transport hInvTransport A).1 h))⟩
  · have := (p0 _ ((mem_iff_conj_mem_of_transport hInvTransport A).1 h)).conjugate_of_fixes_low_vectors (fixes_low_inv hγ)
    rwa [← conjAct_mul, inv_mul_cancel, conjAct_one] at this
  have m' := fun j => (F.action_mem_and_complexStructure (h j) (hβ j)).1
  obtain ⟨hFirstComponent, y2⟩ := hYBounds (modularAction (fun j => cond j γ (γ * κ)) T) m' (by rw [← hDeltaSpec T h]; exact (hDeltaConsequence.2 _).2 k)
  rw [conjAct_one] at y2
  refine ⟨?_, (conj_complex_span_iff hInvTransport _).2 (by rw [← hActionDifference T h]; exact y2)⟩
  have := ((F.translateWitt (fixes_low_inv hγ) cn).2 _).1 ((F.compatible_iff_partner_le_normalizer (m' true) fun A h => block_condition_iff_decomposition.2 ⟨0, p0 A h⟩).2 (F.partner_le_of_graph_mem_complexification (m' true) hFirstComponent))
  replace this : MixedShimura2.TorsionMatrixCompatibility 𝔫 (T true) := F.action_inv_cancel (h true) hγ ▸ this
  exact complexification_mono ((F.compatible_iff_partner_le_normalizer this.1 this.2.1).1 this) (F.partner_admissible this.1).2.2
theorem segment_outputs_of_paired_data (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : SubFamily (g + r)) (N : ℕ) t
    (D : PairedMonodromyData ρ π 𝒯) (u : depth4 𝔲) (hκ : FixesLowVectors κ) (hb : b ∈ siegelBlockMatrices g r) (cl : (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) N) (s2 : SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) Y) (ad : ∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T)) s (hs : s ∈ 𝒯)
    (hTransport10 : ∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ * (ρ false γ)⁻¹).1) (beta2 𝔲 (s false)) (beta2 𝔲 (s true))) (α : Bool → SubFamily (g + r))
    (hα : ∀ j, FixesLowVectors (α j)) (st : (α true)⁻¹ * κ * α false ∈ degree_closure_realization g r M) : SegmentOutputs (M := M) 𝔲 N
      (rowSchedule (g + r) X (Fintype.card (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r))) * X₃))
      (act2 (α false)⁻¹.1 (s false)) (act2 (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : conjLinear (ρ true) (beta2 𝔲 (s true)) ≤ beta2 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, conjAct_one] at this
  have x1 := diff_mem_conj_normalizer F D u hκ hb cl hs hTransport10 ha
  have hAdapted18 := conjugate_beta_compatible F D u hs a ha
  generalize conjLinear (ρ true) (beta2 𝔲 (s true)) = 𝔞 at le x1 hAdapted18
  have hAdmissiblePair : ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T) →
      inducedMap (T true) ∈ MixedShimura2.degreeBlock 𝔞.normalizer ∧ inducedMap (T true) - conjAction3 ℂ κ (inducedMap (T false)) ∈ MixedShimura2.degreeBlock 𝔞 := fun T h k => by
    have := F.hermitianDomain2 (F.product_mem_and_graph_eq (D.mem a ha)).1 k (𝔣 := eval2 κ 𝔞) (by
      rw [(F.product_mem_and_graph_eq (D.mem a ha)).2]
      exact mem_genericFiber_iff.2 ⟨complexification_mono ((F.compatible_iff_partner_le_normalizer hAdapted18.1 hAdapted18.2.1).1 hAdapted18) (F.partner_admissible hAdapted18.1).2.2, x1⟩)
    rw [(F.product_mem_and_graph_eq h).2] at this
    exact mem_genericFiber_iff.1 this
  obtain ⟨lieWitness, ⟨p0, hYBounds⟩, sz, na'⟩ := exists_bounded_compatible_twisted F overflow_le_bucket_capacity minLie red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.admissible_of_mem_closure D.mem
    (by rintro (_ | _); exacts [hb, (F.action_mem_and_complexStructure hb hκ).1]) cl (ad a ha).2.1 ad) hAdapted18 x1
  have hα' := fun j => fixes_low_inv (hα j)
  refine ⟨F.smallAdmissible_action hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.weaklySpecial_subset_hull (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have hPairConsequence := (hAdmissiblePair (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have hKappaConsequence := (conj_complex_span_iff ((F.auxInput6 g r _ (F.matrix_condition_of_fixes_low_vectors hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (complexification_mono le (sub_mem hPairConsequence (hAdmissiblePair s m (ad s hs)).2))
      (complexification_mono ((le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 _).trans (F.lie_le_beta (m true) u)) hKappaConsequence) using 1
    simp only [conjAct_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_conjugate_lie2 (α true)⁻¹ lieWitness
    have n1 : MixedShimura2.TorsionMatrixCompatibility lieWitness (s true) := (F.compatible_iff_partner_le_normalizer (m true) fun A h => block_condition_iff_decomposition.2 ⟨0, p0 A h⟩).2
      (F.partner_le_of_graph_mem_complexification (m true) (hYBounds s m (ad s hs)).1)
    have mk := F.action_mem_and_complexStructure (m false) hκ
    refine ⟨𝔫, ((F.translateWitt (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.translateWitt (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.mem_weaklySpecial_iff_action (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((mem_iff_conj_mem_of_transport (conjugates_inv c) A).1 hA)).conjugate_of_fixes_low_vectors (hα' true)
      rw [conjAct_conjAct_inv] at this
      rw [mul_vec_low_iff_mul_low_projection.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.exists_arithmetic_action_preimage (hα' true) hT.1
      exact (F.mem_weaklySpecial_iff_action (hα' true) (F.conj_transport_special_hull (m true) (hα' true)) (m true) h).1 (F.weaklySpecial_subset_hull (m true) u
        ⟨h, complexification_mono (na'.trans le) ((F.mem_weaklySpecial_iff_action (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (hYBounds s m (ad s hs)).2
    · rw [← F.action_mul12 (m false) (hα' true) hκ, ← F.action_mul12 (m false)
        (fixes_low_inv (fixes_low_vectors_mul (fixes_low_vectors_mul (hα' true) hκ) (hα false))) (fixes_low_vectors_mul (hα' true) hκ)]
      exact congrArg (fun x : SubFamily (g + r) => act2 x.1 (s false)) (by group)
end
end MixedShimura2.Special2.G
