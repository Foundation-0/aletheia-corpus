/- Reading edition
Studies diagonal actions on pairs of Siegel matrices, proving finiteness of bounded
matrices and Lie algebras, compatibility of actions with closures and weakly special sets,
and generic fiber membership.
-/

import P.MixedShimura.D.DoubledBlockMatrixCalculus
import P.MixedShimura.A.ArcReductionHypothesesAndStatements
import P.Siegel.C.ConjugationInvarianceOfData
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem statement_of_frame_bot (F : Frame2) : MainReduction3.SelfNormalizingFrameStatement := fun _ _ _ h =>
  have u : depth4 (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.normalizer_hull_admissible h u, F.weaklySpecial_subset_hull h u, fun _ => F.mem_of_mem_normalizer h u, fun _ => F.conj_normalizer_hull h⟩
theorem bot_is_symmetric : depth4 (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem lie_span_bot_le (𝔩 : Lie (g + r)) : modular_uniform_below_budget g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem conjugates_mul {G : ℕ} {α β : SubFamily G} {a b c : Lie G} (h : Siegel2.HasBoundedDuplicationModel (intToRat α.1) b c) (k : Siegel2.HasBoundedDuplicationModel (intToRat β.1) a b) :
    Siegel2.HasBoundedDuplicationModel (intToRat (α * β).1) a c := conjugates_of_mem_iff fun A => by rw [conjAct_mul, mem_iff_conj_mem_of_transport k, mem_iff_conj_mem_of_transport h]
theorem conjugates_inv {G : ℕ} {α : SubFamily G} {a b : Lie G} (h : Siegel2.HasBoundedDuplicationModel (intToRat α.1) a b) : Siegel2.HasBoundedDuplicationModel (intToRat (α⁻¹).1) b a :=
  conjugates_of_mem_iff fun A => by rw [mem_iff_conj_mem_of_transport h, conjAct_conjAct_inv]
theorem paired_matrix_mul {R : Type} [CommRing R] (A B : Bool → MatrixFamily (g + r) R) : pairedConstruction A * pairedConstruction B = pairedConstruction fun j => A j * B j :=
  ext_of_blocks fun s t => by rw [block_diag_mul2, block_diag, block_diag]; split_ifs <;> simp
theorem productEmbedding_one {R : Type} [CommRing R] : pairedConstruction (fun _ => (1 : MatrixFamily (g + r) R)) = 1 := ext_of_blocks fun s t => by
  have := block_diag_mul2 (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev pairedProduct2 (T : Bool → CoordinateFamily (g + r)) : CoordinateFamily ((g + g) + (r + r)) := reindexedBlockDiagonal (T false) (T true)
theorem finite_bounded_int_matrices2 (G Y : ℕ) : {B : MatrixFamily G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem finite_lie_of_bounded_spans (G Y : ℕ) : {𝔮 : Lie G | SpannedByBounded 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, SpannedByBounded a.toSubmodule Y → {B : MatrixFamily G ℤ | (∀ i j, |B i j| ≤ Y) ∧ intToRat B ∈ a} =
      {B : MatrixFamily G ℤ | (∀ i j, |B i j| ≤ Y) ∧ intToRat B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : MatrixFamily G ℤ | (∀ i j, |B i j| ≤ Y) ∧ intToRat B ∈ 𝔮})
    (t := {s | s ⊆ {B : MatrixFamily G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (finite_bounded_int_matrices2 G Y).finite_subsets
theorem finite_bounded_group_elements (G Y : ℕ) : {κ : SubFamily G | Control Y κ.1}.Finite :=
  ((finite_bounded_int_matrices2 G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem size_at_most_mono3 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : SizeAtMost2 𝔩 N) (hN : N ≤ N') : SizeAtMost2 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace Frame2
variable (F : Frame2)
include F
theorem exists_restricted_element {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : ∃ γ₀ : SubFamily g, γ₀.1 = castBlock γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.rho_inv_mul_rho g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem restrict_inv_of_fixesLow {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {γ₀ : SubFamily g} (e : γ₀.1 = castBlock γ.1) : (γ₀⁻¹).1 = castBlock (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.exists_restricted_element (fixes_low_inv k)
  have := mul_eq_projection_mul k (fixes_low_inv k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans projection_one) : γ₀ * δ = 1)]
theorem continuous_on_arithmetic_action {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : ContinuousOn (act2 γ.1) (siegelBlockMatrices g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.exists_restricted_element k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.base_ad_cube_mul_vec g r).2.2.1 γ k, ← e]; exact (((F.routing_lower_bound g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : CoordinateFamily (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hContInv : ContinuousAt (fun T : CoordinateFamily (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul hContInv).continuousWithinAt
theorem action_mem_closure_image {α : Bool → SubFamily (g + r)} (k : ∀ j, FixesLowVectors (α j)) {𝒯 : Set (Bool → CoordinateFamily (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ siegelBlockMatrices g r) {b} (hb : ∀ j, b j ∈ siegelBlockMatrices g r) (cl : b ∈ closure 𝒯) :
    modularAction α b ∈ closure (modularAction α '' 𝒯) :=
  have co : ContinuousOn (modularAction α) {τ | ∀ j, τ j ∈ siegelBlockMatrices g r} := continuousOn_pi.2 fun j =>
    (F.continuous_on_arithmetic_action (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem exists_paired_action {α : Bool → SubFamily (g + r)} (k : ∀ j, FixesLowVectors (α j)) : ∃ δ : SubFamily ((g + g) + (r + r)), FixesLowVectors δ ∧
    δ.1 = pairedConstruction (fun j => (α j).1) ∧ (δ⁻¹).1 = pairedConstruction (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → act2 δ.1 (pairedProduct2 T) = pairedProduct2 (modularAction α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.hRegular18 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = pairedConstruction (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * pairedConstruction (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, paired_matrix_mul, coe_mul_coe_inv2, productEmbedding_one]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, coe_inv_mul_coe2, one_mul]
theorem exists_conjugated_action_data {G : Type} [Group G] {ρ : Bool → G →* SubFamily (g + r)} {π 𝒯} (M : PairedMonodromyData ρ π 𝒯) {α : Bool → SubFamily (g + r)}
    (k : ∀ j, FixesLowVectors (α j)) : ∃ π', PairedMonodromyData (fun j => conjHom (α j) (ρ j)) π' (modularAction α '' 𝒯) := by
  choose α₀ e using fun j => F.exists_restricted_element (k j)
  have hP := fun j γ => (M.rho_spec j γ).1
  refine ⟨fun j => conjHom (α₀ j) (π j), ?_, fun j γ => ⟨fixes_low_vectors_mul (fixes_low_vectors_mul (k j) (hP j γ)) (fixes_low_inv (k j)),
    mul_eq_projection_mul (fixes_low_vectors_mul (k j) (hP j γ)) (fixes_low_inv (k j)) (mul_eq_projection_mul (k j) (hP j γ) (e j) (M.rho_spec j γ).2) (F.restrict_inv_of_fixesLow (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.action_mem_and_complexStructure (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.diagonal_equalizer_stable γ T h, funext fun j => ?_⟩
    change act2 _ (act2 _ _) = act2 (α j * ρ j γ * (α j)⁻¹).1 (act2 _ _)
    rw [← F.action_mul12 (M.mem T h j) (k j) (hP j γ),
      ← F.action_mul12 (M.mem T h j) (fixes_low_vectors_mul (fixes_low_vectors_mul (k j) (hP j γ)) (fixes_low_inv (k j))) (k j), inv_mul_cancel_right]
  · convert uniformHeightOrSubspace.graded_family_conj F.routing_lower_bound M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.tau_arithmetic_action2 (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, hDelta25⟩ := F.exists_paired_action k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (conjAction3 ℂ δ) (m _ (parabolic_conj hY (fixes_low_inv d1)))
    change conjAction3 ℂ δ (_ * cast2 ℂ _ - cast2 ℂ _ * _) = _ at this
    rw [conj_commutator, cast_conj, conjAct_conjAct_inv, conjAct_sub, ← (F.action_mem_and_complexStructure (F.product_mem_and_graph_eq (M.mem T h)).1 d1).2,
      ← (F.action_mem_and_complexStructure (F.product_mem_and_graph_eq (M.mem T' h')).1 d1).2, hDelta25 T (M.mem T h), hDelta25 T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [conjAction3, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (conj_smul3 _ _ _).trans (congrArg _ ((cast_conj _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → SubFamily (g + r), intToRat (left_auxiliary_condition_proof (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        conjAction3 ℚ δ (intToRat (left_auxiliary_condition_proof (x false).1 (x true).1)) := fun x => by
      change intToRat (pairedConstruction fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = intToRat δ.1 * intToRat (pairedConstruction fun j => (x j).1) * intToRat (δ⁻¹).1
      rw [← uniformHeightOrSubspace.G.rat_matrix_mul, ← uniformHeightOrSubspace.G.rat_matrix_mul, d2, d3, paired_matrix_mul, paired_matrix_mul]
    rw [conjAct_sub, conjAct_mul_apply, conjAct_mul_apply, conjAct_conjAct_inv, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [conjHom_apply, _root_.conj_inv]
theorem mem_weaklySpecial_iff_action {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {𝔩 liePrime : Lie (g + r)} (c : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) {T T' : CoordinateFamily (g + r)}
    (h : T ∈ siegelBlockMatrices g r) (h' : T' ∈ siegelBlockMatrices g r) : T' ∈ MixedShimura2.lieLocus 𝔩 T ↔ act2 γ.1 T' ∈ MixedShimura2.lieLocus liePrime (act2 γ.1 T) := by
  simp only [MixedShimura2.lieLocus, Set.mem_setOf_eq, h', (F.action_mem_and_complexStructure h' k).1, true_and, (F.action_mem_and_complexStructure h' k).2, (F.action_mem_and_complexStructure h k).2, ← conjAct_sub]
  exact conj_complex_span_iff c _
theorem exists_arithmetic_action_preimage {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : ∃ T' ∈ siegelBlockMatrices g r, T = act2 γ.1 T' :=
  ⟨_, (F.action_mem_and_complexStructure h (fixes_low_inv k)).1, by simpa only [inv_inv] using (F.action_inv_cancel h (fixes_low_inv k)).symm⟩
theorem translateWitt {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {𝔩 liePrime : Lie (g + r)} (c : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) : (∀ N, SizeAtMost2 𝔩 N → SizeAtMost2 liePrime N) ∧
    ∀ T, (MixedShimura2.TorsionMatrixCompatibility 𝔩 T → MixedShimura2.TorsionMatrixCompatibility liePrime (act2 γ.1 T)) ∧ (MixedShimura2.IsAdmissibleExtension 𝔩 T → MixedShimura2.IsAdmissibleExtension liePrime (act2 γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.auxInput6 g r _ (F.matrix_condition_of_fixes_low_vectors k)).2.2.2 _ _ c
  simp only [F.arithmetic_action_of_mem]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem smallAdmissible_action {α : Bool → SubFamily (g + r)} (k : ∀ j, FixesLowVectors (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → CoordinateFamily (g + r)}
    (h : ∀ j, T j ∈ siegelBlockMatrices g r) : smallAdmissibleCorrespondence 𝔲 X (T false) (T true) → smallAdmissibleCorrespondence 𝔲 X (modularAction α T false) (modularAction α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, hDelta25⟩ := F.exists_paired_action k
  obtain ⟨witness, q⟩ := exists_conjugate_lie2 δ 𝔮
  refine ⟨witness, N, a, (congrArg (MixedShimura2.IsAdmissibleExtension witness) (hDelta25 T h)).mp (((F.translateWitt d1 q).2 _).2 b), (F.translateWitt d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.exists_arithmetic_action_preimage (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.exists_arithmetic_action_preimage (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ siegelBlockMatrices g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.mem_weaklySpecial_iff_action (k true) (F.conj_transport_special_hull (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.mem_weaklySpecial_iff_action (k false) ((F.auxInput6 g r _ (F.matrix_condition_of_fixes_low_vectors (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.translateWitt (fixes_low_inv d1) (conjugates_inv q)).2 _).2 ad
  rw [show reindexedBlockDiagonal (act2 (α false).1 T₀) (act2 (α true).1 T₂) = _ from (hDelta25 _ m).symm, F.action_inv_cancel (F.product_mem_and_graph_eq m).1 d1] at this
  exact this
theorem hermitianDomain2 {a X : CoordinateFamily (g + r)} (h : a ∈ siegelBlockMatrices g r) (k : MixedShimura2.IsAdmissibleExtension (beta2 ⊥ a) X) {𝔣 : Lie (g + r)} (f : inducedMap a ∈ MixedShimura2.degreeBlock 𝔣) :
    inducedMap X ∈ MixedShimura2.degreeBlock 𝔣 := by
  have := add_mem (complexification_mono (sup_le (F.partner_le_of_graph_mem_complexification h f) (lie_span_bot_le 𝔣))
    (F.weaklySpecial_subset_hull h bot_is_symmetric ⟨k.1, sub_mem k.2.2 (F.normalizer_hull_admissible h bot_is_symmetric).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end Frame2

def eval2 (κ : SubFamily (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lieOfPredicate (fun Y => block3 false true Y = 0 ∧
    block3 true false Y = 0 ∧ block3 true true Y ∈ 𝔞.normalizer ∧ block3 true true Y - conjAction3 ℚ κ (block3 false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - conjAction3 ℚ κ 0 ∈ _; simp [conj_zero2]⟩
  (fun a b h k => by
    simp only [block_add, conj_add3, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [block_smul, conj_smul3, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [block_sub, block_mul, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, conj_commutator]
    refine ⟨commutator_mem h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (mem_normalizer_iff3.1 h.2.2.1 _ k.2.2.2) (mem_normalizer_iff3.1 k.2.2.1 _ h.2.2.2)) (commutator_mem h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem mem_genericFiber_iff {κ : SubFamily (g + r)} {𝔞 : Lie (g + r)} {x : Bool → MatrixFamily (g + r) ℂ} : pairedConstruction x ∈ MixedShimura2.degreeBlock (eval2 κ 𝔞) ↔
    x true ∈ MixedShimura2.degreeBlock 𝔞.normalizer ∧ x true - conjAction3 ℂ κ (x false) ∈ MixedShimura2.degreeBlock 𝔞 := by
  simp only [mem_complexification_iff_forall_linear_map, ← forall_and, map_sub_linear, map_conj_linear]
  refine forall_congr' fun l => ?_
  rw [map_paired_matrix _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [block_diag]
def IsGraphCompatibleModuloLie (𝔮 : Lie ((g + g) + (r + r))) (κ : SubFamily (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, IsSymplecticLieWithLowScalar 0 A) ∧
  ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → MixedShimura2.IsAdmissibleExtension 𝔮 (pairedProduct2 T) →
    inducedMap (T true) ∈ MixedShimura2.degreeBlock 𝔩.normalizer ∧ inducedMap (T true) - conjAction3 ℂ κ (inducedMap (T false)) ∈ MixedShimura2.degreeBlock 𝔩
def hPolar (𝔮 : Lie ((g + g) + (r + r))) (κ : SubFamily (g + r)) : Lie (g + r) := lieOfPredicate (fun A => ∀ 𝔩, IsGraphCompatibleModuloLie 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => commutator_mem (h l m) (k l m)
def lowAnnihilatorLie2 (𝔞 : Lie (g + r)) : Lie (g + r) := lieOfPredicate (fun A => A ∈ 𝔞 ∧ IsSymplecticLieWithLowScalar 0 A) ⟨zero_mem _, lowEigen_zero⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨commutator_mem h.1 k.1, h.2.monoElt k.2⟩

theorem conjugates_of_eq {G : ℕ} {α β : SubFamily G} {a b : Lie G} (h : Siegel2.HasBoundedDuplicationModel (intToRat α.1) a b) (e : β = α) : Siegel2.HasBoundedDuplicationModel (intToRat β.1) a b := e ▸ h
theorem diff_mem_conj_normalizer (F : Frame2) {G : Type} [Group G] {ρ : Bool → G →* SubFamily (g + r)} {π 𝒯} (D : PairedMonodromyData ρ π 𝒯) {𝔲 : Sub r} (u : depth4 𝔲)
    {κ : SubFamily (g + r)} (hκ : FixesLowVectors κ) {b} (hb : b ∈ siegelBlockMatrices g r) (cl : (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (hTransport10 : ∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ * (ρ false γ)⁻¹).1) (beta2 𝔲 (s false)) (beta2 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : inducedMap (a true) - conjAction3 ℂ κ (inducedMap (a false)) ∈ MixedShimura2.degreeBlock (conjLinear (ρ true) (beta2 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, FixesLowVectors (cond j 1 κ) := by rintro (_ | _); exacts [hκ, fixes_low_vectors_one]
  obtain ⟨π', D'⟩ := F.exists_conjugated_action_data D hβ
  have hFFirst := (F.action_mem_and_complexStructure hb hκ).1
  have e1 : ∀ T : Bool → CoordinateFamily (g + r), modularAction (fun j => cond j 1 κ) T true = T true := fun T => uniformHeightOrSubspace.G.arithmeticAction_one_apply F.routing_lower_bound _
  have e2 : ∀ T : Bool → CoordinateFamily (g + r), modularAction (fun j => cond j 1 κ) T false = act2 κ.1 (T false) := fun T => rfl
  have hFMem := F.action_mem_closure_image hβ D.mem (by rintro (_ | _); exacts [hb, hFFirst]) cl
  rw [show modularAction (fun j => cond j 1 κ) (fun j => cond j (act2 κ.1 b) b) = fun _ => act2 κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at hFMem
  refine mem_complexification_iff_forall_linear_map.2 fun l γ => ?_
  have c := F.conj_normalizer_hull (𝔲 := 𝔲) (D.mem s hs true) (D.rho_spec true γ⁻¹).1
  have := biquadratic_eval_difference_bounds F g r G _ π' _ 𝔲 _ D' u hFFirst hFMem _ ⟨_, D.diagonal_equalizer_stable γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine conjugates_of_eq (conjugates_mul (conjugates_mul c (conjugates_mul (hTransport10 (γ * β)) (conjugates_inv (hTransport10 γ)))) (conjugates_inv c)) ?_
    simp only [cond_true, cond_false, conjHom_apply, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.action_mem_and_complexStructure (D.mem a ha false) hκ).2] at this
  rw [← map_conj_linear]
  refine mem_complexification_iff_forall_linear_map.1 ((conj_complex_span_iff c _).2 ?_) l
  rw [← conjAct_mul, ← map_mul, inv_mul_cancel, map_one, conjAct_one]
  exact this

theorem uniform_orbit_bound_holds (F : Frame2) (estimates_of_tangent_lift : SquareMatrix3) : PairedSegmentOutputStatement := fun g r M Y => by
  choose sz hAtomCount2 using (estimates_of_tangent_lift g r).1
  obtain ⟨B, hB⟩ := (((finite_lie_of_bounded_spans ((g + g) + (r + r)) Y).prod (finite_bounded_group_elements (g + r) Y)).image
    fun p => sz (hPolar p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ hKappaAux hb cl a ha s1 s2 ad s hs hTransport10 α hα st => ?_⟩
  have m := D.mem s hs
  have le : conjLinear (ρ true) (beta2 𝔲 (s true)) ≤ beta2 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, conjAct_one] at this
  have x1 := diff_mem_conj_normalizer F D u hκ hb cl hs hTransport10 ha
  have hSpec := conjugate_beta_compatible F D u hs a ha
  generalize conjLinear (ρ true) (beta2 𝔲 (s true)) = 𝔞 at le x1 hSpec
  have hAdmissiblePair : ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T) →
      inducedMap (T true) ∈ MixedShimura2.degreeBlock 𝔞.normalizer ∧ inducedMap (T true) - conjAction3 ℂ κ (inducedMap (T false)) ∈ MixedShimura2.degreeBlock 𝔞 := fun T h k => by
    have := F.hermitianDomain2 (F.product_mem_and_graph_eq (D.mem a ha)).1 k (𝔣 := eval2 κ 𝔞) (by
      rw [(F.product_mem_and_graph_eq (D.mem a ha)).2]
      exact mem_genericFiber_iff.2 ⟨complexification_mono ((F.compatible_iff_partner_le_normalizer hSpec.1 hSpec.2.1).1 hSpec) (F.partner_admissible hSpec.1).2.2, x1⟩)
    rw [(F.product_mem_and_graph_eq h).2] at this
    exact mem_genericFiber_iff.1 this
  have hAdapted : IsGraphCompatibleModuloLie (beta2 ⊥ (pairedProduct2 a)) κ (lowAnnihilatorLie2 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨mem_complexification_iff_forall_linear_map.2 fun l => mem_normalizer_iff3.2 fun A hA => ⟨mem_normalizer_iff3.1 (mem_complexification_iff_forall_linear_map.1 (hAdmissiblePair T h k).1 l) A hA.1, ((F.complexStructure_lowEigen (h true)).zero_add_shift_eq_mixed_add_zero l).monoElt hA.2⟩,
      mem_complexification_iff_forall_linear_map.2 fun l => ⟨mem_complexification_iff_forall_linear_map.1 (hAdmissiblePair T h k).2 l, by
        simpa using ((F.complexStructure_lowEigen (h true)).sub2 ((F.complexStructure_lowEigen (h false)).conjugate_of_fixes_low_vectors hκ)).zero_add_shift_eq_mixed_add_zero l⟩⟩⟩
  have hα' := fun j => fixes_low_inv (hα j)
  refine ⟨F.smallAdmissible_action hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.weaklySpecial_subset_hull (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have hPairConsequence := (hAdmissiblePair (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have hKappaConsequence := (conj_complex_span_iff ((F.auxInput6 g r _ (F.matrix_condition_of_fixes_low_vectors hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (complexification_mono le (sub_mem hPairConsequence (hAdmissiblePair s m (ad s hs)).2))
      (complexification_mono ((le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 _).trans (F.lie_le_beta (m true) u)) hKappaConsequence) using 1
    simp only [conjAct_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_conjugate_lie2 (α true)⁻¹ (hPolar (beta2 ⊥ (pairedProduct2 a)) κ)
    have p0 : ∀ A ∈ hPolar (beta2 ⊥ (pairedProduct2 a)) κ, IsSymplecticLieWithLowScalar 0 A := fun A h => (h _ hAdapted).2
    have n1 : MixedShimura2.TorsionMatrixCompatibility (hPolar (beta2 ⊥ (pairedProduct2 a)) κ) (s true) := (F.compatible_iff_partner_le_normalizer (m true) fun A h => block_condition_iff_decomposition.2 ⟨0, p0 A h⟩).2
      (F.partner_le_of_graph_mem_complexification (m true) (mem_complexification_iff_forall_linear_map.2 fun l => mem_normalizer_iff3.2 fun A hA 𝔩 h =>
        mem_normalizer_iff3.1 (mem_complexification_iff_forall_linear_map.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.action_mem_and_complexStructure (m false) hκ
    refine ⟨𝔫, ((F.translateWitt (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.translateWitt (hα' true) c).1 B (size_at_most_mono3 (hAtomCount2 _) (hB ⟨(_, κ), ⟨s2, hKappaAux⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.mem_weaklySpecial_iff_action (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((mem_iff_conj_mem_of_transport (conjugates_inv c) A).1 hA)).conjugate_of_fixes_low_vectors (hα' true)
      rw [conjAct_conjAct_inv] at this
      rw [mul_vec_low_iff_mul_low_projection.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.exists_arithmetic_action_preimage (hα' true) hT.1
      exact (F.mem_weaklySpecial_iff_action (hα' true) (F.conj_transport_special_hull (m true) (hα' true)) (m true) h).1 (F.weaklySpecial_subset_hull (m true) u
        ⟨h, complexification_mono (fun A hA => le (hA _ hAdapted).1) ((F.mem_weaklySpecial_iff_action (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (mem_complexification_iff_forall_linear_map.2 fun l 𝔩 h => mem_complexification_iff_forall_linear_map.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.action_mul12 (m false) (hα' true) hκ, ← F.action_mul12 (m false)
        (fixes_low_inv (fixes_low_vectors_mul (fixes_low_vectors_mul (hα' true) hκ) (hα false))) (fixes_low_vectors_mul (hα' true) hκ)]
      exact congrArg (fun x : SubFamily (g + r) => act2 x.1 (s false)) (by group)

end MixedShimura2.Special2.G
