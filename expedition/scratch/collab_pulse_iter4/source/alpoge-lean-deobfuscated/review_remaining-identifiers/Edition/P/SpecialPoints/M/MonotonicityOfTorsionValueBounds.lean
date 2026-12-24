/- Reading edition
Proves comparison laws for iterated growth functions and shows that enlarging bounds
preserves coordinate, congruence, representation and theta existence conditions.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.I.IteratedGrowthBoundConversions
import P.PureShimura.A.AutomorphicFormsAndChartDerivations

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds
open PureShimura2 PureShimura2.Datum2
open SubdataAndModularForms (GradingRep)
variable {F G : ℕ → ℕ} {D : Datum2} {R R' B B' j k r M : ℕ} {κ : Type}
theorem ack_iterate_comp (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem ack_monotone (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem ack_iterate_mono_index2 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem le_ack_iterate2 (j R : ℕ) : R ≤ A j R := ack_iterate_mono_index2 j.zero_le R
theorem ack_iterate_le (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.add_three_pow_self_le_two_pow_two_pow b).trans (N.hundred_le_lam b)
theorem ground_relation_ack_iterate (h : 9 ≤ j) : MonotoneWithAckermannLowerBound (A j) := ⟨ack_monotone j, ack_iterate_mono_index2 h⟩
theorem le_apply_of_ground_relation (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R ≤ F R := (le_ack_iterate2 9 R).trans (g.le R)
theorem ground_iterate_mono_index (g : MonotoneWithAckermannLowerBound F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (le_apply_of_ground_relation g) h R
theorem ground_iterate_monotone (g : MonotoneWithAckermannLowerBound F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem ground_iterated_scale (g : MonotoneWithAckermannLowerBound F) (h : 0 < j) : MonotoneWithAckermannLowerBound F^[j] := ⟨ground_iterate_monotone g j, fun R => (g.le R).trans (ground_iterate_mono_index g (j := 1) h R)⟩
theorem ack_le_iterate2 (g : MonotoneWithAckermannLowerBound F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← ack_iterate_comp, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem iterNinetyNine_iterate (F : ℕ → ℕ) (j : ℕ) : hxPolar^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem weight_mono4 {K : Type} [CommRing K] {z : K} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem bounded_coords_mono {K α : Type} [Field K] [FiniteCoords K α] {z : α} (h : hasBoundedCoords K R z) (l : R ≤ R') : hasBoundedCoords K R' z := fun i => weight_mono4 (h i) l
theorem complex_invariant_mono {α : Type} [FiniteCoords ℂ α] {S : α → Prop} (h : coeffBound2 R S) (l : R ≤ R') : coeffBound2 R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => weight_mono4 (p.2 m) l⟩ ⟨q.1.trans l, fun m => weight_mono4 (q.2 m) l⟩
theorem isBoundedDatum_mono3 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, bounded_coords_mono h.2.2 l⟩
theorem rational_matrix_bound_mono {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData R α) (l : R ≤ R') : ReducedFourVertexData R' α := fun i j => weight_mono4 (h i j) l
theorem level_bound_mono2 (h : logT M R) (l : R ≤ R') : logT M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem subgroup_bound_mono {Γ} (h : GradingRep D Γ R) (l : R ≤ R') : GradingRep D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem cellAssignment_mono {n} {γ : IntGL n} (h : CellAssignment R γ) (l : R ≤ R') : CellAssignment R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem congruence_generation_mono (h : congruenceGeneration D M R) (l : R ≤ R') : congruenceGeneration D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, cellAssignment_mono u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨cellAssignment_mono u.1 l, u.2⟩⟩
theorem HasBoundedProjectiveCoords.mono {x : κ → ℂ} (h : HasBoundedProjectiveCoords R x) (l : R ≤ R') : HasBoundedProjectiveCoords R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => weight_mono4 (u.2 i) l⟩⟩
theorem fiberTranslationCentralizer.mono {y} (h : fiberTranslationCentralizer D R y) (l : R ≤ R') : fiberTranslationCentralizer D R' y := ⟨h.1, bounded_coords_mono h.2 l⟩
theorem HasScaledHomogeneousExpansion.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : HasScaledHomogeneousExpansion D K j η f) (l : ∀ z, K z → K' z) : HasScaledHomogeneousExpansion D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem faithful_of_theta_system {η : _ → Fin r → ℂ} (h : scaleFactor5.ExpansionTermIndex M k η) : IndependentExpansion D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  ModelValuationsAndHeights.K.homogeneous_congr (ModelValuationsAndHeights.K.homogeneous_eval_weighted (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem ModularEmbeddingData.mono {Γ} {u : _ → Fin r → ℂ} (h : ModularEmbeddingData F D B Γ k u) : ModularEmbeddingData G D B Γ k u :=
  ⟨⟨subgroup_bound_mono h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.coordForm, h.sep⟩
theorem SubFamilyStable.mono (h : SubFamilyStable F) : SubFamilyStable G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem BoundedIrreducibleDecomposition.mono (h : BoundedIrreducibleDecomposition F) : BoundedIrreducibleDecomposition G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨isBoundedDatum_mono3 (a j).1 (f _), (a j).2.1, rational_matrix_bound_mono (a j).2.2.1 (f _), rational_matrix_bound_mono (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem CongruenceLiftFixingCentralizer.mono (h : CongruenceLiftFixingCentralizer F) : CongruenceLiftFixingCentralizer G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨subgroup_bound_mono u.1 (f _), u.2⟩
theorem BoundedContractingStabilizers.mono (h : BoundedContractingStabilizers F) : BoundedContractingStabilizers G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨rational_matrix_bound_mono u.1 (f _), rational_matrix_bound_mono u.2.1 (f _), u.2.2⟩
omit f in
theorem preliminary_consequence_iterate (g : MonotoneWithAckermannLowerBound F) (h : AdaptedPolynomialBasis F) (j : ℕ) : AdaptedPolynomialBasis F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := ground_iterate_mono_index g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (isBoundedDatum_mono3 s (ground_iterate_mono_index g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => congruence_generation_mono ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem BoundedFormData.mono (h : BoundedFormData F D R) : BoundedFormData G D R' := ⟨isBoundedDatum_mono3 h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.growthBound_scale B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => congruence_generation_mono (h.gen B (l.trans b) M m) (f _)⟩
theorem HasCoordinateColumns.mono (h : HasCoordinateColumns F D R) : HasCoordinateColumns G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem Has2.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (Vec2 D.n ℝ → Fin r → ℂ) → Prop} (h : Has2 F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    Has2 G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end PureShimuraBounds2.ThetaCoordinateBounds
