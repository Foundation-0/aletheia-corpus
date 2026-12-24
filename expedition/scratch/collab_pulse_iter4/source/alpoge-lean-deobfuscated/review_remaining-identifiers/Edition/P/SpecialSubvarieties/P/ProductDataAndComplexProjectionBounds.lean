/- Reading edition
Proves additivity of the Killing pairing on product data, constructs a bounded second
projection and bounds complex predicates under monomial transformations and existential
projection.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.BoundedDatumAssembly
open PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel Matrix
open PureShimuraBounds2 (SymplecticGrowth ScaleAtLeast65536 MonotoneWithAckermannLowerBound coeffBound2)
variable {D D' E E' : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem product_killing_pairing (h : IsProductDatum e) (x y : Vec2 D.n ℚ) (x' y' : Vec2 D'.n ℚ) :
    prob e x x' ⬝ᵥ killingMatrix2 E.L ℚ *ᵥ prob e y y' = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ y + x' ⬝ᵥ killingMatrix2 D'.L ℚ *ᵥ y' := by
  rw [L.killing_eq_trace_ad_mul, L.killing_eq_trace_ad_mul, L.killing_eq_trace_ad_mul, h.1, h.1, block_diag_mul, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, block_diagonal_apply_equiv, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem exists_separating_subspace {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : IsProductDatum e) (h' : IsProductDatum e') :
    ∃ U : RationalSubspace E'.n, E'.Sub U ∧ E'.PrimePowerOrbitLocalSpec U 2 ∧ ∀ a b c, prob e' a (prob e b c) ∈ project2 U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : RationalSubspace E'.n, ∀ a b c, prob e' a (prob e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, SubmoduleModel.baseChangePointMap_inl, SubmoduleModel.baseChangePointMap_inr]⟩
  have o : ∀ {α : Type} (z : Vec2 E'.n α), ∃ a b c, z = prob e' a (prob e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := exists_paired_vector (e := e') z
    obtain ⟨b, c, rfl⟩ := exists_paired_vector (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, block_diagonal_mulVec_pair, h.1, block_diagonal_mulVec_pair, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, matrixCentralizer (prob e' a (prob e b c)) = prob e' (matrixCentralizer a) (prob e (matrixCentralizer b) (matrixCentralizer c)) := fun a b c =>
      (comp_baseChangePointMap Int.cast).trans (congrArg _ (comp_baseChangePointMap Int.cast))
    refine ⟨prob e' (a + b) (prob e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = prob e' (matrixCentralizer a - matrixCentralizer b) (prob e (matrixCentralizer b - matrixCentralizer a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [matrixCentralizer, SubmoduleModel.baseChangePointMap_inl]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [matrixCentralizer, SubmoduleModel.baseChangePointMap_inl, SubmoduleModel.baseChangePointMap_inr] <;> ring, product_killing_pairing h', product_killing_pairing h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.mem_real_span_iff_rho_add_central, comp_baseChangePointMap, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem equivariant_of_intertwining {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, realMatrix α *ᵥ y + 0 ∈ D'.X) :
    SymplecticGrowth D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.partner 0 ≤ ⊥) u), mulVec_zero]
theorem indicator_rat_height_bound {R : ℕ} (b : ScaleAtLeast65536 R) (p : Prop) [Decidable p] : PureShimuraBounds2.flagWeightsSatisfy R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (K := ℚ) (c := 1) (by simpa using this) this, PureShimuraBounds2.AlgebraicHeight.bounded_zero3 this]
theorem realMatrix_one_mulVec (y : Vec2 D.n ℝ) : realMatrix (1 : SquareMatrix D.n ℚ) *ᵥ y + 0 = y := by simp [realMatrix]
theorem exists_bounded_second_projection (h : IsProductDatum e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, SymplecticGrowth E D' α 0 ∧ (∀ R, ScaleAtLeast65536 R → PureShimuraBounds2.ReducedFourVertexData R α) ∧
    ∀ x x', realMatrix α *ᵥ prob e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ prob e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, SubmoduleModel.baseChangePointMap_inr]
  have k' : ∀ x x', realMatrix α *ᵥ prob e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, realMatrix, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), SubmoduleModel.baseChangePointMap_inr]
  refine ⟨α, equivariant_of_intertwining (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ indicator_rat_height_bound b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := exists_paired_vector (e := e) x
    obtain ⟨z, z', rfl⟩ := exists_paired_vector (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, block_diagonal_mulVec_pair, k, k, k]
  · obtain ⟨x, x', rfl⟩ := exists_paired_vector (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open PureShimuraBounds2.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem complex_bound_monomial_product_image (n1 : Fintype.card κ ≤ R) (neg_one_zpow_mul_self3 : Fintype.card ι ≤ R) (hSubLe7 : Fintype.card a ≤ R) (hPeriod2 : Fintype.card c ≤ R) (hPeriod3 : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : coeffBound2 R H) (k : coeffBound2 R G) (k' : coeffBound2 R G') : coeffBound2 (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := equivalenceExtension.scaleOfGrowthBound everyAtom.complex_equivalence_extension g b
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card ι) 0 := ⟨neg_one_zpow_mul_self3⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card a) 0 := ⟨hSubLe7⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card c) 0 := ⟨hPeriod2⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card d) 0 := ⟨hPeriod3⟩
  have : ∀ i k, levelPowerOperator (scaleOfGrowthBound g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) h).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) k).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) k').comp
  exact predicate_bound_at_level (scaleOfGrowthBound g b) 40
theorem complex_bound_exists_right (n1 : Fintype.card κ ≤ R) (hPeriod2 : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : coeffBound2 R G) :
    coeffBound2 (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := equivalenceExtension.scaleOfGrowthBound everyAtom.complex_equivalence_extension g b
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card c) 0 := ⟨hPeriod2⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) k).comp
  exact predicate_bound_at_level (scaleOfGrowthBound g b) 9
end ShimuraComponentBounds.BoundedDatumAssembly
