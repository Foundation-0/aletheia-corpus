/- Reading edition
Defines block diagonal doubling of Siegel matrices and product theta functions, proves the
block extraction identities, and shows local approximation data persists under finite
covers and products.
-/

import P.Shimura.L.LocalCurveTranscendenceLemmas
import P.MixedShimura.H.HomogeneousIdealAndTranslateLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open Matrix Complex Filter Topology PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections PureShimura2.LinearGroup.isChartPlace MixedDatum MixedShimura3.N Metric MvPolynomial
open Siegel2 (CoordinateFamily NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open MixedShimura2 (reindexedBlockDiagonal blockIndexEquiv)
open PureShimura2.N.HeightCounting (point2 pointMap_eq)
variable {g r M : ℕ} {B : MixedDatum g} {α α' β : Type}

def b1 (T : CoordinateFamily (g + g + (r + r))) : CoordinateFamily (g + r) := T.submatrix (blockIndexEquiv g r g r ∘ .inl) (blockIndexEquiv g r g r ∘ .inl)
def b2 (T : CoordinateFamily (g + g + (r + r))) : CoordinateFamily (g + r) := T.submatrix (blockIndexEquiv g r g r ∘ .inr) (blockIndexEquiv g r g r ∘ .inr)
theorem firstBlock_blockDiag (s T : CoordinateFamily (g + r)) : b1 (reindexedBlockDiagonal s T) = s := by ext i j; simp [reindexedBlockDiagonal, b1]
theorem secondBlock_blockDiag (s T : CoordinateFamily (g + r)) : b2 (reindexedBlockDiagonal s T) = T := by ext i j; simp [reindexedBlockDiagonal, b2]
def blockDiagLinear : (CoordinateFamily (g + r) × CoordinateFamily (g + r)) →ₗ[ℂ] CoordinateFamily (g + g + (r + r)) where
  toFun p := reindexedBlockDiagonal p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g r g r).surjective j <;> simp [reindexedBlockDiagonal]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g r g r).surjective j <;> simp [reindexedBlockDiagonal]
open Classical in
def productTheta (θ : CoordinateFamily (g + r) → α → ℂ) (T : CoordinateFamily (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = reindexedBlockDiagonal (b1 T) (b2 T) then 0 else 1) fun i => θ (b1 T) i.1 * θ (b2 T) i.2
theorem componentSections_product {θ : CoordinateFamily (g + r) → α → ℂ} {𝔊 targetSet2} (h : HasThetaParametrization θ 𝔊) (h' : HasThetaParametrization θ targetSet2) : HasThetaParametrization (productTheta θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ targetSet2, T = reindexedBlockDiagonal s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', hAMem, pulledSet, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, blockDiagLinear ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), sumLinear (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ hAMem,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ pulledSet}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.hyPolar _) transpose_zero (h'.hyPolar _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (analytic_comp_reindex _ h.hAnalytic2 (fun _ m => m.1) q m i.1) (analytic_comp_reindex _ h'.hAnalytic2 (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change reindexedBlockDiagonal (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g r g r).surjective j <;>
      simp only [reindexedBlockDiagonal, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := pair_injective e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, hLeMul3⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(hLeMul3 j).1, (hLeMul3 j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change productTheta θ (reindexedBlockDiagonal (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [productTheta, firstBlock_blockDiag, secondBlock_blockDiag, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ reindexedBlockDiagonal (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : LinearGroup.IsProductDatum e)
include q
theorem movesTo_of_product {a b x y x' y'} (u : movesTo E (scaledBoxBudget ℂ e (a, b)) (hJT e x x') (hJT e y y')) : movesTo D a x y ∧ movesTo D' b x' y' := by
  have v := u.2
  rw [combo_concat q, realOp_concat, realOp_concat, block_diag_mulVec_concat, concat_sub, block_diag_mulVec_concat, concat_inj_iff] at v
  exact ⟨⟨((concat_mem_domain_iff q _ _).1 u.1).1, v.1⟩, ((concat_mem_domain_iff q _ _).1 u.1).2, v.2⟩
theorem sections_product (idealUnit : N.domainAutomorphismProperties) {θ : Vec2 D.n ℝ → α → ℂ} {θ' : Vec2 D'.n ℝ → α' → ℂ} {𝔊 targetSet2} (h : IsProductDecomp θ 𝔊) (h' : IsProductDecomp θ' targetSet2) :
    IsProductDecomp (LinearGroup.stateAt e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ targetSet2, y = hJT e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', pulledSet, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, hbNonneg, b1, b2⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (concat_mem_domain_iff q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => blockProduct_movesTo q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have hTransfer := fun ζ m ζ' m' => pointMap_eq idealUnit m0 (blockProduct_isAutomorphism q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, hJT e x₀ x₁, fun ζ => scaledBoxBudget ℂ e (G (f ζ), G' (f' ζ)), concatLinear ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    sumLinear (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ pulledSet}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => forall_sumCombine_iff (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => blockProduct_entries_mem (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => blockProduct_isAutomorphism q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (analytic_comp_reindex _ h.hAnalytic2 (fun _ m => m.1) q m i.1)
        (analytic_comp_reindex _ h'.hAnalytic2 (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (hJT _ (Z (f t)) (Z' (f' t))) * _
    rw [e2_concat q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, hLeMul3, hEvalIff2, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [hTransfer _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans b1⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans b2⟩,
      Sum.rec (fun k => (hLeMul3 k).trans b1) fun k => (v2 k).trans b2, ?_, t _ m.1 _ m.2⟩
    change ‖hJT e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • permutationTags (hJT e _ _)‖ ≤ b
    rw [realOp_concat, smul_concat, concat_add]
    exact (pi_norm_le_iff_of_nonneg hbNonneg).2 (forall_sumCombine_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (hEvalIff2.trans b1))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans b2))
  · rw [hTransfer _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (movesTo_of_product q w).1)) (congrFun (v.1 (movesTo_of_product q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := exists_concat_eq e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (movesTo_of_product q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (movesTo_of_product q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [LinearGroup.stateAt, concat_left_part, concat_right_part, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact hTransfer _ z _ z'⟩
end

def HasZeroEstimate (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ IsAdmissibleExtension (l p) p ∧ SizeAtMost2 (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ pairedLocus (l p') p' ∧ ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, TorsionMatrixCompatibility k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus k p) → HasTranscendenceDegreeAtMost (1 + hFinMod (k ⊓ l p') p) fun t => lexKey (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem HasZeroEstimate.embedInterval {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, HasZeroEstimate Θ β δ ε (𝔊 i)) {targetSet2 : Set (B.P r)}
    (hc : ∀ p ∈ targetSet2, ∃ i, p ∈ 𝔊 i) : HasZeroEstimate Θ β δ ε targetSet2 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := MixedShimura2.N.exists_subset_card_gt_of_cover C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def LevelFunction (PP : Finset (IntGL B.D.n)) (c : ℝ) (p : B.P r) : Prop := MixedShimura2.IsReducedMixedPoint c p.1 ∧ ∃ P ∈ PP, B.D.IntegralChangeOfBasis P c p.2
variable {B₂ : MixedDatum (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def blockDiagonalPair (s p : B.P r) : B₂.P (r + r) := (reindexedBlockDiagonal s.1 p.1, LinearGroup.prob e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem localApprox_of_level (finite_integralChange_cover : integralBaseChangeFinite) (cn : CountingGivesAnalyticCurve) {θ : Vec2 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    HasZeroEstimate (r := r) (stateAt (MixedShimura2.co M) θ) β δ ε {p | LevelFunction PP c p} := by
  choose c' F u v w using fun P => finite_integralChange_cover g r B P c hc
  have := fun P => (v P).to_subtype
  exact HasZeroEstimate.embedInterval (fun i : Σ P : PP, F P => show HasZeroEstimate _ _ _ _ {p | IntegralChangeOfBasis i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 routing_lower_bound
theorem localApprox_of_integral_slice {𝔊} (h : IsCovered2 Θ 𝔊) (P : IntGL B.E.n) : HasZeroEstimate Θ β δ ε {p ∈ 𝔊 | MixedShimura2.IsReducedMixedPoint c p.1 ∧ B.E.IntegralChangeOfBasis P c (B.flipFirstBlock p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := exists_bounded_filtration_vector (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : Siegel2.CoordinateFamily (g + r)), MixedShimura2.exists_lift_embedding U T < m ∧ MixedShimura2.periodGraphPairRank U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := SubringCounting.embedInterval (fun i : Fin m × Fin m => left_independent_input_proof (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (targetSet2 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, hImageEq, rfl, hAuxProp, hRAux, hGrowth, hCoordEq⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, hLeMul3, hEvalIff2, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, hLeMul3, hd N _ p n1 u1.2.1 u1.2.2 hLeMul3 hEvalIff2⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := slice_and_transcendence_of_curve a b l1 routing_lower_bound r1 r2 hImageEq hAuxProp hRAux hGrowth fun t m => (hCoordEq t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, hImageEq, rfl,
    fun t m => (hCoordEq t m).1, t2⟩
theorem localApprox_product_levels (finite_integralChange_cover : integralBaseChangeFinite) (product_integralChange_input : integralChangeProduct) (q : LinearGroup.IsProductDatum e) {θ : Vec2 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    HasZeroEstimate (stateAt (productTheta (MixedShimura2.co M)) (LinearGroup.stateAt e θ θ)) β δ ε {z | ∃ s p : B.P r, LevelFunction PP c s ∧ LevelFunction PP c p ∧ z = blockDiagonalPair e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := exists_cover2 (g := g) (r := r) a.G.chart2 a.G.analyticOnNhd_of_differentiableOn hM hc
  choose n' i' targetSet2 hComp10 hComp11 using exists_finite_chart_cover_of_set b.aut b.relfinrank_bounds_of_orbit_card hM b.slice b.rowSchedule b.hSliceRank h3 hθ
  choose 𝒞 s1 s2 using fun P => b.genusBound4 B.D P c hc
  choose Q c' cartanForm_map_one complement_mul_add using fun P P' => product_integralChange_input _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => finite_integralChange_cover _ (r + r) B₂ (Q P P') _ (lt_min hc (cartanForm_map_one P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine HasZeroEstimate.embedInterval (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    localApprox_of_integral_slice a b l1 routing_lower_bound (u i.2.1.1 i.2.1.2) hε (covered b.aut b.relfinrank_bounds_of_orbit_card (componentSections_product (g1 i.1.1) (g1 i.1.2))
      (sections_product q b.aut (hComp10 _ i.2.2.1.1.2) (hComp10 _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, hLeMul3⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, hEvalIff2, u4⟩, d', hdPrimeEq, hdPrimeSpec⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, hjSpec⟩, j', hjPrimeSpec⟩ := And.intro (hComp11 d _ u4) (hComp11 d' _ hdPrimeSpec)
  have m₂ := ((a.l.orbitEquiv g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := complement_mul_add P P' _ _ t t'
  have c0 := lt_min hc (cartanForm_map_one P P')
  obtain ⟨o, hOneLeI1, hThreeLePow⟩ := w P P' (blockDiagonalPair e s p) ⟨m₂.1, (a.G.f.hTangentLift _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.hSubstitutionInput _ Unit _ _ χ (cartanForm_map_one P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, hEvalIff2⟩, j⟩, ⟨⟨d', hdPrimeEq⟩, j'⟩), ⟨o, hOneLeI1⟩⟩), ⟨⟨_, u1, _, hLeMul3, rfl⟩, ⟨_, hjSpec, _, hjPrimeSpec, rfl⟩, m₂⟩, hThreeLePow.1, hThreeLePow.2.2⟩
end MixedShimura3.J
