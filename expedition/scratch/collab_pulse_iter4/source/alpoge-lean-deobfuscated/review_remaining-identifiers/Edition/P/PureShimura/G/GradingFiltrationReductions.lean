/- Reading edition
Studies weight filtrations defined by an ad-semisimple element, lifting filtration bounds
and finding a grading element inside an ideal, then assembles reduction data and centred
characteristic polynomial representatives.
-/

import P.PureShimura.J.JordanDecompositionAndIdeals
import P.PureShimura.C.CharacteristicPolynomialPairingStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A.K
open Matrix PureShimura2.L Module Polynomial
open PureShimura2.GeometricPointStabilizers (centralizerSet wt integerAdjointEigenspaceSum lieNormalizer SupportingConsequences center2 IsOptimalLieSubalgebra ReductionDataExists CharpolyMatchesInCentralizer)
open Algebra (adjoin)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {A M N : SquareMatrix n K} {V W I subalg : centralizerSet n K} {a b c s h u v w x y z : Vec2 n K}
  {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
theorem lift (G : ℤ → centralizerSet n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ FrameworkConditions L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, hWidthBound, hEntryBound20⟩ := weightSum_le_of_eigen ((FrameworkConditions L h (k - 1 ≤ ·)).map (bracketBilin L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (mem_weightSum_of_eigen (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show bracketBilin L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace hEntryBound20 : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := hEntryBound20
    rw [← sub_add_cancel v w]
    exact add_mem (mem_weightSum_of_eigen le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -hEntryBound20)) hWidthBound
omit [CharZero K] in
theorem ad_mulVec_sub_smul_mem_succ {k : ℤ} (m : v ∈ FrameworkConditions L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ FrameworkConditions L h (k + 1 ≤ ·) :=
  weightSum_le_of_eigen ((FrameworkConditions L h (k + 1 ≤ ·)).comap (bracketBilin L h - (k : K) • LinearMap.id (R := K) (M := Vec2 n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show bracketBilin L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (mem_weightSum_of_eigen t g)]) m
variable (L h) in
theorem exists_projector_zero_weight : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ FrameworkConditions L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ FrameworkConditions L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ FrameworkConditions L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := consequence_of_common_and_shared L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨ad_eq_zero_of_zero_weight (fun _ => And.right) (p2 _ x m).1, weightSum_mono (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from weightSum_le_of_eigen ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (weightSum_le_of_eigen ⊥ (fun i t => by omega) (p2 (· = 0) y (mem_of_ad_kernel rfl e)).2)).symm
include hIndexJ
theorem exists_grading_element_in_ideal (i : IsAdStable L I) (d : extendedDegree (ad L K a)) (haMem14 : a ∈ I) (f : integerAdjointEigenspaceSum L h = ⊤) (m : a ∈ FrameworkConditions L h (0 ≤ ·)) : ∃ h' ∈ I, integerAdjointEigenspaceSum L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, FrameworkConditions L h (k ≤ ·) ⊓ I ≤ FrameworkConditions L h' (k ≤ ·) := by
  obtain ⟨M, m1, rho_inv_mul_rho⟩ := d.exists_iterated_contraction
  have u : M *ᵥ ad L K a *ᵥ h ∈ FrameworkConditions L h (1 ≤ ·) := diagonal_equalizer_stable m1 (fun v => bracket_mem_weightSum_add (fun i j s t => by omega) m) _ (by
    rw [ad_mul_vec_antisymm]; simpa using ad_mulVec_sub_smul_mem_succ m)
  obtain ⟨h', h1, h2⟩ := exists_ideal_projection hIndexJ i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_sub, (h2 w t).2]
  obtain ⟨l, g⟩ := eigenspace_eq_bot_of_large (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => FrameworkConditions L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, ad_sub, sub_mulVec, sub_right_comm]
      exact sub_mem (ad_mulVec_sub_smul_mem_succ t.1) (bracket_mem_weightSum_add (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => mem_fullWeight_iff.2 ?_, (e a haMem14).trans (ad_swap_eq_zero (rho_inv_mul_rho h).1), k⟩
  obtain ⟨w, hWidthBound, hEntryBound20⟩ := exists_ideal_projection hIndexJ i v
  rw [← sub_add_cancel v w]
  exact add_mem (mem_of_ad_kernel trivial (ad_swap_eq_zero (hEntryBound20 h' h1).2)) (weightSum_mono (fun _ _ => trivial) (k (-l) ⟨weightSum_le_of_eigen _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => mem_weightSum_of_eigen t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (mem_weightSum_true f w), hWidthBound⟩))
omit hIndexJ
theorem reduction_data_exists : ReductionDataExists := by
  rintro n L K _ _ _ I ⟨J, hIndexJ⟩ hI subalg lt a haMem14 s - sp hAux
  have i := normalizer_eq_top_iff_ideal.1 hI.prop.2
  have d := diagonalizable_of_separable_minpoly sp
  have hStep := exists_semisimple_component hIndexJ i d lt.le haMem14 hAux (s a haMem14)
  have ta : ∀ t ∈ adjoinCentralizer L I a, ad L K a *ᵥ t = 0 := fun s m => ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ m.2 (ad_mulVec_self a))
  have hAdClosed : ∀ x ∈ subalg ⊔ adjoinCentralizer L I a, ∀ y ∈ subalg ⊔ adjoinCentralizer L I a, ad L K x *ᵥ y ∈ subalg := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ad_eq_zero_of_mem_adjoin hIndexJ g.2 (ta u k), add_zero, ad_mul_vec_antisymm x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (diagonal_equalizer_stable k.2 (s a haMem14) x e))) (diagonal_equalizer_stable g.2 (s a haMem14) y f)
  have l1 : subalg ≤ subalg ⊔ adjoinCentralizer L I a := le_sup_left
  have hLeSup : adjoinCentralizer L I a ≤ subalg ⊔ adjoinCentralizer L I a := le_sup_right
  have hSupLeI : subalg ⊔ adjoinCentralizer L I a ≤ I := sup_le lt.le inf_le_left
  have hSupSpan : subalg ⊔ adjoinCentralizer L I a = subalg ⊔ Submodule.span K (center2 L I a) := congrArg _ (Submodule.span_eq (adjoinCentralizer L I a)).symm
  generalize subalg ⊔ adjoinCentralizer L I a = H at hStep hAdClosed l1 hLeSup hSupLeI hSupSpan
  have hL1 := fun x e y f => l1 (hAdClosed x e y f)
  obtain ⟨o, weight_one, one_le_two_pow2⟩ := exists_killing_orthogonal_involutive (K := K) hIndexJ
  replace weight_one : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, killingForm2 L x z = 0 := weight_one
  have hInfInvariant : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (weight_one _ _).2 fun y g => neg_eq_zero.1 ((killingForm_ad_skew2 w y x).symm.trans ((weight_one _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, rho_inv_mul_rho⟩ := d.exists_iterated_contraction
  have hDiagStable := fun x e => diagonal_equalizer_stable m1 (hL1 a (l1 haMem14)) x e
  have hDiagStableNorm := fun x e => diagonal_equalizer_stable m1 (hInfInvariant a (hL1 a (l1 haMem14))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (bracketBilin L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (bracketBilin L a) := fun w e f x g => ⟨hInfInvariant w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [base_scale_input, f, show ad L K a *ᵥ x = 0 from g.2, ad_zero, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := exists_grading_element hIndexJ (V := H ⊓ o H) (fun x e => hInfInvariant x (hL1 x e.1)) fun z e => isNilpotent_ad_of_killing_orth hIndexJ (hL1 z e.1) fun w f => by
    have hAdMem : ad L K a *ᵥ w ∈ H := by rw [ad_mul_vec_antisymm]; exact neg_mem (f a (l1 haMem14))
    have z0 := sub_mem e (hDiagStableNorm _ (hInfInvariant a (hL1 a (l1 haMem14)) z e))
    have := derive_indexed_scheme_bound (V := H ⊓ o H ⊓ LinearMap.ker (bracketBilin L a)) (fun x g => nz x (hL1 x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, hEstimate13⟩ := hStep x g.1.1 g.2
      rwa [eq_zero_of_killing_orth_centralizer hIndexJ i d t1 fun u k => by simpa [killing_symm2 t, (weight_one _ x).1 g.1.2 u (hLeSup k)] using hEstimate13 u (hLeSup k), sub_zero] at t2)
      (nz _ (fun x g => by rw [ad_sub, sub_mulVec]; exact sub_mem (f x g) (hL1 _ (hDiagStable _ hAdMem) x g)) (rho_inv_mul_rho w).1) ⟨z0, (rho_inv_mul_rho z).1⟩
    rw [map_sub (killingForm2 L), LinearMap.sub_apply, (weight_one _ _).1 z0.2 _ (hDiagStable _ hAdMem), sub_zero, map_sub, (rho_inv_mul_rho z).2, sub_eq_add_neg, ← killingForm_ad_skew2,
      (weight_one _ _).1 (hDiagStableNorm z e).2 _ hAdMem, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, hHSpec, hComp⟩ := exists_grading_element_in_ideal hIndexJ i d (lt.le haMem14) h1 (h3 a (hInfInvariant a (hL1 a (l1 haMem14))))
  have hg : ∀ x ∈ H, x ∈ FrameworkConditions L h (0 ≤ ·) := fun x e => hComp 0 ⟨h3 x (hInfInvariant x (hL1 x e)), hSupLeI e⟩
  have hPosFramework : ∀ x ∈ H ⊓ o H, x ∈ FrameworkConditions L h (· > 0) := fun x e => hComp 1 ⟨h2 e, hSupLeI e.1⟩
  obtain ⟨π, p1, p2, hPiSpec⟩ := exists_projector_zero_weight L h
  have hProjMem := fun x e => p2 x (hg x e)
  have hProjNonneg : ∀ x ∈ H, π *ᵥ x ∈ FrameworkConditions L h (0 ≤ ·) := fun x e => mem_of_ad_kernel le_rfl (hProjMem x e).1
  have hAdZero : ∀ t ∈ adjoinCentralizer L I a, ad L K h *ᵥ t = 0 := fun t e => ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ e.2 (ad_swap_eq_zero hHSpec))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (one_le_two_pow2 subalg).le ((weight_one _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (hProjMem x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, hLeSup e, hPiSpec b b (hAdZero b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => mem_of_split_adjoin hIndexJ (d.of_dist_le2 e.2) fun u f g => Submodule.subset_span ⟨⟨mem_of_ad_mem_adjoin hIndexJ i e.1 f, mem_adjoin_trans e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨diagonal_equalizer_stable p1 (i h) x (hSupLeI e), End.mem_eigenspace_iff.2 ((hProjMem x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (hSupLeI k)
      rwa [mulVecLin_apply, hPiSpec y y (by rw [← t]; exact (hProjMem w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, hUSpec⟩ := exists_ideal_projection hIndexJ i z
    obtain rfl := eq_zero_of_central_in_ideal hIndexJ i u1 fun y k => ad_swap_eq_zero (killing_nondegenerate_on_ideal hIndexJ i _ (i y u u1) fun w t => by
      have := (hUSpec _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, killing_symm2, (weight_one _ z).1 g _ (hAdClosed y (ih y k) w (ih w t)), zero_sub, ← killingForm_ad_skew2] at this)
    simpa using (hUSpec x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, hL1 x e y f, hPiSpec _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [base_scale_input, (hProjMem x e).1, (hProjMem y f).1, ad_zero, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← ad_sub, ← mulVec_sub]
    exact add_mem (bracket_mem_weightSum_add (fun i j s t => by omega) (hProjMem x e).2 (hg y f)) (bracket_mem_weightSum_add (fun i j s t => by omega) (hProjNonneg x e) (hProjMem y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, hSupSpan.le e, _, neg_mem (hProjMem x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine hPiSpec x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine hPosFramework x ⟨e, (weight_one _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, killing_eq_zero_of_weights_nonzero_sum (fun i j s t => by omega) (hg y g) (hProjMem x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, killing_eq_zero_of_weights_nonzero_sum (fun i j s t => by omega) (hProjMem y g).2 (hProjNonneg x e), zero_add, zero_add, killing_symm2]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (hDiagStable _ (hL1 a (l1 haMem14) x e))
    obtain ⟨t, t1, -, hEstimate13⟩ := hStep _ x0 (rho_inv_mul_rho x).1
    have hPosRel := fun v => bracket_mem_weightSum_add (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 haMem14))
    have := diagonal_equalizer_stable m1 hPosRel _ (hPosRel _ (hProjMem x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, hPiSpec x t (hAdZero t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (hPosFramework _ ⟨sub_mem x0 (hLeSup t1), (weight_one _ _).2 hEstimate13⟩) this)]

theorem hKernelStep : GeometricPointStabilizers.CentredCharpolyRepresentatives := by
  rintro n L K _ _ _ I ⟨J, hIndexJ⟩ - subalg a haMem14 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : SameCharpolyInReps L (b + u) b := sameCharpoly_of_positive_shift (mem_weightSum_of_eigen le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have hSMem := s a ((tor a).1 ⟨haMem14, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, hEstimate13⟩ := reg2 hIndexJ (diagonalizable_of_separable_minpoly sp)
  obtain ⟨c, c1, c2, hCSpec⟩ := exists_jordan_semisimple_part hIndexJ b
  obtain ⟨t', r1, r2, hTSpec⟩ := reg2 hIndexJ c2
  have hDiagC := diagonal_equalizer_stable c1 (s b m)
  have hNilC := ad_eq_zero_of_mem_adjoin hIndexJ c1 (ad_mulVec_self b)
  have c0 := ad_eq_zero_of_mem_adjoin hIndexJ r1 (ad_mulVec_self c)
  obtain ⟨w, hWidthBound, hEntryBound20⟩ := exists_scaled_trace_projection s nd hDiagC
  have hNilpotent : IsNilpotent (ad L K (c - w)) := isNilpotent_ad_of_killing_orth hIndexJ (N := V) (fun x e => by rw [(hEntryBound20 x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, hYMem, y2⟩ := exists_scaled_trace_projection s nd e
    have := killing_eq_zero_of_nilpotent (x := z - y) (by rw [mulVec_sub, (y2 b m).2, ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ c1 (ad_swap_eq_zero (y2 b m).2)), sub_self]) hCSpec
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show killingForm2 L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, killing_symm2 y, (hEntryBound20 y hYMem).1, map_sub, this, (y2 w hWidthBound).1, sub_self, add_zero]
  obtain ⟨o, weight_one, one_le_two_pow2⟩ := exists_killing_orthogonal_involutive (K := K) hIndexJ
  replace weight_one : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, killingForm2 L x z = 0 := weight_one
  obtain ⟨π, -, p2, -⟩ := exists_projector_zero_weight L t'
  obtain ⟨x, ⟨x1, hX2⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((one_le_two_pow2 (V ⊓ FrameworkConditions L t (0 ≤ ·) ⊔ V ⊓ FrameworkConditions L t' (· > 0))).le ((weight_one _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := exists_killing_orthogonal_projection V nd z
      replace g : ∀ x ∈ V, killingForm2 L z x = killingForm2 L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((killing_symm2 z x).trans ((weight_one _ z).1 e x k'))
      have n1 := ad_nilpotent_of_positive_weights (traceOrthogonal t2 nd (diagonal_equalizer_stable t1 hSMem) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, weightSum_mono (fun i j => by omega) j⟩))
      obtain ⟨hP2Left, hP2Right⟩ := p2 v (traceOrthogonal r2 nd (diagonal_equalizer_stable r1 hDiagC) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, weightSum_mono (fun i j => by omega) j⟩))
      have := (hEntryBound20 v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w hWidthBound, killing_symm2, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, killing_eq_zero_of_weights_nonzero_sum (p := (· = 0)) (fun i j s t => by omega) (mem_of_ad_kernel rfl c0) hP2Right,
        killing_eq_zero_of_nilpotent (hTSpec _ hP2Left) (isNilpotent_iff_charpoly_eq_pow.2 ((sameCharpoly_of_positive_shift (mem_of_ad_kernel le_rfl hP2Left) hP2Right).ad.symm.trans (isNilpotent_iff_charpoly_eq_pow.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := exists_projector_zero_weight L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨diagonal_equalizer_stable p1 (diagonal_equalizer_stable t1 hSMem) x x1, hEstimate13 _ (p2 x hX2).1⟩, s0.trans ((sameCharpoly_of_nilpotent_commuting hIndexJ hNilC hCSpec).trans
    ((sameCharpoly_of_positive_shift (y := c - y) (mem_of_ad_kernel le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((sameCharpoly_of_nilpotent_commuting hIndexJ (ad_swap_eq_zero (by
      rw [← sub_add_cancel (c - y) x, ad_add, add_mulVec, ad_mulVec_self, sub_sub, add_comm y, (hEntryBound20 x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (sameCharpoly_of_positive_shift (mem_of_ad_kernel le_rfl (p2 x hX2).1) (p2 x hX2).2))))⟩

end PureShimura2.LT.A.K
