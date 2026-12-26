/- Reading edition
Gives an explicit polynomial level bound for meets of joins of compatible subspaces,
bounded integer spanning sets for graphs and products, and assembles product and theta
bounds into kernel and homomorphism bounds.
-/

import P.PureShimura.H.HeightBoundedSubspaceDescent
import P.PureShimura.P.ProductDatumSubspaceLevels
import P.PureShimura.M.MainReductionAssembly
import P.PureShimura.K.KernelBoundFromMinimalSubspaces

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Top.ProductDatumLevels
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.TranscendenceData PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
theorem sup_inf_level_bound_explicit {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) {E : Datum2} (z : PureShimuraBounds2.Setup6.SizeAtMost2 E rankBound3) {q : ℕ} (_ : q ≤ rankBound3) (gatherAt : PureShimuraBounds2.EffectiveBounds3.boundedReductionFamily E q) {N₀ : ℕ}
    (_ : N₀ ≤ PureShimuraBounds2.A 80 rankBound3) : ∀ y (A B G H : RationalSubspace E.n) X,
    (∀ U ∈ [A, B, G, H], E.TorsionMatrixCompatibility U y ∧ ∃ N ≤ X + N₀, E.PrimePowerOrbitLocalSpec U N) → E.TorsionMatrixCompatibility ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ PureShimuraBounds2.A 95 rankBound3, E.PrimePowerOrbitLocalSpec ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := gatherAt
  obtain ⟨a, _, ha⟩ := integral_descent_of_height_bounds E rankBound3 exists_model_with_given_periods z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds2.A 95 rankBound3 := fun X => by repeat' first | exact PureShimuraBounds2.Ackermann2.self_le_shifted_ack_pow exists_model_with_given_periods | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.up ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Ackermann2.auxWidth exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.mul_le_shifted_ack_pow exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.cartan_form_lie_y exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], SpannedByBounded (U.map (castMap2 γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (EffectiveHeightBounds4.span_and_projection_of_witness (h1 P hP).1 _ _ N r (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1 (PrimeFiltrationFamily.projection_level_map_aut g d)).1 (by gcongr)
  have hInvCancel : ∀ x, (castMap2 γ⁻¹).mulVecLin ((castMap2 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (cast_integral_matrix_inv_products (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (sup2 (sup2 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective hInvCancel)] at s'
  obtain ⟨N, nb, down2⟩ := (ha _ _ s').1 _ (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  have := PrimeFiltrationFamily.projection_level_map_aut (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 down2
  rw [← Submodule.map_comp, show (castMap2 γ⁻¹).mulVecLin ∘ₗ (castMap2 γ).mulVecLin = LinearMap.id from LinearMap.ext hInvCancel,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem top_spannedBySmall_one {n : ℕ} : SpannedByBounded (⊤ : RationalSubspace n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [matrixCentralizer, Pi.single_apply] <;> split_ifs <;> simp
theorem abs_concat_le {n n' : ℕ} {a : Vec2 n ℤ} {a' : Vec2 n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |hJT a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (hIdem4 n n').surjective i <;> rw [concat_apply_equiv]
  exacts [h i, h' i]
theorem map_compatibility {n X Y : ℕ} {D D' : Datum2} {U : RationalSubspace n} (f : Vec2 n ℚ →ₗ[ℚ] Vec2 D.n ℚ × Vec2 D'.n ℚ) (h : SpannedByBounded U X) (k : ∀ a : Vec2 n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : Vec2 D.n ℤ) (b' : Vec2 D'.n ℤ), d ≠ 0 ∧ d • f (matrixCentralizer a) = (matrixCentralizer b, matrixCentralizer b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    SpannedByBounded (blockProjectionMatrix (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (indicator2 h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, hJT b b', (castVec_concat b b').symm, abs_concat_le v v'⟩
theorem cast_zero3 {n : ℕ} : matrixCentralizer (0 : Vec2 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem nonarchimedean_row_spans {R : ℕ} {D D' : Datum2} (s : PureShimuraBounds2.isBoundedDatum D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : PureShimuraBounds2.ReducedFourVertexData R α) {T : RationalSubspace D'.n} (t : SpannedByBounded T (PureShimuraBounds2.A 9 R)) :
    SpannedByBounded (blockProjectionMatrix α.mulVecLin.graph) (PureShimuraBounds2.A 40 R) ∧ SpannedByBounded (blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod T)) (PureShimuraBounds2.A 40 R) ∧
      SpannedByBounded (blockProjectionMatrix ((D.lieCenter (LinearMap.ker α.mulVecLin)).prod (⊥ : RationalSubspace D'.n))) (PureShimuraBounds2.A 40 R) := by
  have exists_model_with_given_periods := s.1
  choose β b1 b2 using fun i j => PureShimuraBounds2.Ackermann2.exists_bounded_int_eq_factorial_mul (q i j)
  have hFactNe : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : Vec2 D.n ℚ) i, x ⬝ᵥ matrixCentralizer (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, matrixCentralizer, b1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := integral_descent_of_height_bounds D R exists_model_with_given_periods (PureShimuraBounds2.Ackermann2.size_at_most_of_bounded_datum s)
  obtain ⟨c, _, hc⟩ := span_bound_of_cutout_bound exists_model_with_given_periods s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨map_compatibility _ top_spannedBySmall_one fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, hFactNe, ?_, fun i => ?_, fun i =>
    (rowSchedule l (b2 i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))⟩, map_compatibility _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, cast_zero3]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (PureShimuraBounds2.Setup6.up le_rfl))⟩, map_compatibility _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 b2,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, cast_zero3]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [matrixCentralizer]) (funext fun i => (e (matrixCentralizer x) i).symm.trans (by simp [matrixCentralizer, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, hFactNe, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem compatibleLift_of_productBound (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (relation_consequence_of_bounds : PureShimuraBounds2.Ackermann2.MinimalSubspaceSpanBound) (pd : PureShimuraBounds2.Ackermann2.boundedProductDatum) : PureShimuraBounds2.Ackermann2.compatibleLiftFromProductBound := fun D D' α z R s s' sα sz ignoreExtra gatherAt => by
  have hBoundApplied := relation_consequence_of_bounds D' R z s.1 s'.2.1.1 sz ignoreExtra.lieCenter.2
  have hAdConj : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, ignoreExtra.lie, mulVec_mulVec]
  have hPartnerMem : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.partner z := mem_real_span_iff_rho_add_central.1 (mem_realSpan_sInf_iff.2 fun _ => And.right)
  have hPartnerComm : ∀ t ∈ D'.partner z, ∀ t' ∈ D'.partner z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    ignoreExtra.lieCenter.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.partner z ≤ D'.lieCenter (LinearMap.range α.mulVecLin) := sInf_le ⟨lieCenter_isSub, mem_center_span_of_ad_eq_zero (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← realMatrix_mulVec_cast, mulVec_mulVec, ignoreExtra.lieCenter.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.partner z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_centralizer_iff2.1 (l a) _ ⟨x, rfl⟩
  generalize D'.partner z = T at hPartnerMem hPartnerComm cm hBoundApplied
  have b2 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, cm x t' b, hPartnerComm t a t' b, ad_mul_vec_antisymm t, cm x' t a, hAdConj, neg_zero, add_zero,
      add_zero, add_zero]
  have hPhiAffine : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (realMatrix α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← functional_comp_realMatrix_mulVec]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have hXGood : ∀ y ∈ D.X, D.IsAdmissibleExtension (D.lieCenter K) y := fun y h => ⟨h, lieCenter_isSub, mem_center_span_of_ad_eq_zero fun x hx => ignoreExtra.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix α.mulVecLin.graph) (hJT y (realMatrix α *ᵥ y + z)) ∧
      (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod T)) (hJT y (realMatrix α *ᵥ y + z)) ∧
      (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix ((D.lieCenter K).prod (⊥ : RationalSubspace D'.n))) (hJT y (realMatrix α *ᵥ y + z)) := fun y h => by
    have h' := ignoreExtra.mem y h
    refine ⟨compat_product_of_stable h h' (fun p a q b => ?_) fun q b φ => ?_, compat_prod_of_compat (PrimeFiltrationFamily.bot_compatible h) (compat_iff.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), compat_prod_of_compat (compatible_of_admissible (hXGood y h)) (PrimeFiltrationFamily.bot_compatible h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (hAdConj _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, hPhiAffine]; simpa only [add_zero, mulVecLin_apply] using b2 (φ ∘ y) q.1 _ (hPartnerMem φ) 0 T.zero_mem
    · rw [hPartnerComm t a t' b]; exact zero_mem _
    · rw [hPhiAffine, ad_add, add_mulVec, cm _ t a, hPartnerComm _ (hPartnerMem φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have exists_model_with_given_periods := sp.1
  obtain ⟨a, _, ha⟩ := integral_descent_of_height_bounds _ _ exists_model_with_given_periods (PureShimuraBounds2.Ackermann2.size_at_most_of_bounded_datum sp)
  obtain ⟨t1, t2, hAdSumZero⟩ := nonarchimedean_row_spans s sα hBoundApplied
  have : PureShimuraBounds2.A 40 R ≤ PureShimuraBounds2.A 39 (PureShimuraBounds2.A 1 R) := (PureShimuraBounds2.Setup6.A_comp_eq_add (j := 39) (k := 1)).ge
  have u : (PureShimuraBounds2.A 40 R + 2) ^ a ≤ PureShimuraBounds2.A 50 (PureShimuraBounds2.A 1 R) := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  obtain ⟨firstBound, b1, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, hN2Scaled, d2⟩ := (ha _ _ t2).1 _ neg_one_zpow_mul_self3
  obtain ⟨thirdBound, hIndexCardLe, d3⟩ := (ha _ _ hAdSumZero).1 _ hSubLe7
  have hk := sup_inf_level_bound_explicit exists_model_with_given_periods lv map_arithmeticAction2 (PureShimuraBounds2.Ackermann2.size_at_most_of_bounded_datum sp) (PureShimuraBounds2.Setup6.standardProductBasis le_rfl) gatherAt (PureShimuraBounds2.Setup6.up (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods (b1.trans u) (hN2Scaled.trans u)) (PureShimuraBounds2.Setup6.up (hIndexCardLe.trans u))))
  clear b1 hN2Scaled hIndexCardLe u ha
  refine ⟨_, (PureShimuraBounds2.Setup6.A_comp_eq_add (j := 95) (k := 1)).le.trans (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7⟩ := no y h
  let U := D.lieCenter K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact b2 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have hYGood : D.IsAdmissibleExtension U y := ⟨h, fun x hx x' hx' => ⟨lieCenter_isSub x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 (hXGood y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (hPhiAffine φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (mem_real_span_iff_rho_add_central.1 a1.2.2 φ)) (Submodule.mem_sup_right (hPartnerMem φ))⟩⟩
  have e : (blockProjectionMatrix α.mulVecLin.graph ⊔ blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod V) ⊔ blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod T)) ⊓ blockProjectionMatrix ((D.lieCenter K).prod ⊥) =
      blockProjectionMatrix (U.prod ⊥) := by
    rw [blockProjection_sup, blockProjection_sup, blockProjection_inf]
    refine congrArg blockProjectionMatrix (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := compat_prod_of_compat (compatible_of_admissible hYGood) (PrimeFiltrationFamily.bot_compatible a1.1)
  rw [← e] at o
  obtain ⟨N, nb, down2⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, firstBound, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨compat_prod_of_compat (PrimeFiltrationFamily.bot_compatible h) (compatible_of_admissible a1), N', by omega, level_bot_prod_of_level d⟩, List.forall_mem_cons.2 ⟨⟨neg_one_zpow_mul_self3, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨hSubLe7, thirdBound, by omega, d3⟩⟩⟩⟩) o
  rw [e] at down2
  refine ⟨N, ⟨U, hYGood, fun x hx x' hx' => ?_, level_fst_of_level_prod down2⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.partner (realMatrix α *ᵥ y + z) ≤ (D.partner y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (admissible_minimal_subspace h).2.1 m hm m' hm', (b2 m m' t ht t' ht').symm⟩,
    mem_real_span_iff_rho_add_central.2 fun φ => hPhiAffine φ y ▸ Submodule.add_mem_sup ⟨_, mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace h).2.2 φ, rfl⟩ (hPartnerMem φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (lieCenter_isSub x hx.1 x' hx'.1) ((sInf_le (hXGood y h).2 : D.partner y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine PrimeFiltrationFamily.trace_form_nondegenerate (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩ trivial fun v _ => ?_
  rw [killing_eq_trace_ad_mul]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm w, neg_eq_zero]
  refine mem_centralizer_iff2.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [hAdConj, ad_mul_vec_antisymm w, mulVec_neg, hAdConj, f, cm _ t ht, neg_zero, mulVec_zero]
end PureShimura2.Top.ProductDatumLevels
namespace PureShimura2.Top.MainReduction4
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
theorem kernelLevel_proof : PureShimuraBounds2.Ackermann2.kernelLevelFromProductAndThetaBounds := fun pd hDescentInput dg F S g nm hMainReduction re hAuxInput D R s => by
  obtain ⟨D', α, z, U, ignoreExtra, hAlphaSpec, sα, sz, im⟩ := hMainReduction D R s
  obtain ⟨a, a1, ha⟩ := hAuxInput D' U _ hAlphaSpec
  have s' := hAlphaSpec.2.2.choose_spec.1.1
  have l := PureShimuraBounds2.Ackermann2.le_apply_of_ground_relation g
  replace s := PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s (l R)
  replace sz : PureShimuraBounds2.hasBoundedCoords ℝ (F R) z := fun j => sz j.1
  have sp := PureShimuraBounds2.Ackermann2.bounded_datum_mono4 (pd D D' _ s s') ((PureShimuraBounds2.Setup6.up le_rfl).trans (g.le _))
  replace s := PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s (l _)
  replace s' := PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s' (l _)
  replace sz := PureShimuraBounds2.Ackermann2.bounded_coords_mono3 sz (l _)
  replace sα := PureShimuraBounds2.Ackermann2.matrix_height_bound_mono2 sα (l _)
  have exists_singleton_norm_lower_bound : PureShimuraBounds2.logT 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ exists_model_with_given_periods (nm.nm D 3 _ s exists_singleton_norm_lower_bound).r (nm.nm D' 3 _ s' exists_singleton_norm_lower_bound).r (nm.nm D' 3 _ s' exists_singleton_norm_lower_bound).ζ ignoreExtra.mem
    (nm.inducedMap D D' α z 3 3 _ s s' exists_singleton_norm_lower_bound exists_singleton_norm_lower_bound sα sz ⟨ignoreExtra.lie, ignoreExtra.lieCenter, ignoreExtra.mem⟩)
  obtain ⟨c, _, hc⟩ := hDescentInput D D' α z _ (PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s (l _)) (PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s' (l _)) (PureShimuraBounds2.Ackermann2.matrix_height_bound_mono2 sα (l _)) (PureShimuraBounds2.Ackermann2.bounded_coords_mono3 sz (l _)) ignoreExtra (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : PureShimuraBounds2.A 20 (F (F (F R))) ≤ PureShimuraBounds2.A 20 (F (F (F R))) := le_rfl
  have o : ((PureShimuraBounds2.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ PureShimuraBounds2.hxPolar F R := PureShimuraBounds2.Ackermann2.outputMatrix g (i := 3) (show _ ≤ PureShimuraBounds2.A 120 (F (F (F R))) from by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  generalize PureShimuraBounds2.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have hbNonneg : (0 : ℝ) ≤ b := b.cast_nonneg
  have hFinrankNonneg : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura2.Top.MainReduction4
namespace PureShimura2.Top.KernelBound
open Module Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.CoordinateAgreement
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
theorem symplecticGrowth_zero_of_hom {D D' : Datum2} {α} (h : D.Hom D' α) : PureShimuraBounds2.SymplecticGrowth D D' α 0 :=
  have l : D'.partner 0 ≤ ⊥ := sInf_le ⟨(PrimeFiltrationFamily.bot_compatible (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [ad_zero, Matrix.zero_mul], shift_derivation_eq_bot_iff.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem hasBoundedCoords_zero {n R : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 R) : PureShimuraBounds2.hasBoundedCoords ℝ R (0 : Vec2 n ℝ) := fun _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (le_trans (by decide) b)
theorem homogeneous_trans : PureShimuraBounds2.Ackermann2.homomorphismBoundFromThetaPairs := by
  intro dg F S g nm D D' α R s s' q h
  have exists_singleton_norm_lower_bound : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 (F R) := s.1.trans (PureShimuraBounds2.Ackermann2.le_apply_of_ground_relation g _)
  have hc := dg D D' _ _ α 0 _ exists_model_with_given_periods (nm.nm D 3 _ s exists_singleton_norm_lower_bound).r (nm.nm D' 3 _ s' exists_singleton_norm_lower_bound).r (nm.nm D' 3 _ s' exists_singleton_norm_lower_bound).ζ (symplecticGrowth_zero_of_hom h).mem
    (nm.inducedMap D D' α 0 3 3 _ s s' exists_singleton_norm_lower_bound exists_singleton_norm_lower_bound q (hasBoundedCoords_zero s.1) (symplecticGrowth_zero_of_hom h))
  have o : PureShimuraBounds2.A 20 (F R) + 1 ≤ PureShimuraBounds2.hxPolar F R := PureShimuraBounds2.Ackermann2.outputMatrix g (i := 1) (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods (j := 20) le_rfl (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (a := 1) (by decide)))
  generalize PureShimuraBounds2.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, thirdCoeff, -, s, s0, hSBound⟩ := hc y k η a b
  rw [add_zero] at thirdCoeff hSBound
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), thirdCoeff, by positivity, s, s0, fun i => ⟨(hSBound i).1, (hSBound i).2.1,
    fun σ => ((hSBound i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem closed_iff_common_zero_locus : PureShimuraBounds2.Ackermann2.uniformBoundFromThetaSelfPairs := fun cl F S g nm D R s c₀ => by
  have exists_singleton_norm_lower_bound : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.inducedMap D D 1 0 3 3 _ s s exists_singleton_norm_lower_bound exists_singleton_norm_lower_bound (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (K := ℚ) (c := 1) (by simpa) p, PureShimuraBounds2.AlgebraicHeight.bounded_zero3 p]) (hasBoundedCoords_zero s.1)
    (symplecticGrowth_zero_of_hom ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : SquareMatrix D.n ℚ).map _ = 1 from realMatrix_one, one_mulVec]⟩)
  simp only [realMatrix_one, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (PureShimuraBounds2.Ackermann2.le_apply_of_ground_relation g _)) (nm.nm D 3 _ s exists_singleton_norm_lower_bound).r this c₀).imp fun _ h =>
    ⟨fun P m => PureShimuraBounds2.AlgebraicHeight.permutation_expansion_mono (h.1 P m) (PureShimuraBounds2.Ackermann2.outputMatrix g (i := 1) le_rfl), h.2⟩
end PureShimura2.Top.KernelBound
