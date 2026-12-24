/- Reading edition
Combines quantitative height-bounded versions of the auxiliary statements to derive model
Hecke bounds, Frobenius frame transfer, local Frobenius lifts, projector realizations and
adapted valuation estimates with iterated bounds.
-/

import P.PureShimura.E.EffectiveBoundedReductionStatements
import P.PureShimura.F.FrobeniusFixingAlgebraicNumbers
import P.PureShimura.C.CongruenceModuloLevelTransport

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.hwLe
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 PureShimura2.Lattice3.Q
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul)
open PureShimura2.LinearGroup (queryKey congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum)
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace translateWitt)
open SquareMatrix3 (coprimeIntertwinedIsogenySet IsAdmissibleData2)
variable {D : Datum2} {p M : ℕ} {γ : IntGL D.n} {δ β : SquareMatrix D.n ℚ}
theorem model_hecke_bound_of_count_bound {ℱ : ℕ → ℕ} (S : Scheme2) (cn : PureShimuraBounds2.M.HeckeCosetCountBound ℱ) : PureShimuraBounds2.M.ModelHeckeCosetBound ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 hSetup18
  have is := z₀.is
  refine PureShimuraBounds2.M.splitData_mono_imp (cn D c 𝔱 M R hSetup18 z₀.affineLineGrading) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mem_gamma_iff_congruence is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mul_congruence_mem_coset_set b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mem_gamma_iff_congruence is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem level3_frob_frame_transfer_quant {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (progression2 : BoundedWeightEigenbasis) (en : PureShimuraBounds2.M.AlgebraicIdempotentExists ℱ) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S)
    (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (mk : PureShimuraBounds2.M.GaloisActionLevelCongruence ℱ S) (rec : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (levelSubgroupEtaleReduction_holds : PureShimuraBounds2.M.LevelSubgroupEtaleReduction ℱ S) : PureShimuraBounds2.M.Level3FrobFrameTransfer (PureShimuraBounds2.hxPolar ℱ) S := by
  rintro D c 𝔱 _ T o m R hSetup18 z₀ rfl
  obtain ⟨M0, hCubeMul, is, -⟩ := z₀.to_combined_input
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨x₀, rfl, xs⟩ := (exists_model_with_given_periods D _ 3 T o m R z₀).1 c (progression2 D c 𝔱 hundred_le_lam).1 hSetup18.2.2.1
  have r := xs.embed2
  obtain ⟨E, ev⟩ := exists_effective_reduction_data isGrowth hIdempotentExists e2 eq_zero_of_posDef_conj en exists_model_with_given_periods size2 mk z₀
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (rec D (S.C D) _ 𝔱 R rfl hSetup18).1.2 (levelSubgroupEtaleReduction_holds D _ 𝔱 3 T o m R hSetup18 z₀))
    (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split ev) (special_point_frobenius_fixed isGrowth fieldInput2 toPoint2 z₀.up xs (progression2 D _ 𝔱 hundred_le_lam).1 (PureShimuraBounds2.M.coords_bounded_mono hSetup18.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, hRcCond⟩, ev, fx⟩ δ x y i ty projectiveNumerator hOneLeZ2 pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.size2 N j k
  have F' : BoundedGraphInput v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ projectiveNumerator hOneLeZ2
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_of_mem hp ev.hStep16).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← projectiveNumerator] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (coordinate_field_bounds_of_compatible ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (hRcCond N j A k l)
  obtain ⟨γ, d, d'⟩ := (mem_gamma_iff_congruence is).1 b.1
  obtain ⟨γ', f, f'⟩ := (mem_gamma_iff_congruence is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (pow_pos hp.pos j)
  have hOneLeZ2 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, hY2Prop, n₂, c⟩ := (correspondenceOfDatum (S.C D)).tot _ σ _ _ u₀ hOneLeZ2 (Dvd.intro _ rfl) n₀ _ (pr_mem_domain3 (g • y))
  obtain ⟨β, q, rfl, c'⟩ := exists_congr_relating_targets n₂ (pr_smul_eq_arithmeticAction d' y ▸ galoisData_translate_by_congruence n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mem_of_congruence_level ev.P ev.i l) _ x₂ hY2Prop n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (termModel.ev_mem (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := exists_gamma_lift_of_congruence is q
  have e : queryKey β.1 * o.mat δ * queryKey γ.1 = queryKey (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, intMatrixToRat_mul, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.exists_model_with_given_periods N j A k l (hRcCond N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.stabilizer_proj_eq_of_cond_indep] using sameValue_smul_of_mem_gamma L r cg⟩
  rw [pr_smul_eq_arithmeticAction r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← rational_action_mul, ← rational_action_mul, e] at sp
  have hEvalProp := agree_mul_congruence_right ev.P ev.i γ d (agree_trans ev.P ev.i (agree_intMatrix_mul_left ev.P ev.i β.1 rc) (intMatrixToRat_mul β.1 _ ▸ agree_of_congr_mul_pow ev.P ev.i (sameValueAt_symm
    (sameValueAt_trans (c' _ z0) (sameValueAt_mul2 congr_refl2 (sameValueAt_trans (action_entry_compatible n₂ _ _ hOneLeZ2 (Dvd.intro_left _ rfl)) (sameValueAt_trans (sameValueAt_of_dvd (Dvd.intro_left _ rfl) c)
      (sameValueAt_symm (action_entry_compatible n₀ _ _ hOneLeZ2 (Dvd.intro_left _ rfl))))))))))
  rw [← intMatrixToRat_mul, Units.inv_mul_cancel_right, e] at hEvalProp
  exact ⟨_, mul_mem q f, by rwa [← mulVec_castInt_eq, ← rational_action_mul], (agree_iff_eqv_and_adapted ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (action_entry_compatible n)).1 hEvalProp⟩
theorem local_frob_lift_quant {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (inducedMap : GoodReductionBound2) (n1 : hNPos4) (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (hb : PureShimuraBounds2.M.ModelHeckeCosetBound ℱ S) (hbMem : PureShimuraBounds2.M.AdaptedValuationEstimates ℱ S) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S)
    (mulVec_mem2 : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) : PureShimuraBounds2.M.LocalFrobLiftFromOrbit (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r hSetup18 rec shifted_power_root_bound _ den
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have := hSetup18.1.2.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨Δ, -, hDelta24, -⟩ := (size2 D C M T o m R z₀).1 r M ⊤
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and den (PureShimuraBounds2.M.splitData_and (hb D C M T o m R z₀ c 𝔱 hSetup18) (hbMem D C M T o m R z₀ c 𝔱 hSetup18 rec))) (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and
    (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_preserves_relation al z₀.eq hSetup18.1) (mulVec_mem2 D C M T o m R z₀)) (PureShimuraBounds2.M.valData_and (exists_model_with_given_periods D C M T o m R z₀).2 (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_valid_act isGrowth R D.n shifted_power_root_bound.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, hbMem⟩, ⟨rowSchedule, mulVec_mem2⟩, exists_model_with_given_periods, al⟩ δ x I τ ty projectiveNumerator mem_roots_map_of_eval_eq_zero height_bound_of_offdiag
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, projectiveNumerator, action_mem_of_fixes_torus hundred_le_lam.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.exists_ev_ne_zero (δ • x)
  obtain ⟨Φ, b⟩ := (inducedMap T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (termModel.ev_smul_z s _ i).symm, ← e]
    exact div_mem (mem_roots_map_of_eval_eq_zero i) (mem_algebraicClosure_iff.2 (by simpa only [ev_rho, inv_inv] using termModel.isAlgebraic_ev mem_roots_map_of_eval_eq_zero (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p exists_model_with_given_periods.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm height_bound_of_offdiag mem_roots_map_of_eval_eq_zero (den Δ x hDelta24 projectiveNumerator height_bound_of_offdiag.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((hDelta24 η).1 l).1
  have q := coprime_of_mem hp (pow_mem6 al j)
  have k := mulVec_mem2 rowSchedule _ q (.inl (pow_mem6 al j))
  obtain ⟨η', h', a⟩ := hbMem δ η x _ ty projectiveNumerator mem_roots_map_of_eval_eq_zero q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 height_bound_of_offdiag.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem assembled_statement_quant {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hInjective28 : GoodPointStatement) (ub : UniformBounds2) (fg : FrobeniusCongruenceOrbitLift) (compatibility_of_successive_data : Level3OrbitRelationCriterion) (progression2 : BoundedWeightEigenbasis) (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (hb : PureShimuraBounds2.M.ModelHeckeCosetBound ℱ S) (st : PureShimuraBounds2.M.LevelThreeDoubleCosetStability ℱ S)
    (fieldInput2 : PureShimuraBounds2.M.Level3FrobFrameTransfer ℱ S) (rowSchedule : PureShimuraBounds2.M.LocalFrobLiftFromOrbit ℱ S) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (fx : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (mulVec_mem2 : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (rec : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (down2 : PureShimuraBounds2.M.GeneralPrimePowerOrbit ℱ S) :
    PureShimuraBounds2.M.ModThreeReduction (PureShimuraBounds2.hxPolar ℱ) S := by
  rintro D c 𝔱 _ T o m R hSetup18 z₀ rfl
  obtain ⟨M0, hCubeMul, is, -, _⟩ := z₀.to_combined_input
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ PureShimuraBounds2.M.HasBoundedAlgCoords m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (exists_model_with_given_periods D _ 3 T o m R z₀).1 c (progression2 D c 𝔱 hundred_le_lam).1 hSetup18.2.2.1
    obtain ⟨i, n⟩ := m.exists_ev_ne_zero x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (pr_smul2 _ x).trans a, .of_dist_le2 fun l => (termModel.ev_smul_z _ x l).symm ▸
      isGrowth.bounded_mul4 (PureShimuraBounds2.AlgebraicHeight.bounded_inv (b.flagWeights_ev i)) (b.flagWeights_ev l), (termModel.ev_smul_z _ x i).trans (inv_mul_cancel₀ n)⟩
  have mem_roots_map_of_eval_eq_zero := xs.embed2
  obtain ⟨r, -, shifted_power_root_bound, -, progression2, den⟩ := fx.ex (down2 D _ 𝔱 3 T o m R hSetup18 z₀) (ℱ R)
  have := isGrowth.mono progression2
  obtain ⟨Δ, -, hDelta24, -⟩ := (size2 D _ 3 T o m R z₀).1 r 3 ⊤
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and den (rowSchedule D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r hSetup18.up (rec D _ _ 𝔱 R rfl hSetup18).up shifted_power_root_bound (by omega) den.up))
    (PureShimuraBounds2.M.splitData_and (hb D _ 3 T o m R z₀ _ 𝔱 hSetup18) (PureShimuraBounds2.M.splitData_and (st D (S.C D) _ 𝔱 R rfl hSetup18) (fieldInput2 D _ 𝔱 3 T o m R hSetup18 z₀ rfl)))) (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_and
    (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_preserves_relation al rfl hSetup18.1) (mulVec_mem2 D _ 3 T o m R z₀)) (PureShimuraBounds2.M.valData_and (exists_model_with_given_periods D _ 3 T o m R z₀).2 (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_valid_act isGrowth (ℱ (ℱ R)) D.n shifted_power_root_bound.pos))
      (PureShimuraBounds2.M.valData_of_large_primes xs.point2)))))) ?_
  rintro p v hp ⟨⟨⟨den, hDenCond⟩, hb, st, fieldInput2⟩, ⟨rowSchedule, mulVec_mem2⟩, exists_model_with_given_periods, al, pt⟩ δ ty
  obtain ⟨I, τ, height_bound_of_offdiag⟩ := (hInjective28 T m v.V p exists_model_with_given_periods.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := hDenCond δ x I τ ty rfl mem_roots_map_of_eval_eq_zero height_bound_of_offdiag
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => fieldInput2 δ x y i ty rfl z c.1
    (fg T m v.V p exists_model_with_given_periods.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p exists_model_with_given_periods.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (exists_model_with_given_periods.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x hDelta24 rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((hDelta24 η).1 l).1
    have := (((mulVec_mem2 rowSchedule _ (coprime_of_mem hp (pow_mem6 al j)) (.inl (pow_mem6 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).eq_one_of_unit u
    exact valuation_lt_one_of_ne_one (m.ev_mem_of_coords_mem this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, ht2⟩ := (exists_model_with_given_periods.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← pr_smul2 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ ht2 ((f2 _ ht2).1 un)
  obtain ⟨γ, q, e⟩ := (mem_gamma_iff_congruence is).1 a
  replace compatibility_of_successive_data := fun y' => compatibility_of_successive_data D _ 3 T o m M0 hCubeMul is rfl p v _ y' hp ht2
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (compatibility_of_successive_data _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mem_gamma_iff_congruence is).1 (d β l ((compatibility_of_successive_data _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end PureShimura2.hwLe
namespace PureShimura2.hwLe
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 PureShimura2.Lattice3.Q PureShimura2.normProduct.RealRootApproximation
open PureShimura2.LinearGroup hiding k
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace translateWitt ratMatrixToComplex)
open LT.A (ofReal_injective2 ofReal_ad_mulVec bracket_apply)
variable {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {δ : SquareMatrix D.n ℚ}
theorem frobenius_fixes_bounded_algebraic {ℱ : ℕ → ℕ} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) {R} (B : PureShimuraBounds2.ScaleAtLeast65536 R) {a : ℂ} (h₀ : PureShimuraBounds2.flagWeightsSatisfy R a) : PureShimuraBounds2.M.setB (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := isGrowth.selectCoordinateBlock B
  have h := PureShimuraBounds2.M.is_algebraic_of_bounded h₀
  refine PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_mem h₀) (PureShimuraBounds2.M.valData_forall fun b : {b : ℂ // PureShimuraBounds2.flagWeightsSatisfy R b} => PureShimuraBounds2.M.valData_mem (PureShimuraBounds2.AlgebraicHeight.bounded_inv (isGrowth.bounded_sub3 b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := residue_eq_zero_iff10 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (residue_eq_zero_iff8 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (residue_eq_zero_iff8 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := valuation_lt_one_iff5.2 ((valuation_lt_one_iff5.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((valuation_lt_one_iff5.1 this).resolve_right fun z => z (k ⟨σ a, (PureShimuraBounds2.K.everyAtom.algebraic_height_properties R a h₀).2.2.2.1 σ⟩))
theorem galois_fixes_bounded_field {ℱ : ℕ → ℕ} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) {R} (B : PureShimuraBounds2.ScaleAtLeast65536 R) : PureShimuraBounds2.M.ExpansionTermIndex (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ PureShimuraBounds2.M.boundedAlgField R, σ a = a :=
  PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_hypothesis R) (PureShimuraBounds2.M.valData_to_split (PureShimuraBounds2.M.valData_forall fun a : {a : ℂ // PureShimuraBounds2.flagWeightsSatisfy R a} => frobenius_fixes_bounded_algebraic isGrowth B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    PureShimuraBounds2.M.fixes_boundedField_of_generators fun a t => (h ⟨a, t⟩).2 σ k (s _ (PureShimuraBounds2.M.mem_boundedField t) (h ⟨a, t⟩).1)) (max_le (isGrowth.le_apply_self R) le_rfl)
theorem bounded_projector_realization_quant {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (fn : GaloisTransportOfHomomorphisms) (hStabilizer2 : StabilizerFixesCentralizerModLevel) (progression2 : BoundedWeightEigenbasis) (cn : PureShimuraBounds2.M.HeckeCosetCountBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) : PureShimuraBounds2.M.LevelThreeDoubleCosetStability (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D C c 𝔱 R e₀ hSetup18
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have hundred_le_lam := hSetup18.2.1
  have fx := toPoint2.at e₀ hSetup18.1 PureShimuraBounds2.M.logT_three2 (progression2 D c 𝔱 hundred_le_lam).1 hSetup18.2.2.1
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (cn D c 𝔱 3 R hSetup18 PureShimuraBounds2.M.logT_three2) (galois_fixes_bounded_field isGrowth (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, fieldInput2⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mul_congruence_mem_coset_set (mul_congruence_mem_coset_set h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (fieldInput2 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
  have m₁ := galoisData_translate_by_congruence n a
  have m₂ := galoisData_translate_by_congruence n'' (inv_mem a')
  rw [← mulVec_castInt_eq, ← rational_action_mul, ← mul_assoc, (castMatrix_inv_mul_and_mul_inv γ').1, one_mul, rational_action_mul, mulVec_castInt_eq, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (correspondenceOfDatum C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura2.isBoundedMeasurable2.modularAction fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (galois_matrix_commutes_of_fixes_torus hStabilizer2 hundred_le_lam n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using sameValueAt_mul2 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := exists_congr_relating_targets m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := exists_congr_relating_targets n₃ m₂
  replace e₁ := limMatrix_eq_of_congr e₁
  replace e₂ := limMatrix_eq_of_congr e₂
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible n₂) (action_entry_compatible n₃)] at l
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible n) (action_entry_compatible n'')] at li
  simp only [limMatrix_mul, preservesLie_complexify] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, injective_restrict ?_⟩
  rw [← mul_one (ratMatrixToAlgebra β), ← w'.i, ← mul_assoc, ← li, ratEmbed_mul, ratEmbed_mul, ratEmbed_mul, ratEmbed_mul, ← mul_assoc (smooth_hypersurfaces_result u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (smooth_hypersurfaces_result r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (ratMatrixToAlgebra (queryKey γ⁻¹.1)), ← ratEmbed_mul, (castMatrix_inv_mul_and_mul_inv γ).1, ratEmbed_one,
    one_mul, w'.i, mul_one]
end PureShimura2.hwLe
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open LinearGroup (IsCoherentSeq smooth_hypersurfaces_result ratMatrixToAlgebra limMatrix_mul preservesLie_complexify limMatrix_eq_of_congr limMatrix_const_one exists_int_of_limMatrix_eq_rat congr_iff_limMatrix_eq ratCongr_iff_limMatrix_intertwines ratEmbed_mul ratEmbed_one injective_restrict)
theorem adapted_valuation_estimates_quant {ℱ : ℕ → ℕ} {S : Scheme2} (isGrowth : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (fn : GaloisTransportOfHomomorphisms) (ex : SquareMatrix3.ExistsComplexFrobLift) (progression2 : BoundedWeightEigenbasis) (cn : PureShimuraBounds2.M.HeckeCosetCountBound ℱ) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (toPoint2 : PureShimuraBounds2.M.SpecialPointGaloisTriviality ℱ S) (nm : PureShimuraBounds2.M.BoundedDomainPlaneNorm ℱ S) :
    PureShimuraBounds2.M.AdaptedValuationEstimates (PureShimuraBounds2.hxPolar ℱ) S := fun D C M T o m R z₀ c 𝔱 hSetup18 r => by
  obtain ⟨M0, hCubeMul, is, _, -⟩ := z₀.to_combined_input
  have := isGrowth.selectCoordinateBlock hSetup18.1.1
  have b := hSetup18.2.1
  have k := toPoint2.at z₀.eq hSetup18.1 z₀.affineLineGrading (progression2 D c 𝔱 b).1 hSetup18.2.2.1
  have fx : PureShimuraBounds2.M.ExpansionTermIndex (ℱ (ℱ R)) fun p v => ∀ σ, BoundedGraphInput v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ PureShimuraBounds2.M.boundedAlgField (ℱ R), σ a = a :=
    PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_hypothesis (ℱ R)) (PureShimuraBounds2.M.valData_to_split_alias (fieldInput2.smul_up_eq_self (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (PureShimuraBounds2.M.mem_boundedField (nm D C R z₀.eq hSetup18.1 M z₀.affineLineGrading).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and fx (PureShimuraBounds2.M.splitData_gt M)) (PureShimuraBounds2.M.splitData_and r.1.2 (cn D c 𝔱 M R hSetup18 z₀.affineLineGrading)))
    fun p v hp ⟨⟨fx, hundred_le_lam⟩, rc, hh⟩ δ η x d ty e hAevalMem co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 hCubeMul (fx σ s).1
  obtain ⟨z, w, hWProp, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := main_theorem8 fn h mu hWProp
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' hundred_le_lam hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqv_trans (eqv_trans (eqv_conj_of_denominators q (absoluteHeight_iff.1 h').2.2.2.2.1.choose_spec (absoluteHeight_iff.1 h).2.2.2.2.2.choose_spec)
    (eqv_of_intertwining h h' (action_entry_compatible mu) (action_entry_compatible hWProp) l M0)) (eqv_of_same_value g)
  obtain ⟨t, ht⟩ := hVertical (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ hWProp g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inv]
    exact ⟨height_of_eqv_product hp v co h' (admissible_inv h) (hh _ ty).1.1 q, castMatrix_one3 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, admissible_inv_mul h, mul_one]⟩
  · have := m.isAlgebraic_ev hAevalMem (T.ρ η⁻¹ (m.z i))
    rwa [← T.ev_smul_action η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end PureShimura2.hwLe.natSmulCancels
