/- Reading edition
Shows the Hecke-type set is stable under multiplication by principal congruence elements,
bounds valuations of product differences, and assembles the model Hecke and level-three
orbit criteria.
-/

import P.PureShimura.G.GradedValuationAndCosetLemmas
import P.PureShimura.G.GaloisFixedPointsAndLocalCharts
import P.PureShimura.T.TorusEigenbasesAndDiagonalTorsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.hwLe
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 PureShimura2.Lattice3.Q
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul)
open PureShimura2.LinearGroup (queryKey congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum)
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace translateWitt)
open SquareMatrix3 (coprimeIntertwinedIsogenySet IsAdmissibleData2)
variable {D : Datum2} {p M : ℕ} {γ : IntGL D.n} {δ β : SquareMatrix D.n ℚ}

theorem castMatrix_inv_mul_and_mul_inv (γ : IntGL D.n) : queryKey γ⁻¹.1 * queryKey γ.1 = 1 ∧ queryKey γ.1 * queryKey γ⁻¹.1 = 1 :=
  ⟨by rw [← intMatrixToRat_mul, Units.inv_mul, castMatrix_one3], by rw [← intMatrixToRat_mul, Units.mul_inv, castMatrix_one3]⟩
theorem hkBound5 (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (queryKey γ.1) := ⟨one_pos, (exists_denomIso_of_mem_congruence h).choose_spec.2.1, queryKey γ⁻¹.1, (exists_denomIso_of_mem_congruence (inv_mem h)).choose_spec.2.1,
  (castMatrix_inv_mul_and_mul_inv γ).1, (castMatrix_inv_mul_and_mul_inv γ).2, fun i j => by simp⟩
theorem mul_congruence_mem_coset_set (b : β ∈ coprimeIntertwinedIsogenySet D p M δ) (h : γ ∈ D.level2 M) : queryKey γ.1 * β ∈ coprimeIntertwinedIsogenySet D p M δ ∧ β * queryKey γ.1 ∈ coprimeIntertwinedIsogenySet D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (queryKey γ.1) 1 := castMatrix_one3 (n := D.n) ▸ eqv_of_same_value (congr_one_of_mem_congruence h)
  exact ⟨⟨one_mul p ▸ TorusWeightDecomposition.isogeny_trans (hkBound5 h) a, TorusWeightDecomposition.eqv_one_mul q b, d, η, _, c, k, one_mul d ▸ TorusWeightDecomposition.isogeny_trans (hkBound5 h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ TorusWeightDecomposition.isogeny_trans a (hkBound5 h), TorusWeightDecomposition.eqv_one_mul b q, d, _, η', c, one_mul d ▸ TorusWeightDecomposition.isogeny_trans (hkBound5 (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (queryKey _), (castMatrix_inv_mul_and_mul_inv γ).2, one_mul, e]⟩
theorem hbIntegrable : CanonicalHeightsToModelHecke := by
  classical
  intro _ cn D C M T o m M0 hCubeMul is c 𝔱 hundred_le_lam
  refine splitData_mono_imp (cn D c 𝔱 M hundred_le_lam M0 hCubeMul) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mem_gamma_iff_congruence is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mul_congruence_mem_coset_set b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mem_gamma_iff_congruence is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem prod_sub_prod_valuation_lt_one {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (valuation_mul_lt_one_right u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem level3_orbit_relation_criterion_holds : Level3OrbitRelationCriterion := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, hVertical, -, χ⟩ := is.hVertical
  simp only [rational_action_one] at hVertical
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := hVertical y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (termModel.membership_iff.1 pt).2
    obtain ⟨l, l1⟩ := termModel.support_nonempty4 c1
    obtain ⟨i, i0, hiProp⟩ := exists_div_mem_valuationSubring v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (valuation_eq_one_iff6.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := hVertical x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => valuation_eq_one_of_mul_eq_one5 (pt.1 _) (prod_mem fun j _ => hiProp (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := valuation_eq_one_of_sub_lt_one (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have hThetaNeZero : C.θ 3 (o.pr x') i ≠ 0 := fun z => (valuation_eq_one_iff6.1 u1).1 (by obtain ⟨s, h⟩ := hVertical x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i hThetaNeZero] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self hThetaNeZero, Finset.prod_const_one,
        mul_one] at this
      rw [← valuation_mul_of_valuation_eq_one u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (hiProp j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (valuation_eq_one_of_mul_eq_one5 (hiProp _) (prod_mem fun j _ => hiProp _) this).1
    exact ⟨i, ⟨pr_mem_domain3 x, i0, hiProp, A, A1, t⟩, ⟨pr_mem_domain3 x', hThetaNeZero, fun j => by simpa using add_mem (mem_of_valuation_lt_one (f j)) (pow_mem (hiProp j) p), A, A1,
      fun j r => valuation_eq_one_of_sub_lt_one (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.exists_ev_ne_zero x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact valuation_mul_lt_one_right (pow_mem (pt.1 _) p) (prod_sub_prod_valuation_lt_one fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem reduction_step3 (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) : Level3FrobFrameAssembly := by
  rintro _ _ hBaseLemma exists_model_with_given_periods fieldInput2 hStepLemma progression2 size2 mk rec hDown2 S al D c 𝔱 _ T o m hundred_le_lam M0 hCubeMul is rfl
  obtain ⟨x₀, rfl, r⟩ := (exists_model_with_given_periods D _ 3 T o m M0 hCubeMul is).1 c (progression2 D c 𝔱 hundred_le_lam).1
  obtain ⟨E, ev⟩ := exists_consistentBlockSum_bounded hIdempotentExists e2 hBaseLemma exists_model_with_given_periods size2 mk is
  refine splitData_mono_imp (splitData_and (splitData_and (rec D (S.C D) _ 𝔱 ⟨S⟩ hundred_le_lam).1.2 (hDown2 S al D _ 𝔱 3 T o m hundred_le_lam M0 hCubeMul is))
    (splitData_and (valData_to_split ev) (bounded_coords_of_special_point fieldInput2 hStepLemma is r (progression2 D _ 𝔱 hundred_le_lam).1).2)) ?_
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
theorem action_mem_of_fixes_torus {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} (h : c ∈ project2 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : translateWitt (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      project2 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem scheme_property_of_descent_choice (S : Scheme2) (al : ∀ S, normProduct.GoodReductionAndHeckeBounds S) : SquareMatrix3.ActionPreservesClass := fun D C => by
  classical
  simpa only [Function.update_self] using valData_preserves_relation (al ⟨Function.update S.C D C⟩) D
theorem hecke_bound_of_good_reduction (inducedMap : GoodReductionBound2) : DeriveLocalFrobLiftFromOrbit := by
  intro n1 hb hbMem rowSchedule exists_model_with_given_periods size2 mulVec_mem2 D C M T o m M0 hCubeMul is c 𝔱 r hundred_le_lam rec shifted_power_root_bound _ den
  obtain ⟨Δ, -, hDelta24, -⟩ := (size2 D C M T o m M0 hCubeMul is).1 r M ⊤
  refine splitData_mono_imp (splitData_and (splitData_and den (splitData_and (hb D C M T o m M0 hCubeMul is c 𝔱 hundred_le_lam) (hbMem D C M T o m M0 hCubeMul is c 𝔱 hundred_le_lam rec))) (valData_to_split (valData_and
    (valData_and (rowSchedule D C) (mulVec_mem2 D C M T o m M0 hCubeMul is)) (valData_and (exists_model_with_given_periods D C M T o m M0 hCubeMul is).2 (valData_of_large_primes (large_primes_valid_act D.n shifted_power_root_bound.pos)))))) ?_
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
theorem huSpec3 : DeriveLevelThreeFrobCorresp := by
  rintro hInitHyp hAuxHyp ub fg hb st hStepHyp fieldInput2 rowSchedule exists_model_with_given_periods fx progression2 size2 mulVec_mem2 rec hDown - S al D c 𝔱 _ T o m hundred_le_lam M0 hCubeMul is rfl
  obtain ⟨x, i, rfl, mem_roots_map_of_eval_eq_zero, z⟩ : ∃ x i, o.pr x = c ∧ m.CoordinatesIn AlgNumbers x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (exists_model_with_given_periods D _ 3 T o m M0 hCubeMul is).1 c (progression2 D c 𝔱 hundred_le_lam).1
    obtain ⟨i, n⟩ := m.exists_ev_ne_zero x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (pr_smul2 _ x).trans a, fun l => (termModel.ev_smul_z _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (termModel.ev_smul_z _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, shifted_power_root_bound, hrSpec, den⟩ := fx.2 _ (hDown S al D _ 𝔱 3 T o m hundred_le_lam M0 hCubeMul is) 3 M0
  obtain ⟨Δ, -, hDelta24, -⟩ := (size2 D _ 3 T o m M0 hCubeMul is).1 r 3 ⊤
  refine splitData_mono_imp (splitData_and (splitData_and (splitData_and den (rowSchedule D _ 3 T o m M0 hCubeMul is _ 𝔱 r hundred_le_lam (rec D _ _ 𝔱 ⟨S⟩ hundred_le_lam) shifted_power_root_bound hrSpec den))
    (splitData_and (hb D _ 3 T o m M0 hCubeMul is _ 𝔱 hundred_le_lam) (splitData_and (st D (S.C D) _ 𝔱 hundred_le_lam) (fieldInput2 S al D _ 𝔱 3 T o m hundred_le_lam M0 hCubeMul is rfl)))) (valData_to_split (valData_and
    (valData_and (valData_preserves_relation al D) (mulVec_mem2 D _ 3 T o m M0 hCubeMul is)) (valData_and (exists_model_with_given_periods D _ 3 T o m M0 hCubeMul is).2 (valData_and (valData_of_large_primes (large_primes_valid_act D.n shifted_power_root_bound.pos))
      (valData_of_large_primes ((hInitHyp T m m).2 x mem_roots_map_of_eval_eq_zero))))))) ?_
  rintro p v hp ⟨⟨⟨den, hDenCond⟩, hb, st, fieldInput2⟩, ⟨rowSchedule, mulVec_mem2⟩, exists_model_with_given_periods, al, pt⟩ δ ty
  obtain ⟨I, τ, height_bound_of_offdiag⟩ := (hAuxHyp T m v.V p exists_model_with_given_periods.1 x).1 pt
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
  obtain ⟨t, ht⟩ := (exists_model_with_given_periods.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← pr_smul2 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ ht ((f2 _ ht).1 un)
  obtain ⟨γ, q, e⟩ := (mem_gamma_iff_congruence is).1 a
  replace hStepHyp := fun y' => hStepHyp D _ 3 T o m M0 hCubeMul is rfl p v _ y' hp ht
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (hStepHyp _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mem_gamma_iff_congruence is).1 (d β l ((hStepHyp _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩

end PureShimura2.hwLe
