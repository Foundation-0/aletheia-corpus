/- Reading edition
Relates coordinate evaluations on a projective model to theta values at the projected
point, proving scaling invariance and that dehomogenized ratios give consistent field
evaluations, including under group translates.
-/

import P.PureShimura.D.DehomogenizationOfModularFunctionRings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.DegreeProjectionAndEtale
open PureShimura2.normProduct CompatibleTransport Subring
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)
open MatrixGroup.AuxiliaryBounds (iota_injective ext_iota ev_rho rho_mul_apply rho_rho_inv degree_mul4 extended_degree_pow homogeneous_rho homogeneous_algebraMap coeff_torusCoaction_homogeneous torusCoaction_homogeneous torusCoaction_eval_one eq_zero_of_ev eq_of_agree_on_eigenvectors IsTrivialOn)
open matrixSubring2 (Val)
open isBoundedMeasurable2 (GradingRep)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : Vec2 D.n ℝ}

theorem pr_mem (o : TorsionExponents T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem exists_pr_eq (o : TorsionExponents T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem pr_smul_eq (o : TorsionExponents T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem exists_normalized_lift2 {k : m.κ} (o : TorsionExponents T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, pr_smul_eq o _ _, by rw [MatrixGroup.AuxiliaryBounds.termModel.ev_smul_z]; simp [n]⟩
variable (t : Compat o m ε W ψ)
include t
theorem hEvalEq64 {c : ℂ} (d : T.extendedDegree j f) (d' : T.extendedDegree j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.consistentBlockSum (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, mem_fixed_bot2 _, f', mem_fixed_bot2 _, d, d', n, u, v⟩
theorem exists_scalar_eq_theta : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.exists_ev_ne_zero (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem ratio_scalar_descends (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := exists_scalar_eq_theta t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem o x)).1
  have h := h _ (pr_mem o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← MatrixGroup.AuxiliaryBounds.termModel.ev_smul_z, ← r]⟩
theorem coord_ne_zero_iff_theta_ne_zero : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := ratio_scalar_descends t x; by simp [h, n]
theorem consistentBlockSum_div_pow (h : normalized ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.extendedDegree j f) :
    W.consistentBlockSum (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  hEvalEq64 t d (homogeneous_pow4 (m.hOneLeZ2 _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem consistent_eval_of_normalized_coord (h : normalized ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.consistentBlockSum (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.inducedMap f
  rw [map_sum, map_sum]
  exact consistentBlockSum_sum (pr_mem o x) _ fun j _ => by simpa only [n, one_pow, div_one] using consistentBlockSum_div_pow t h (n.trans_ne one_ne_zero) (u j)
theorem ev_ne_zero_of_mem (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.exists_ev_ne_zero x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (consistentBlockSum_ev (pr_mem o x) ⟨_, u (ε k)⟩)
  rw [thetaPowerProducts t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (iota_ne_zero ((zeta_ne_zero_iff t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, iota_injective w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem consistent_of_group_translate {c : ℂ} (u : W.consistentBlockSum (o.pr (g • x)) a c) : W.consistentBlockSum (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact hEvalEq64 t (homogeneous_rho dp) (homogeneous_rho dq) (by rwa [ev_rho, inv_inv]) (action_transport_identity t w g) (by rwa [ev_rho, ev_rho, inv_inv])
theorem action_inv_right2 (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := rescaleUnit (ψ a)
  have := action_transport_identity t (action_transport_identity t w g) g⁻¹
  rw [inv_inv, rho_rho_inv, rho_rho_inv, ← w] at this
  exact inj ψ (mul_right_cancel₀ (iota_ne_zero q0) this)
theorem ratIndicator {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.hVertical
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (eq_of_agree_on_eigenvectors fun x => by
      obtain ⟨c, -, w⟩ := ratio_scalar_descends t x
      obtain ⟨b, w'⟩ := h1 x
      rw [translate_one] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem hIgnore : W.shareChannel o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (ne_zero_of_ev_ne_zero (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (consistentBlockSum_ev (pr_mem o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (iota_ne_zero (ne_zero_of_ev_ne_zero q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(coord_ne_zero_iff_theta_ne_zero t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, hOneLeZ2 t, div_mul_cancel₀ _ (iota_ne_zero (ne_zero_of_ev_ne_zero ((coord_ne_zero_iff_theta_ne_zero t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.consistentBlockSum y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => rescaleUnit (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt eq_zero_of_ev (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, pr_mem o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, consistentBlockSum_zero (pr_mem o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, hEvalEq64 t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem norm2 (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral AlgNumbers a := isIntegral_trans (A := integralClosure AlgNumbers W.F) a (isIntegral_mono (chartSubring_le (S := (integralClosure AlgNumbers W.F).toSubring)
      (lift_le2 fun c _ => isIntegral_algebraMap) fun l => by simp [CompatibleTransport.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one AlgNumbers a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := constantLift _ _) (algebraMap_mem5 trivial)
  obtain ⟨e, h⟩ := exists_normalized_hom t n
  obtain ⟨j, f, p, -, rfl⟩ := exists_homogeneous_preimage_B (V := ⊤) t h exists_denom t.is.1.level2 u
  exact dehomog_mem_Z (V := ⊤) t h f (m.mem_top_of_mem (m.mem_integral_iff.1 p).1)
omit t
theorem leading_block_matrix_bound : FirstAuxIndex := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, norm2 t, hIgnore t⟩
  · obtain ⟨x, rfl⟩ := exists_pr_eq o k
    refine ⟨fun c => hEvalEq64 t (homogeneous_algebraMap c) extendedDegree_one (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (consistentBlockSum_ev k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (hEvalEq64 t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ iota_ne_zero (ne_zero_of_ev_ne_zero p0)))])
      (div_mul_cancel₀ _ p0)).mem_hom_iff_intertwines
  · obtain ⟨x, rfl⟩ := exists_pr_eq o k
    obtain ⟨g, rfl⟩ := exists_group_elem_of_commensurator o h
    rw [← o.eqv]
    exact ⟨fun u => action_inv_right2 t g a ▸ consistent_of_group_translate t ((inv_smul_smul g x).symm ▸ u), consistent_of_group_translate t⟩
  · obtain ⟨g, rfl⟩ := exists_group_elem_of_commensurator o h
    have q : ∀ {e}, normalized ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (homogeneous_rho (m.hOneLeZ2 _)), hOneLeZ2 t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := exists_normalized_hom t n
      exact q h ▸ dehomog_integral_mem (V := ⊤) t h (m.isIntegral_over_A_top _)
    obtain ⟨c, r⟩ := exists_scalar_eq_theta t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := exists_normalized_hom t ((zeta_ne_zero_iff t).2 (ne_zero_of_ev_ne_zero n'))
    have a := consistentBlockSum_div_pow t h' n' (homogeneous_rho (g := g⁻¹) (m.hOneLeZ2 (ε.symm l)))
    have b := consistentBlockSum_div_pow t h' n' (m.hOneLeZ2 (ε.symm l))
    have r' := (r _ (translate_mem_domain h k)).2 l
    rw [v, MatrixGroup.AuxiliaryBounds.termModel.ev_smul_z, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', ev_rho, inv_inv, r', div_div] at a
    rw [dehomog_coord_eq t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := exists_group_elem_of_commensurator o h
    obtain ⟨g', rfl⟩ := exists_group_elem_of_commensurator o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (iota_ne_zero T.hNeZeroUnit.1) ?_)⟩
    · rw [← map_mul, traceOrthogonalCenter t, t.pi, hOneLeZ2 t, map_div₀, ext_iota, ext_iota, mul_inv_rev, rho_mul_apply]; rfl
    · obtain ⟨c, u, w⟩ := exists_mem_eq_cast t.is.1.level2 k
      rw [← w, ← map_mul, t.algRoot, t.algRoot, mul_inv_rev, rho_mul_apply, m.z_mem_invariants _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := rescaleUnit (ψ a)
    obtain ⟨A, v, r⟩ := m.level_bound ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, invariantSubring_mono_of_dvd (dvd_mul_left _ _) (mem_invariantSubring_iff.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := exists_group_elem_of_commensurator o (rationalAut_of_mem_congruenceSubgroup k)
    have := action_transport_identity t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (iota_ne_zero q0) this)
  · obtain ⟨x, rfl⟩ := exists_pr_eq o k
    rw [← coord_ne_zero_iff_theta_ne_zero t]
    refine ⟨fun n => ⟨(zeta_ne_zero_iff t).2 (ne_zero_of_ev_ne_zero n), fun a u => ?_⟩, fun n => ev_ne_zero_of_mem t n.1 fun l => n.2 (le_intClosure (ratio_mem_chartSubring l))⟩
    obtain ⟨e, h⟩ := exists_normalized_hom t ((zeta_ne_zero_iff t).2 (ne_zero_of_ev_ne_zero n))
    obtain ⟨j, f, -, q, rfl⟩ := exists_homogeneous_preimage_integral (V := ⊤) t h u
    exact (consistentBlockSum_div_pow t h n q).mem_hom_iff_intertwines
  · obtain ⟨e, h⟩ := exists_normalized_hom t n
    obtain ⟨A, L⟩ := exists_gradingRep o M
    have l := level_group_properties t.is.1 v L
    let p : IsTrivialOn A →+* ℂ := η.comp (e.restrict _ _ fun f r => dehomog_mem_B (V := ⊤) t h v L f (MatrixGroup.AuxiliaryBounds.termModel.mem_B_top_of_invariant r))
    let y : m.κ → IsTrivialOn A := fun k => ⟨_, fun g r => m.z_mem_invariants k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.one2 (m.hOneLeZ2 _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.exists_point4 (IsTrivialOn A).val ⟨p, fun b => c _ b (dehomog_algebraMap t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((ratIndicator t k i (IsTrivialOn A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (dehomog_coord_eq t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := exists_homogeneous_preimage_B (V := ⊤) t h v L w
    exact (r ⟨f, (m.mem_integral_iff.1 q).1⟩ : η _ = T.ev x f).symm ▸ consistent_eval_of_normalized_coord t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := exists_normalized_hom t n
    obtain ⟨A, L⟩ := exists_gradingRep o M
    have l := level_group_properties t.is.1 v L
    have b := dehomog_mem_B (V := ⊤) t h v L
    have q : ∀ {y}, W.CoordinateFamily y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := exists_pr_eq o p.mem_hom_iff_intertwines
      obtain ⟨x', r, w⟩ := exists_normalized_lift2 o (ev_ne_zero_of_mem t n fun k => p.le (dehomog_coord_eq t h k ▸ b _ (m.A_top_le_B l.le (m.z_mem2 _ _))))
      exact ⟨x', r, fun f u => (r ▸ consistent_eval_of_normalized_coord t h w f).model_hom_ext_of_projection (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (MatrixGroup.AuxiliaryBounds.termModel.mem_B_top_of_invariant k)).trans (r f (MatrixGroup.AuxiliaryBounds.termModel.mem_B_top_of_invariant k)).symm
    obtain ⟨γ, w, c⟩ := (mem_level_group_iff L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, mulVec_castInt_eq]⟩
  · obtain ⟨x, rfl⟩ := exists_pr_eq o k
    obtain ⟨g, r, w⟩ := exists_mem_eq_cast t.is.1.level2 h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, mulVec_castInt_eq, u])
    rw [m.free g r x c q, map_one, ← cast_one2] at w
    exact Units.ext (cast_injective2 w).symm

end PureShimura2.extendLie.DegreeProjectionAndEtale
