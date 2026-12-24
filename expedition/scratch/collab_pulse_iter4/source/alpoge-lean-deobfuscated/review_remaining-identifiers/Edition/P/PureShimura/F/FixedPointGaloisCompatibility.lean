/- Reading edition
Studies points fixed by a scaled group element and shows the matching scalar is algebraic
and inverts a coordinate. Galois automorphisms fix coefficients of invariant functions,
and these facts assemble into a fixed-point statement.
-/

import P.PureShimura.C.CongruenceLiftsAndEigenvalueEstimates
import P.PureShimura.S.ScaledChartsAndDiagonalTorsion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.polynomialGrowthLiftSubring
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.Lattice3.Q MvPowerSeries
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup (queryKey congr_refl2 sameValueAt_symm correspondenceOfDatum)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv ratMatrixToComplex translateWitt)
variable {D : Datum2} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : IsIntegralAutomorph T} {I : LayeredIndex m} {τ : ExponentVector T} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}

theorem ev_smul_z (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.hOneLeZ2 i t x).trans (congrArg (· * _) (pow_one _))
theorem hCompact2 (h : m.MonomialRadical V) (x : T.X) : ∃ t : ℂˣ, m.CoordinateFamily V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.mapSub.1.ne (by simpa using m.mapSub.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [ev_smul_z, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, ev_smul_z, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.ev_mem_of_coords_mem (K := ⊤) a _ (m.monomial_mem2 V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.ev_mem_of_coords_mem a _ (b c).2))
theorem ev_smul_smul (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [ev_smul_z, ev_rho, inv_inv]
theorem map_coord_eq_scalar_mul_act (b : encodedChartWitness s g Φ) (a : s.1 ∈ AlgNumbers) (i) : Φ (m.z i) = algebraMap AlgNumbers _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := eq_of_agree_on_eigenvectors fun y => by
  rw [b, ev_smul_smul, map_mul, AlgHom.commutes]; rfl
theorem mat_mul_mat_inv (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem isogenyBound_inv (h : IsBoundedIsogeny D D d (o.mat g)) : IsBoundedIsogeny D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := exists_inverse_denomIso h; left_inv_eq_right_inv b (mat_mul_mat_inv g) ▸ a
theorem mat_isHom (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem translate_pr_of_fixed (h : s • g • x = x) : translateWitt (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← pr_smul2 s, h]
section
variable (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem scalar_inverse_algebraic_of_fixed (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ AlgNumbers :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((ev_smul_smul s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeff_jet_algebraic G c r _ 0)⟩
omit r z in
theorem galois_fixes_coeffs_of_invariant (f : GaloisCompatibleAt C o m x σ) (n : C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) {Ψ} (a : GroupAction2 C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.level_bound fun _ : Unit => F
  obtain ⟨N, hNLevel, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A hNLevel q x x u n congr_refl2
  obtain rfl := eq_one_of_ev_fixed (t := t) fun i => by rw [← f.1, ← w _ (mem_invariants_of_le l.le (m.z_mem_invariants i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (slotDegree G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem squareZeroMap (fn : GaloisTransportOfHomomorphisms) (exists_homogeneous_criterion : div_prime_integral_of_galois_fixed) (algebraic_transfer : FrobLiftConjugatesGenerators) (is : Is o 1 C 3 m) (G : TaggedIndex m V p) (B : hBound6 m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, BoundedGraphInput V 1 σ → GaloisCompatibleAt C o m x σ ∧ ∃ u, C.GaloisCompatibleData σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1) : SymplecticGrowth m V p Φ τ :=
  fun i j b => exists_homogeneous_criterion V p _ G.1 (valuation_prime_lt_one4 G) (coeff_jet_algebraic G B.center2.1 B.center2.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := algebraic_transfer D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (sharedInterval_of_fixed_hom fn G.1 n (mat_isHom g) (translate_pr_of_fixed B.pb.2) u1)
  obtain ⟨q, al⟩ := scalar_inverse_algebraic_of_fixed G B.center2.1 B.center2.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (galois_fixes_coeffs_of_invariant G B.center2.1 f n a (k _) 0)
  rw [map_coord_eq_scalar_mul_act B.pb.1 al, map_coord_eq_scalar_mul_act B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, algebraMap_eq_C6, coeff_C_mul, map_mul, hs,
    galois_fixes_coeffs_of_invariant G B.center2.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem exists_scalar_galois_ev (fn : GaloisTransportOfHomomorphisms) (m0 : LinearGroup.FrobeniusNorm) (is : Is o 1 C 3 m) (hp : p.Prime) (v : Place2 p) (hStep16 : p ≠ 3) (f : GaloisCompatibleAt C o m x σ)
    (n : C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1) {δ θ a : T.G} {i B} (h : IsBoundedIsogeny D D (p ^ i) (o.mat δ))
    (h' : IsBoundedIsogeny D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - queryKey (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • queryKey B) (l : a ∈ m.Γ ⊓ powAct θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (pr_mem_domain3 (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, hBetaSpec, rfl⟩ := fn D D C C σ _ _ _ y u w (mat_isHom (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.GaloisCompatibleData σ (translateWitt _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (mem_gamma_iff_congruence is).1 l.1
  obtain ⟨γ', r, e'⟩ := (mem_gamma_iff_congruence is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := exists_int_scaled_of_height (isogenyBound_inv h)
  obtain ⟨A₂, a₂⟩ := exists_int_scaled_of_height h
  obtain ⟨T₁, t₁⟩ := exists_int_scaled_of_height h'
  obtain ⟨T₂, t₂⟩ := exists_int_scaled_of_height (isogenyBound_inv h')
  obtain ⟨G, q, hGSpec⟩ := indicatorWeight (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 hStep16.symm) hBetaSpec (action_entry_compatible n) (action_entry_compatible n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [LinearGroup.SubmoduleModel.intMatrixToRat_mul, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [LinearGroup.SubmoduleModel.intMatrixToRat_mul, a₂, ← mat_inv_eq e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (mat_mul_mat_inv _) t₁ t₂ c b (by
      have := eqv_mul_mul_of_lPowDen (lPowDen_of_degree_pow (isogenyBound_inv h)) (lPowDen_of_degree_pow h) (eqv_of_same_value (congr_one_of_mem_congruence r))
      rw [← e', castMatrix_one3, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := exists_mem_principalCongruence_eq_mul (hom_congruent_three_admissible (q ▸ hom_comp4 (hom_comp4 (mat_isHom _) (hom_comp4 (mat_isHom _) (mat_isHom _))) hb) hGSpec) hGSpec
  obtain ⟨g, r₁, e₁⟩ := exists_gamma_lift_of_congruence is r'
  have y : translateWitt β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← rational_action_mul, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, rational_action_mul, translate_pr_of_fixed fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (mem_gamma_iff_congruence is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.GaloisCompatibleData σ _ (translateWitt β (o.pr x)) w from n') congr_refl2
  exact ⟨t, fun j => by rw [← mv _ (m.z_mem_invariants j), a.2.1, ev_smul_z, ← T.ev_smul_action g (m.z j) (θ • (δ⁻¹ * _) • x), m.z_mem_invariants j g r₁]⟩
theorem fixed_point_statement_of_inputs : BasepointSplitReductionAssembly := by
  intro _ m0 fn t1 hkAux hkBound intervalGrading inj hFiniteFibers tan slotLabels _ hEvalBound main_of_good_point_and_comparison hAevalMem hCharpolyRoot exists_homogeneous_criterion statement_of_lifted_pi_expansion tor algebraic_transfer reducedPoly hFactLeAck progression hRealTransl size2 torus_similitude_padic_approx_holds rc D C 𝔱 one
  obtain ⟨ρ⟩ := hFiniteFibers D 𝔱 one
  obtain ⟨T, o, m, is⟩ := expTower hkAux C
  obtain ⟨x, hxMem, r, h1, h2⟩ := exists_base_point_with_local_data inj slotLabels main_of_good_point_and_comparison hAevalMem tor hRealTransl size2 one ρ is
  obtain ⟨N, hNPos, hN⟩ := exists_algebraic_dual_coords ρ.e ρ.alg
  refine splitData_mono_imp (splitData_and (splitData_and h2 (splitData_and (rc D C 𝔱 one).2 (torus_similitude_padic_approx_holds D 𝔱 one))) (valData_to_split (valData_and (valData_and h1 (valData_and valData_ne_three
    (bounded_coords_of_special_point reducedPoly hFactLeAck is r (hxMem ▸ (progression D _ 𝔱 one.1).1)).1)) (valData_and (size2 D C 3 T o m three_pos dvd_rfl is).2.1
      (valData_forall fun i => valData_forall fun b => valData_and (valData_mem (ρ.alg i b)) (valData_mem (hNPos i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, hDeltaAux, hDeltaAux2⟩, rc, torus_similitude_padic_approx_holds⟩, ⟨⟨G, cp, pt⟩, hStep16, fx⟩, size2, hFinalCond⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuation_eq_one_at_basepoint G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := exists_chart_of_unit_scale c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuation_eq_one_at_basepoint G c).2])
  obtain ⟨s, Φ, B⟩ := hDeltaAux _ I τ c fun i => (ev_smul_z _ x i).symm.subst (motive := (· ∈ AlgNumbers)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (ev_smul_z _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (pr_smul2 _ x) z
  have hInvAction := (pr_smul2 (Units.mk0 _ z0)⁻¹ x).trans hxMem
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, BoundedGraphInput v.V 1 σ → C.GaloisCompatibleData σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1 := fun σ u F n M k =>
    sameValueAt_symm (congr_of_eqv_of_coprime k (by simpa only [castMatrix_one3, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, hTangent⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y hInvAction
  obtain ⟨P, hP, eg⟩ := hCharpolyRoot T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := hTangent δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (eq_one_of_ev_fixed (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, hW, q⟩ := torus_similitude_padic_approx_holds u u' (2 * i + 1) wf (compatible_on_torus t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := hTangent θ hW
  have al := (scalar_inverse_algebraic_of_fixed G c B.center2.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (intervalGrading T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := size2 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := size2 _ 0 (k.pow_left 2)
  have E := hDeltaAux2 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := hkBound T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (isogenyBound_inv hθ) r)
    fun x => iff_of_true (hCompact2 cp _) (hCompact2 cp _)
  have hEvalSpec := (hEvalBound T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hComparison := statement_of_lifted_pi_expansion T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (squareZeroMap fn exists_homogeneous_criterion algebraic_transfer is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [hxMem] at n; exact ⟨hInvAction.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' hP, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using ad_mulVec_basis_eigen ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) hEvalSpec hπ pb f₂ (fun j => hEvalSpec _ (by
      obtain ⟨j', t⟩ := exists_unit_coordinate ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, ev_smul_z, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.mem_integral_iff.2 ⟨mem_invariants_of_le (le θ hθ) (fixed_of_mem_invariant pb (m.z_mem_invariants j)), (m.mem_integral_iff (A := ⊥)).1 ?_ |>.2⟩
      rw [map_coord_eq_scalar_mul_act pb al]
      exact mul_mem (m.A_top_le_B bot_le (m.algebraMap_mem5 this)) ((iso.1 _).1 (by rw [rho_rho_inv]; exact m.A_top_le_B bot_le (m.z_mem2 _ j)))))
    F (fx' σ F).1 fun a r => exists_scalar_galois_ev fn m0 is hp v hStep16 (fx' σ F) (hInvAction.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ hW) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have hEntryValLtOne : ∀ {X : SquareMatrix D.n ℂ}, Db v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (mem_integralMatrices_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := ratMatrixToComplex (o.mat θ)) (g' := ratMatrixToComplex (o.mat θ⁻¹)) (fun i a => (hFinalCond i a).1) (hEntryValLtOne ?_) (hasHomogeneousRepresentation_map (Rat.castHom ℂ) hθ.2.1.1) (by rw [← rat_cast_int_matrix_mulVec, mat_mul_mat_inv, rat_cast_single_one])
      (fun _ => mulVec_fixed_on_span hW (ρ.tor _)) e₂ (fun j => eigenvalue_close_of_matrix_close hP (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) hComparison (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (hFinalCond j b).2))
  · have t : o.mat θ - queryKey (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • queryKey W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((pDivisible_sub_of_congr (show sameValueAt (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact action_entry_compatible n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (Db.neg2 ⟨_, hOrderAux (ratCast_mem2 hp k _) (hBoxOrth W), ((congrArg ratMatrixToComplex t).trans (cast_nat_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).of_dist_le2 ?_
    rw [ratMatrixCast_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [ratMatrixCast_sub, rat_cast_single_one, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end PureShimura2.Lattice3.polynomialGrowthLiftSubring
