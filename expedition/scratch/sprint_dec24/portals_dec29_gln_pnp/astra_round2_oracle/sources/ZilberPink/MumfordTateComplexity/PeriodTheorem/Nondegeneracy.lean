import ZilberPink.MumfordTateComplexity.PeriodTheorem.IdealDescent
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Congruences
import ZilberPink.MumfordTateComplexity.PeriodTheorem.LinearFormsAsTraces

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem nondeg (l5 : L5) {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) : MumfordTateComplexity.Nondeg (st 𝔩) := fun x hx H =>
  MumfordTateComplexity.qr_inj (((l5 g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z hZ =>
    (MumfordTateComplexity.mem_rsp_iff_trace_eq_zero 𝔩.toSubmodule Z).1 hZ x H).trans MumfordTateComplexity.qR.map_zero.symm)

theorem g6 (l5 : L5) (lS : ReducedIntegralTensorBound) (z1 : MumfordTateComplexity.Z1) : G6 := by
  intro g c c0
  obtain ⟨C, lS⟩ := lS g c c0
  obtain ⟨a, z1⟩ := z1 (SymplecticIndex g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X X0 hs => ?_⟩⟩
  · obtain ⟨v, hv, pv⟩ := lS 𝔩 τ N hr h hd
    have N0 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • MumfordTateComplexity.ap (MumfordTateComplexity.zq v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [MumfordTateComplexity.ap, MumfordTateComplexity.vc, MumfordTateComplexity.zq, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, N0,
        -Fintype.sum_sum_type]
    refine MumfordTateComplexity.small_of (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [MumfordTateComplexity.lin_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← MumfordTateComplexity.intMatrixToRat_single, ← MumfordTateComplexity.intMatrixToRat_ap]
      exact (pv _).1
    · obtain ⟨e, z, e0, hz⟩ := MumfordTateComplexity.clear_den x
      have : (N : ℚ) • MumfordTateComplexity.zq z = MumfordTateComplexity.zq (MumfordTateComplexity.ap v z) := sub_eq_zero.1 (nondeg l5 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (pv z).1) (pv z).2)
      rw [MumfordTateComplexity.intMatrixToRat_ap, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ N0]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (hv _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (MumfordTateComplexity.nat_le_pow p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (z1 𝔩.toSubmodule X X0 hs).2 (nondeg l5 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem ex_prim {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem isPrimitiveRoot_ex_eight_mul_sq {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast ex_prim (n := 8 * M ^ 2) (by positivity)

theorem root_mem {M : ℕ} (h : 0 < M) {k : Fld} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_ex_eight_mul_sq h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem exists_symplectic_conj_eq (γ : Sp g) (Y : Mat g ℚ) : ∃ A, toQ γ.1 * A * (toQ γ.1)⁻¹ = Y := by
  have iv : toQ γ.1 * toQ γ⁻¹.1 = 1 := mul_eq_one_comm.1 (toQ_inv γ)
  exact ⟨toQ γ⁻¹.1 * Y * toQ γ.1, by
    rw [inv_eq_right_inv iv, ← mul_assoc, ← mul_assoc, iv, one_mul, mul_assoc, iv, mul_one]⟩

theorem symplectic_conj_mul (γ : Sp g) (A B : Mat g ℚ) : toQ γ.1 * A * (toQ γ.1)⁻¹ * (toQ γ.1 * B * (toQ γ.1)⁻¹) =
    toQ γ.1 * (A * B) * (toQ γ.1)⁻¹ := by
  rw [inv_eq_left_inv (toQ_inv γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (toQ γ⁻¹.1), toQ_inv, one_mul]

theorem g4 (l2 : L2) (l12 : LieTransportOfStructure) : G4 := by
  intro g γ τ
  have sp := ((l2 g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, br⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := l12 g _ sp
    obtain ⟨𝔥', cj⟩ := e1 𝔥
    rw [(l2 g).1]
    refine ⟨𝔥', ⟨((e3 _ _ cj).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (e3 _ _ cj).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := exists_symplectic_conj_eq γ A
    obtain ⟨B, rfl⟩ := exists_symplectic_conj_eq γ B
    rw [symplectic_conj_mul, symplectic_conj_mul, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (br A ((cj A).2 hA) B ((cj B).2 hB))
  obtain ⟨π, ζ, z1, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((l2 g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have zk := fun i => root_mem hM hk.2.2.1 (z1 i)
  refine ⟨⟨(l2 g).1 _ _ ▸ (((l2 g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨η0, t, t0, ht⟩ => ⟨η0, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [ratio, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (zk j) (zk i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * thetaNull₂ M τ i) = ζ i * (t * thetaNull₂ M τ i) by field_simp]
    refine ⟨mul_mem (zk i) (ht i).1, (IsIntegral.of_pow (by positivity) (z1 i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, z1, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem g5 (s4 : S4) (f2 : MumfordTateComplexity.F2) : G5 := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, s4⟩ := s4 g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨η0, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, T0⟩ := B.chi τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖thetaNull₂ M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 T0 i hi)) η0 (hs i).2.1 (hs i).2.2
    have b : ‖s * thetaNull₂ M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖thetaNull₂ M τ l‖ * (‖s‖ * ‖thetaNull₂ M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖thetaNull₂ M τ i‖ * (‖s‖ * ‖thetaNull₂ M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have y0 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |nil (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg y0) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum y0 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((s4 τ hr).2 i j)
  have h5 := abs_sub (cx τ i j + nil (τ.map im) i j) (nil (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem g9 : G9 := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, dL, hL⟩ => ⟨Module.finrank_pos.trans_le dL, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : Fld := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := isPrimitiveRoot_ex_eight_mul_sq hM
    have zi : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional zi
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ dL))⟩
    rw [adjoin.finrank zi, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | N0 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, y1, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have l0 := Real.log_nonneg y1
  have l1 := Real.log_le_self (zero_le_one.trans y1)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := MumfordTateComplexity.nat_le_pow p2 (2 * (a + 1))
  have m2 : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at m2
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans m2)), one_le_mul_of_one_le_of_one_le m2 y1]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans m2) l0)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow' (by positivity) h2 2))

end SiegelZilberPink.MumfordTateComplexityBound
