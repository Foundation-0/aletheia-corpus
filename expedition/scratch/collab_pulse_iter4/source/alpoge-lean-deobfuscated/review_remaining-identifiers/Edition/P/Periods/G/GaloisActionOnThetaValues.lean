/- Reading edition
Shows that automorphisms of ℂ fixing enough torsion and an eighth root of unity send theta
value vectors at torsion points to proportional theta value vectors.
-/

import P.Periods.T.ThetaConstantCharacterSymmetries
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.T.TorsionGaloisActionOnModels
import P.AdditionalResults.U.UniformResidueFieldBounds

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem aut_conjugate_of_scaled_theta (s : CellAssignment Ω) {a a'} {d : ℂ} (h : ∀ b, σ (scaledTranslatedThetaChar m Ω a b) = d * scaledTranslatedThetaChar m Ω a' b) :
    IsAutConjugate (thetaLevel m Ω) σ (remaining_condition Ω a) (remaining_condition Ω a') := by
  simp only [s.shifted_eq_exp_smul, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (PiIExponential.ex_ne_zero _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem aut_conjugate_level_four_of_multiple {k : ℕ} (k₀ : k ≠ 0) {z w} (h : IsAutConjugate (thetaLevel (4 * k) Ω) σ z w) :
    IsAutConjugate (thetaLevel 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : LayeredIndex (Fin g) 4) : ∃ b', ∀ z, thetaLevel 4 Ω (k • z) b = thetaLevel (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [thetaLevel, thetaLevel, show point2 (m := 4 * k) _ = point2 b by ext <;> simp only [point2] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem invariant_under_congruence {E : ℚ → AlgNumbers} {θ : RatCharSpace (Fin g) → AlgNumbers} (h : AbstractTheta 2 E θ) {U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ Torsion5.intLattice _ → U a - a ∈ Torsion5.intLattice _) {a b} (ha : m • a ∈ Torsion5.intLattice _) (hb : m • b ∈ Torsion5.intLattice _) :
    E (hyPolar (U a) (U b)) = E (hyPolar a b) := by
  have key {a} (ha : m • a ∈ Torsion5.intLattice (Fin g)) : ∃ y ∈ Torsion5.intLattice _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := exists_nsmul_preimage (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := RationalLattice.lattice_pairing_and_dot_integral ha hy
  obtain ⟨s, -, e₂, -⟩ := RationalLattice.lattice_pairing_and_dot_integral hx hb
  obtain ⟨t, -, e₃, -⟩ := RationalLattice.lattice_pairing_and_dot_integral hx hy
  rw [p, q, ← mul_one (E (hyPolar a b)), ← character_two_mul_int h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [TwistedTheta.rat_symp_eq_bilin, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {j : V (Fin g) →+ KernelTestBounds A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem exists_torsion_preimage_of_action (t : ExplicitRepresentation A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ conjugateMap A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.jet_block_map_eq_top (conjugateMap A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine Hypotheses.CoordinateFamily.ext ?_
  change Hypotheses.specMap2 (σ : ℂ →+* ℂ) ≫ Hypotheses.specMap2 (σ.symm : ℂ →+* ℂ) ≫ (j a').schemeHom = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem aut_conjugate_of_torsion_case (t : ExplicitRepresentation A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → conjugateMap A hσ (j a) = j a' →
    IsAutConjugate (thetaLevel 4 Ω) σ (remaining_condition Ω a) (remaining_condition Ω a')) {a a'} (p : conjugateMap A hσ (j a) = j a') :
    IsAutConjugate (thetaLevel 4 Ω) σ (remaining_condition Ω a) (remaining_condition Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, hLambda⟩ := exists_level_four_parametrization s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨q, hq⟩ := t.conjugate_compatible hσ (P a')
  have key : ∀ i l, q (P a') i * thetaLevel 4 Ω (P a') l = q (P a') l * thetaLevel 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (hLambda.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_isRat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := exists_torsion_preimage_of_action (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (mem_lattice_iff_eq_integral_shift.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (addition_law_map_complex_aut (level_four_addition_law s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.shifted_eq_exp_smul, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.thetaTorsion_ne_zero (m := 4) (by decide) four_ne_zero a')
  refine aut_conjugate_of_scaled_theta s (d := d * q (P a') l / scaledTranslatedThetaChar 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.shifted_eq_exp_smul, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem galois_action_theta_conjugate [NumberField K] (t : ExplicitRepresentation A Ω j) (principal : ∀ l, j (localShiftPoint l) = 0) {M : ℕ} (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → conjugateMap A hσ P = P) :
    (∀ b : LayeredIndex (Fin g) M, σ (thetaCharacteristicPhase b) = thetaCharacteristicPhase b) ∧
      ∀ a a', conjugateMap A hσ (j a) = j a' → IsAutConjugate (thetaLevel M Ω) σ (remaining_condition Ω a) (remaining_condition Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, hPi, rfl, hπ⟩ := exists_ab_presentation_eq_period t hε
  obtain ⟨γ, hγ⟩ := exists_restriction_to_algebraic e hσ
  have inj := Hypotheses.map_injective_of_field A (i := algebraMap K AlgNumbers) e rfl
  have ker (a) : j a = 0 ↔ a ∈ standardLattice2 g := ⟨fun h => t.ker.1 h, fun h => (mem_lattice_iff_eq_integral_shift.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : Hypotheses.GeometricPoint2 A) : conjugateMap A hσ (Hypotheses.CoordinateFamily.map A e rfl Q) = Hypotheses.CoordinateFamily.map A e rfl (γ • Q) :=
    (FixingAutomorphisms.map_map_of_comp_eq2 rfl _ _ (comp_embedding_eq_of_fixes hσ) Q).trans (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : Hypotheses.GeometricPoint2 A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ Torsion5.intLattice _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, cast_mem_lattice_iff]; exact h)
  obtain ⟨c, θ, hTheta, law⟩ := (hPi.toLevelStructure one_ne_zero zero).extendedGroupLaw
  replace law := law γ (hPi.hasCompatibleGaloisLift one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((hNormOne10.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have thetaRel := X.mollify.thetaRel 2 le_rfl
  have up {m n : ℕ} {a : RatCharSpace (Fin g)} (d : m ∣ n) (h : m • a ∈ Torsion5.intLattice _) : n • a ∈ Torsion5.intLattice _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ Torsion5.intLattice _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ Torsion5.intLattice _) : U a - a ∈ Torsion5.intLattice _ := hPi.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_half_translate hTheta 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : remaining_condition X.Ω a ∈ periodLattice3 X.Ω ↔ j a = 0 := by
    rw [ker, mem_lattice_iff_eq_integral_shift]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (period_map_int_eq_fromCols_mulVec _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (period_map_int_eq_fromCols_mulVec _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, withTensor b = a := RationalLattice.exists_rational_preimage
    ((mem_lattice_iff_eq_integral_shift.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : scaledTranslatedThetaChar m X.Ω (withTensor a) b = c * e (levelThetaCoord m ε θ a b) := by
    rw [← LevelFourTheta.rational_theta_coords_eq_complex, Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, hTheta.ex, hTheta.exceptionRateNNReal, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : ThetaCoordinateProperties e (periodLattice3 X.Ω) (thetaLevel m X.Ω) :=
    have k := theta_level_projective_immersion s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, levelThetaCoord m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _)).2 (s.shifted_eq_exp_smul m (withTensor a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : conjugateMap A hσ (j a) = j a') : IsAutConjugate (thetaLevel m X.Ω) σ (remaining_condition X.Ω a) (remaining_condition X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (nsmul_cast_mem_lattice_iff.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, hMaxAtTriple⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (aut_conjugate_iff_sub_mem (tor h m₀) (aut_conjugate_of_scaled_theta s (a' := withTensor (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (hMaxAtTriple a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase thetaRel m₀ (fun x k => one hMaxAtTriple x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (LatticeResidues.nsmul_torsion_rep_mem m₀ b)
    have hUp := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (LatticeResidues.nsmul_torsion_rep_mem m₀ b)
    have hSmulMem : (4 * M ^ 2 * n) • m • a ∈ Torsion5.intLattice _ := by rw [smul_comm]; exact nsmul_mem q m
    have hRel := (complex_theta_system s one_ne_zero).remaining_condition (m • U a + hpq2 b) y y₁
    beta_reduce at hRel
    rw [hTheta.exceptionRateNNReal, hTheta.exceptionRateNNReal, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at hRel
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, levelThetaCoord, levelThetaCoord, map_mul γ.1,
      (u₁ _ hUp).2 _ hSmulMem, (u₁ _ (by rw [smul_add]; exact add_mem hSmulMem hUp)).1, map_add, map_nsmul, y₂, ← add_assoc, hRel,
      ← mul_assoc, ← thetaRel.add, ← mul_one (ε (hyPolar (hpq2 b) _)), ← y₃, ← thetaRel.add]
    congr 4
    simp only [hyPolar, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) hNormOne10)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, hMaxAtTriple⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show thetaCharacteristicPhase b = e (ε (hyPolar (hpq2 (b.1, 0)) (hpq2 (0, b.2)))) by
      simp [hε, thetaCharacteristicPhase, hyPolar, hpq2, point2, hcLe2, dotProduct], hγ, (u₁ _ (up d (LatticeResidues.nsmul_torsion_rep_mem M₀ _))).2 _
      (up d (LatticeResidues.nsmul_torsion_rep_mem M₀ _)), invariant_under_congruence thetaRel M₀ (fun x k => one hMaxAtTriple x (up ⟨2, by ring⟩ k)) (LatticeResidues.nsmul_torsion_rep_mem M₀ _)
      (LatticeResidues.nsmul_torsion_rep_mem M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, RealizesAutAction (Λ := periodLattice3 X.Ω) (thetaLevel M X.Ω) σ φ := by
    refine RowIndex.exists_hom_realizing_aut_action (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.jet_block_map_eq_top (conjugateMap A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := exists_torsion_preimage_of_action (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := exists_torsion_preimage_of_action (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := aut_conjugate_of_torsion_case t (fin (by decide) (.trans (by decide) hNormOne10)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans hNormOne10
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = remaining_condition X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (aut_conjugate_iff_sub_mem (tor (by decide) four_ne_zero) (aut_conjugate_level_four_of_multiple k₀ (hφ _ _ hw.symm))).1 four

end PeriodLatticeRealization
