import AbelianVarieties.EffectiveTheta.Tangent.Family
import AbelianVarieties.EffectiveTheta.ModularAction.Composition

namespace ThetaBound

open AnalyticThetaSeries.K AnalyticThetaSeries.K.ThetaTorsionValues Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M} {γ : Move (Fin g)}

private theorem torsion_add (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    torsion n (l + l') = torsion n l + torsion n l' := by
  rw [torsion, lat_add, smul_add, torsion, torsion]

private theorem torsion_neg (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : torsion n (-l) = -torsion n l := by
  ext <;> simp [torsion, lat]

private theorem exists_eq_up_add (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : ThetaIndex (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := red (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : ThetaIndex (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem Congruent.symm (h : Congruent N a a') : Congruent N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [torsion_neg, ← hl, neg_sub]⟩

theorem Congruent.of_dvd (hM : M ≠ 0) (hN : N ∣ M) (h : Congruent N a a') : Congruent M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion, torsion, lat_smul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem congruent_add_pt (a : V (Fin g)) (b : ThetaIndex (Fin g) N) : Congruent N (a + pt b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, pt_eq, torsion]⟩

theorem congruent_zero_iff : Congruent N a 0 ↔ ∃ l, a = torsion N l := by
  simp only [Congruent, sub_zero]

theorem Congruent.exists_pt (hN : N ≠ 0) (h : Congruent N a' a) : ∃ b : ThetaIndex (Fin g) N, Congruent 1 a' (a + pt b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := exists_eq_up_add hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, pt_eq, torsion, torsion, lat_add, lat_smul, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem Move.exists_pt (γ : Move (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : ThetaIndex (Fin g) N) :
    ∃ b' : ThetaIndex (Fin g) N, Congruent 1 (γ.map (a + pt b')) (γ.map a + pt b) := by
  have h : Congruent N (γ.map (γ.map.symm (γ.map a + pt b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact congruent_add_pt _ _
  obtain ⟨b', hb⟩ := ((γ.congruent _ _ _).1 h).exists_pt hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.congruent _ _ _).2 hb.symm⟩

theorem Move.exists_pt_zero (γ : Move (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : Congruent M a 0) :
    ∃ b : ThetaIndex (Fin g) M, Congruent 1 (γ.map (pt b)) a := by
  have h' : Congruent M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.of_dvd hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.congruent _ _ _).1 h').exists_pt hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.congruent _ _ _).2 hb.symm⟩

theorem Congruent.exists_jet_eq (hP : JetPeriodic) (h : Congruent 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, Congruent M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, InSiegelHalfSpace₂ Ω → ∀ j, jet Ω a' j = η * jet Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [torsion, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω hΩ j => hm ▸ (hP g Ω hΩ a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := congruent_zero_iff.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h0' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), torsion, sym_smul_left, sym_lat]
    congr 1
    push_cast
    field_simp

theorem norm_wronskian_congr (hP : JetPeriodic) (hΩ : InSiegelHalfSpace₂ Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, Congruent 1 (A i) (A' i)) : ‖wronskian Ω A‖ = ‖wronskian Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).exists_jet_eq hP
  have h3 : wronskian Ω A = (∏ i, η i) * wronskian Ω A' := by
    simp only [wronskian, h2 _ Ω hΩ]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_mul_jet (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * jet Ω (A i) j).det = (∏ i, η i) * wronskian Ω A := by
  exact det_mul_column η _

theorem norm_ex_real (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem Estimates.exists_wronskian_ne (hP : JetPeriodic) (hA : ModularAction) (h : Estimates N R F) (hN : N ≠ 0)
    (hΩ : InSiegelHalfSpace₂ Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → ThetaIndex (Fin g) N, (wronskian Ω fun i => a + pt (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω hΩ
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' hΩ hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.exists_pt a hN (I i)
  rw [← norm_wronskian_congr hP (h.siegel Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + pt (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.norm_phase _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem Estimates.immersion_level (hP : JetPeriodic) (hA : ModularAction) (h : Estimates N R F) (hN : N ≠ 0) :
    Immersion g N := by
  intro Ω hΩ a h0
  obtain ⟨I, hI⟩ := h.exists_wronskian_ne hP hA hN hΩ a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ex_ne _) hI
    ((det_mul_jet Ω (fun i => ex (sym (pt (I i)) a)) fun i => a + pt (I i)).symm.trans (congrFun h0 I))

theorem exists_meetsClasses (hP : JetPeriodic) (hC : NullInClass) (hM : M ≠ 0) (h₄ : 4 ∣ M) (hΩ : InSiegelHalfSpace₂ Ω) :
    ∃ χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M, MeetsClasses χ ∧ ∀ c, ThetaSeriesValue Ω (pt (χ c)) ≠ 0 := by
  have key (c : ThetaIndex (Fin g) 2) : ∃ b : ThetaIndex (Fin g) M, Congruent 2 (pt b) (torsion 4 (up c)) ∧ ThetaSeriesValue Ω (pt b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω hΩ (torsion 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.of_dvd hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((congruent_zero_iff.2 ⟨_, rfl⟩).of_dvd hM h₄)).exists_pt hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.exists_jet_eq hP
    refine ⟨b, (hb.symm.of_dvd two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω hΩ a).1, hη Ω hΩ, (hP g Ω hΩ _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := congruent_zero_iff.1 hq
  obtain ⟨c, l', rfl⟩ := exists_eq_up_add two_ne_zero l
  refine ⟨c, (h1 c).trans (Congruent.symm ⟨l', ?_⟩)⟩
  rw [torsion_add, add_sub_cancel_left, torsion, torsion, lat_smul, smul_smul]
  norm_num

end ThetaBound
