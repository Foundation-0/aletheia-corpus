module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Basic
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Curve

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.AbcNumberFields.LiftsT.height_fib (hA : HeightLaws d C) (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {k : ℕ} (E : Arith.IntegerNodeData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.fib (qq (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.fib (qq (Q, 1))).ctr * (∑ v, nrm (E.z v).ctr - nrm (E.fib (qq (Q, 1))).ctr)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_lam_ge (8 * C) (AbcNumberFields.LiftsT.T_8 C),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (height_fib_exact hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ twistedFiberError C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold twistedFiberError
    positivity
  calc (k + 1) * twistedFiberError C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact fiberHeightError_le hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.AbcNumberFields.LiftsT.most_not_dvd (C₁ : ℝ)
    [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_pow_nine_le_primeCount_atScale h₀,
    AbcNumberFields.LiftsT.ev_J_ge (2 * C₁ + 2) (AbcNumberFields.LiftsT.T_22 C₁),
    AbcNumberFields.LiftsT.ev_J 1 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos] with s hn hC h2 ⟨ht, htl, hlJ⟩ k Q hQ hk hlog
  have hl : 0 < s.lam := by linarith
  have hJ : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, Most (s.ti 2) fun p : PrimeWindow₂ C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine Most.not_dvd (by omega) ?_
    have hv : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hlJ)
    have hv0 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.ti 2 * s.J ^ 9 := by
      rw [Sc.ti, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJ (by norm_num)
    have h₃ : 0 ≤ s.ti 2 := by unfold Sc.ti; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.ti 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (Most.forall_fin one).mono ?_ fun _ h => h
  calc k * s.ti 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.ti; gcongr
    _ = s.ti 1 := by unfold Sc.ti; field_simp
include hA
theorem _root_.AbcNumberFields.LiftsT.exists_label_Double
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ ((AbcNumberFields.LiftsT.tt s) + 1) D₁ →
    IsRat d y₂ ((AbcNumberFields.LiftsT.tt s) + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.Fin' z ∧ HarderNarasimhan.IsIntegerLabel z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mean| ≤ 2 ∧ d.D z ≤ lo (AbcNumberFields.LiftsT.eta s) s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => ∀ a b, dist (A.reduceFiltration p.1 z) (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam • (a ⊞₂ b)) ≤
        lo (AbcNumberFields.LiftsT.eta s) s.lam * (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b) + 3) := by
  obtain ⟨C', eqn1, hbox⟩ := AbcNumberFields.LiftsT.op_box hA h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hbox,
    AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.ev_lam 8 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos] with s hbox hw h8 ⟨ht, htl, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hD₁ hD₂
  clear eqn1
  rw [pow_one] at hbox h8
  have hlo : 0 ≤ lo (AbcNumberFields.LiftsT.eta s) s.lam := by linarith [hw.lo_ge]
  have e : (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) = lo (AbcNumberFields.LiftsT.eta s) s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := hbox y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hD₁ hD₂
  obtain ⟨z, fin, mesh, hD, near, mean⟩ := (hw₀.smul hA (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam)).round hA one_pos
    (Nat.le_ceil (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam * ((AbcNumberFields.LiftsT.tt s) + 1 + ((AbcNumberFields.LiftsT.tt s) + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, mesh_iff_intLab.1 mesh, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ (AbcNumberFields.LiftsT.tt s) + 1 + ((AbcNumberFields.LiftsT.tt s) + 1) + 1 by linarith)
    nlinarith
  · have hti : lo (AbcNumberFields.LiftsT.eta s) s.lam * s.ti 1 ≤ 1 := by
      rw [Sc.ti, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (lipschitz_dist_reduction_le p.1 _ _).trans near
    rw [Arith.reduceFil_smul] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_box _ _ a b))
    have h₅ := dist_triangle (A.reduceFiltration p.1 z) (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 w) (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam • (a ⊞₂ b))
    rw [HCone.dist_smul, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem _root_.AbcNumberFields.LiftsT.red_fib (C₁ : ℝ)
    [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    Most (2 * s.ti 1) fun p => ∀ x, dist (A.reduceFiltration p.1 ((zData z R hf hz).fib (qq (Q, 1))))
      ((𝒮 p).inc (hZ p.1 (node k) x Q)) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).inc (x v)) + 1 := by
  filter_upwards [AbcNumberFields.LiftsT.op_fib hA h₀ 5 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.most_not_dvd h₀ C₁,
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_pos]
    with s exists_place_above₆ hdvd ⟨_, _, _, anti⟩ ⟨ht, htl, hlJ⟩ 𝒮 k z R Q hf hz hQ hk hR hlog hD
  have hl : 2 ≤ s.lam := ht.trans htl
  have RR : ((zData z R hf hz).RR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (zData z R hf hz).RR = k * R := by simp [HarderNarasimhan.Data.RR, zData, nodeData]
    rw [this, Nat.cast_mul]
    gcongr
  have exists_place_above₆ := exists_place_above₆ (zData z R hf hz) (RR.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (exists_place_above₆.and (hdvd k Q hQ hk hlog)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hlJ.trans (this.trans p.2.1))
    let D := nodeData (M := (A.res p.1).M) (node_injective _ p.1 hkp) (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => Arith.isIntegerLabel_reduceFil _ (hz v)
    have off : D.Off ((Q : ℤ), (1 : ℤ)) := off_of_ne D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist_fib_le (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.ti 5 ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((zData z R hf hz).H : ℝ) * (zData z R hf hz).RR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end AbcFoundations.JetTheory.Double
