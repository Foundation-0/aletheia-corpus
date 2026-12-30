module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem fiberHeightError_le {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    twistedFiberError C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc twistedFiberError C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold twistedFiberError; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem off_rat {k : ℕ} (E : Arith.IntegerNodeData A k) (hg : ∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.Off (qq (Q, 1)) :=
  off_of_ne E.toData (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem height_fib_exact (hA : HeightLaws d C) {k : ℕ} (E : Arith.IntegerNodeData A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.fib (qq (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.fib (qq (Q, 1))).ctr * (∑ v, nrm (E.z v).ctr - nrm (E.fib (qq (Q, 1))).ctr)) +
      (k + 1) * twistedFiberError C k R E.H := by
  obtain ⟨main, gains, -⟩ := hA.twistedFiber E R (Q, 1) (.triv A) hR isCoprime_one_right (off_rat E hg hQ)
    (by simp [Arith.Twist.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have prox : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [Arith.IntegerNodeData.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => gains v
  rw [prox] at main
  simp only [d.Dnu_triv, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem height_fib (hA : HeightLaws d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ {k : ℕ} (E : Arith.IntegerNodeData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.fib (qq (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.fib (qq (Q, 1))).ctr * (∑ v, nrm (E.z v).ctr - nrm (E.fib (qq (Q, 1))).ctr)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [ev_lam_ge (8 * C), ev_lam_ge 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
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

def zData {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.Fin' (z v)) (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R) :
    Arith.IntegerNodeData A k where
  toData := nodeData (fun v w h => by simpa [node, Fin.ext_iff] using h) z R hz
  gz v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include h₀

theorem most_not_dvd (C₁ : ℝ) : ∀ᶠ s : Sc in adm, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_pow_nine_le_primeCount h₀, ev_J_ge (2 * C₁ + 2), ev_J 1 2, ev_pos] with s hn hC h2 ⟨ht, htl, hlJ⟩ k Q hQ hk hlog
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
theorem exists_label : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.Fin' z ∧ HarderNarasimhan.IsIntegerLabel z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mean| ≤ 2 ∧ d.D z ≤ lo s.eta s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => ∀ a b, dist (A.reduceFiltration p.1 z) (loNNReal s.eta s.lam • (a ⊞₂ b)) ≤
        lo s.eta s.lam * (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b) + 3 := by
  obtain ⟨C', hbox⟩ := op_box hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [hbox, eventually_windowParameterBounds, ev_lam 8 1, ev_pos] with s hbox hw h8 ⟨ht, htl, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hD₁ hD₂
  rw [pow_one] at hbox h8
  have hlo : 0 ≤ lo s.eta s.lam := by linarith [hw.lo_ge]
  have e : (loNNReal s.eta s.lam : ℝ) = lo s.eta s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := hbox y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hD₁ hD₂
  obtain ⟨z, fin, mesh, hD, near, mean⟩ := (hw₀.smul hA (loNNReal s.eta s.lam)).round hA one_pos
    (Nat.le_ceil (loNNReal s.eta s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, mesh_iff_intLab.1 mesh, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.eta s.lam * s.ti 1 ≤ 1 := by
      rw [Sc.ti, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (lipschitz_dist_reduction_le p.1 _ _).trans near
    rw [Arith.reduceFil_smul] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_box _ _ a b))
    have h₅ := dist_triangle (A.reduceFiltration p.1 z) (loNNReal s.eta s.lam • A.reduceFiltration p.1 w) (loNNReal s.eta s.lam • (a ⊞₂ b))
    rw [HCone.dist_smul, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem red_fib (C₁ : ℝ) : ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    Most (2 * s.ti 1) fun p => ∀ x, dist (A.reduceFiltration p.1 ((zData z R hf hz).fib (qq (Q, 1))))
      ((𝒮 p).inc (hZ p.1 (node k) x Q)) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).inc (x v)) + 1 := by
  filter_upwards [op_fib hA h₀ 5, most_not_dvd h₀ C₁, eventually_error_pos_antitone, ev_pos]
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
