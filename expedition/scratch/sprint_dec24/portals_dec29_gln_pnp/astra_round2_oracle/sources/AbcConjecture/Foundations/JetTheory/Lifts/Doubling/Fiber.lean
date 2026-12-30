module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Curve
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem pow_add_pow_le {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_mul {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_redF_ctr_le (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.reduceFiltration P y.ctr) a ≤ |y.mean| + dist (A.reduceFiltration P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((lipschitz_dist_reduction_le P _ _).trans_eq (dist_center_self₂ (L := A.M.Sub Unit) A.mass y)) _)

theorem abs_nrm_sub_red {P : Nat.Primes} {lam η : ℝ} (S : Site (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |nrm y - nrm x| ≤ dist (A.reduceFiltration P y) (S.inc x) := by
  rw [← (mean_reduction_and_norm_reduction P y).2, ← (S.inc_mean x).2]
  exact abs_nrm_sub_le _ _

theorem isRat_fib (hA : HeightLaws d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).mean| ≤ 2) :
    let h := (zData z R hf hz).fib (qq (Q, 1))
    |h.mean| ≤ 2 * k ∧ IsRat d h.ctr (k * R + 2 * k) (d.D h) := by
  intro h
  have off := off_rat (zData z R hf hz) (fun _ => rfl) hQ
  have e : (zData z R hf hz).hn.fib (qq (Q, 1)) = h := HarderNarasimhan.Data.hnCurve_fiber_of_off _ off
  have mean : |h.mean| ≤ 2 * k := by
    rw [← e, HarderNarasimhan.Data.mean_fib _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_mul hm).trans_eq (mul_comm _ _))
  have RR : (zData z R hf hz).RR = k * R := by simp [HarderNarasimhan.Data.RR, zData, nodeData]
  have range : InRange h (k * R) := by
    have := (mesh_iff_intLab.2 ((zData z R hf hz).intLab_fib off.1)).2
    rwa [e, RR, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.ctr hA (Arith.fin_fib _ hf _) range).mono (by linarith) le_rfl⟩

theorem budget_eventually_total_error_small (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in adm, √(wd s.eta) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.eta s.lam * (√(wd s.eta) / (16 * √n * √s.t)) ∧ s.eta ≤ 1 / √s.t := by
  filter_upwards [eventually_windowParameterBounds, ev_sqrt_wd, ev_lam (768 * √n) (κ + 2), ev_pos] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htl, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(wd s.eta) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lo_ge
  · calc s.eta = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure Setup (d : Degree A) {s : Sc} (𝒮 : Fam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : NameSampleSpace → ℤ
  Y : NameSampleSpace → ℤ
  locX : Loc X
  locY : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  rat₁ : IsRat d y₁ (s.t + 1) D₁
  rat₂ : IsRat d y₂ (s.t + 1) D₂
  lift₁ : IsLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.TowerInterpolant j α) X
  lift₂ : IsLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → Ren
  E₁ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  unif : ∀ p, Unif (pair (E₁ p) (E₂ p))
  hat : ∀ p v, Hat s (ln (E₁ p) (E₂ p) (node k v)) (variableMap₂ (g v) X) ∧ Hat s (E₂ p) (variableMap₂ (g v) Y)

abbrev Setup.x {s : Sc} {𝒮 : Fam A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeWindow₂ C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (ln (U.E₁ p) (U.E₂ p) (node k v)) (U.E₂ p)

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem exists_labels : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.Fin' (z v)) ∧ (∀ v, HarderNarasimhan.IsIntegerLabel (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mean| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.eta s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      Most (ε₁ + ε₂ + s.ti 1) fun p => ∀ v,
        dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).inc (U.x p v)) ≤ lo s.eta s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hlab⟩ := exists_label hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hlab, eventually_windowParameterBounds, ev_lam_ge 0] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hD₁ hD₂
  obtain ⟨z, R, fin, int, hR, mean, hD, near⟩ := hlab _ _ _ _ U.rat₁ U.rat₂ hD₁ hD₂
  refine ⟨fun v => U.g v • z, R, fun v => fin.mv _, fun v => mesh_iff_intLab.1
    ((g_step_range (U.g v)).2 (mesh_iff_intLab.2 int)), hR, fun v => by rwa [(g_mean _ _).2], ?_, ?_⟩
  · exact sum_le_mul fun v => (d.D_mv (U.g v) fin).trans_le hD
  · refine ((U.lift₁.and U.lift₂).and near).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduction_smul]
    refine dist_move (𝒮 p) hj hα U.locX U.locY (fun E E' hE hE' => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [lab, Site.inc_smul, Site.inc_box]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.eta s.lam := by linarith [hw.lo_ge]
    gcongr
    exacts [h₁ E hE, h₂ E' hE']

theorem exists_curve (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.eta s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (nrm h * (∑ v, a v - nrm h))) ∧
      Most (ε₁ + ε₂ + 3 * s.ti 1) fun p => (∀ v, k * |a v - nrm (U.x p v)| ≤ k * (lo s.eta s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFiltration p.1 h) ((𝒮 p).inc (hZ p.1 (node k) (U.x p) Q)) ≤ k * (lo s.eta s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, hlab⟩ := exists_labels (n := n) hA h₀
  obtain ⟨c₂, hht⟩ := height_fib hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hlab, hht, red_fib (n := n) hA h₀ C₁, eventually_windowParameterBounds, ev_J 1 c₁, ev_J 2 2, ev_pos, ev_lam_ge 4]
    with s hlab hht hred hw hc₁ hJ₂ ⟨_, _, hlJ⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkl hQ hlog hα hD₁ hD₂
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJ : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.eta s.lam := by linarith [hw.lo_ge]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJ two_ne_zero
  have hJ₃ : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJ (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, near⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hD₁.trans hJ₃) (hD₂.trans hJ₃)
  obtain ⟨hmean, hrat⟩ := isRat_fib hA hf hz hQ mean
  have hht := hht (zData z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (hkl.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ hkl hR hlog (hD.trans <|
    calc k * (lo s.eta s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.eta s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => nrm (z v).ctr, hrat.mono ?_ (hht.trans ?_),
    (near.and hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact hkl.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.eta s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.eta s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (pow_add_pow_le (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, nrm (z v).ctr - _)) + _ ≤ _
    linarith
  · have := (abs_nrm_sub_red (𝒮 p) _ _).trans ((dist_redF_ctr_le p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_redF_ctr_le p.1 _ _).trans (add_le_add hmean (h₂ (U.x p))), sum_le_mul h₁]

theorem exists_fibre (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(wd s.eta) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.slope * Real.log Q + s.lam ^ C') ∧
      Most (ε₁ + ε₂ + 3 * s.ti 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).inc
        ((𝒮 p).T.TowerInterpolant j (α - 1 / k) (ln (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.TowerInterpolant j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.ti 1 + 2 * s.eta * √(wd s.eta) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hcur⟩ := exists_curve (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [hcur, budget_eventually_total_error_small hn κ, eventually_windowParameterBounds, ev_lam 2 κ, ev_pos, ev_lam_ge 4, eventually_primeCount_pos h₀]
    with s hcur ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hlJ⟩ hl hnP 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkt hQ hlog hα hα' hε hD₁ hD₂
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.eta s.lam := by linarith [hw.lo_ge]
  have one : 1 ≤ k * lo s.eta s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : PrimeWindow₂ C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (hkt.trans hκ).trans (hlJ.trans (this.trans p.2.1))
  obtain ⟨h, a, hrat, good⟩ := hcur 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (hkt.trans hκ) hQ hlog
    ⟨by linarith, hα'⟩ hD₁ hD₂
  have hti : s.ti 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * loNNReal s.eta s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.eta s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, loNNReal, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (hrat.smul hA ((k : ℝ≥0) * loNNReal s.eta s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.ti 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (share_nonneg U.lift₁ hnP) (share_nonneg U.lift₂ hnP)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.exists_good small hnP
    have hβ : k * (lo s.eta s.lam * (ε₁ + ε₂) + 6) ≤ lo s.eta s.lam * √(wd s.eta) / (8 * √n * √s.t) :=
      calc _ = lo s.eta s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.eta s.lam * (√(wd s.eta) / (16 * √n * √s.t)) +
            lo s.eta s.lam * (√(wd s.eta) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := height_loc hw (by linarith) hj hk (hkp p) hα hα' (U.unif p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((abs_nrm_sub_red (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.slope]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [Arith.reduceFil_smul]
    refine dist_target (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.unif p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.eta s.lam * (12 * s.ti 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lo_ge
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end AbcFoundations.JetTheory.Double
