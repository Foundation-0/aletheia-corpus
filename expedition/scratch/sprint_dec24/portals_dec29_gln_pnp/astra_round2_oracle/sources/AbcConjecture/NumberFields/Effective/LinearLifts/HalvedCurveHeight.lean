import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.NumberFields.Effective.LinearLifts.HalvedLabels
import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Curve
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Fiber

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node lab zData)
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

namespace HalvedCurveOf

theorem coe_total (t : ℝ) : (total t : ℝ) = 2 + (halves t : ℝ) / 2 := by
  simp [total]

theorem card_le {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((halves t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (halves t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_two_add (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (share v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, HalvedLabels.sum_share]
  simp
  ring

theorem mul_sub_le {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem two_add_le {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem card_mul_le {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (hR0 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR hR0 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem height_le_pow {T c l J D₁ D₂ : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (hD₁ : D₁ ≤ J ^ 2 / 2) (hD₂ : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (hJ7 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have hl7 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans hJ7
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right hJ (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have e3 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem fibre_height_le {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (hTc : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := Double.pow_add_pow_le hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) hTc
  have c3 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end HalvedCurveOf

open HalvedCurveOf in
theorem halvedCurveOf : HalvedCurveOf := by
  intro room labels red lines defect slo K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ hlog he₁ he₂ hD₁ hD₂
  obtain ⟨hT, hal, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans hT
  have hl : tt s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans hal
  have t1 : (1 : ℝ) ≤ tt s := by linarith
  have hl6 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.eventually_window_atScale s hW.ok
  have hnP := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.eventually_primeCount_pos_atScale (C₀ := 10) le_rfl) s hW.ok
  have hJ7 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.beta_lower_bound; omega)).trans hbe
  have hl7 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have hJ : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((halves (tt s) + 2 : ℕ) : ℝ) ≤ s.lam := card_le ht hl
  have hk' : (halves (tt s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have hT0 : (total (tt s) : ℝ) = 2 + (halves (tt s) : ℝ) / 2 := coe_total _
  have hH0 : (0 : ℝ) ≤ halves (tt s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (eta s) s.lam := hw.lo_ge
  have hlo' : lo (eta s) s.lam ≤ s.lam := hw.lo_le
  have hTlo : 1 ≤ (total (tt s) : ℝ) * lo (eta s) s.lam := by rw [hT0]; nlinarith
  obtain ⟨y, z, R, r, hR, hv, hDz, near⟩ := labels U hA hW hj hD₁ hD₂
  choose hf hz hmean hy hzy hcy using hv
  have hDJ : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (height_le_pow (by rw [hT0]; positivity)
    (by rw [hT0]; linarith) (by linarith) hlo' hD₁ hD₂ (by linarith) hJ7)
  have hred := red z R Q hf hz hA hW.ok hQ hk hR hlog hDJ
  obtain ⟨hmh, hrat⟩ := Double.isRat_fib hA hf hz hQ hmean
  obtain ⟨_, rfl, hht⟩ := AbcNumberFields.LiftsT.height_fib hA 2
  have hk2 : ((halves (tt s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := AbcNumberFields.LiftsT.eventually_adm.1 hht s hW.ok (zData z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hk2 hR
  generalize (zData z R hf hz).fib (qq (Q, 1)) = h₀ at hmh hrat hhf hred
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (nrm h₀.ctr * (∑ v, nrm (z v).ctr - nrm h₀.ctr)) + s.lam ^ 15
    at hhf
  push_cast at hmh
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (Double.share_nonneg U.lift₁ hnP) (Double.share_nonneg U.lift₂ hnP)
  have her : er s 5 ≤ 10⁻¹ := by
    have h1 : (tt s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.ti 1 ≤ 10⁻¹ := by
    rw [Sc.ti, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, hnear, hredp⟩ := (near.and hred).exists_good (by linarith) hnP
  have hroom := room hW p
  have hε5 : ε₁ + ε₂ ≤ 2 * (tt s)⁻¹ ^ 5 := by
    have e5 : er s 5 = (tt s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, heν, hprod⟩ := slo hroom hj hε0 hε5
  have hline := (lines (𝒮 p) hroom hj (U.unif p)).2
  have hdef := defect (r := r) (r₀ := 2) (fun v => A.reduceFiltration p.1 (y v)) (fun v => A.reduceFiltration p.1 (z v).ctr) (Q : ℤ)
    hroom hν hline heν fun v => ⟨(mean_reduction_and_norm_reduction p.1 (y v)).2.trans (hy v), (hnear v).trans (by linarith),
      (mean_reduction_and_norm_reduction p.1 _).1.trans (Fil.mean_centered (mass_arith A) _),
      by rw [← Arith.reduceFil_smul]; exact (lipschitz_dist_reduction_le p.1 _ _).trans (hcy v)⟩
  have hr : r ≤ lineNorm (eta s) s.lam j + (lo (eta s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : nrm (A.reduceFiltration p.1 (y 0)) ≤ dist (A.reduceFiltration p.1 (y 0)) ((𝒮 p).inc (U.x p 0)) + nrm ((𝒮 p).inc (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : nrm ((𝒮 p).inc (U.x p 0)) = lineNorm (eta s) s.lam j := (hline _).1
    rw [(mean_reduction_and_norm_reduction p.1 (y 0)).2, hy 0] at h1
    linarith [hnear 0]
  have hS : ∑ v, nrm (z v).ctr ≤ 2 * ((halves (tt s) : ℝ) + 2) + (2 + (halves (tt s) : ℝ) / 2) * r := by
    rw [← sum_two_add]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : nrm (z v).ctr ≤ dist (z v).ctr (share v • y v) + nrm (share v • y v) := dist_triangle _ _ _
    rw [nrm_smul, hy v] at h1
    linarith [hcy v]
  have hza : ∑ v, dist (A.reduceFiltration p.1 (z v)) (A.reduceFiltration p.1 (z v).ctr) ≤ 2 * ((halves (tt s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (Double.dist_redF_ctr_le p.1 _ _).trans (by rw [dist_self]; linarith [hmean v])
  have hD := (Double.dist_redF_ctr_le p.1 h₀ _).trans (add_le_add hmh ((hredp fun v => A.reduceFiltration p.1 (z v).ctr).trans
    (add_le_add hza le_rfl)))
  have hnh : nrm (hZ p.1 (node _) (fun v => A.reduceFiltration p.1 (z v).ctr) (Q : ℤ)) ≤
      nrm h₀.ctr + dist (A.reduceFiltration p.1 h₀.ctr) (hZ p.1 (node _) (fun v => A.reduceFiltration p.1 (z v).ctr) (Q : ℤ)) := by
    have h1 := dist_triangle (hZ p.1 (node _) (fun v => A.reduceFiltration p.1 (z v).ctr) (Q : ℤ)) (A.reduceFiltration p.1 h₀.ctr) 0
    have h2 : dist (A.reduceFiltration p.1 h₀.ctr) 0 = nrm h₀.ctr := (mean_reduction_and_norm_reduction p.1 _).2
    have h3 := dist_comm (hZ p.1 (node _) (fun v => A.reduceFiltration p.1 (z v).ctr) (Q : ℤ)) (A.reduceFiltration p.1 h₀.ctr)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, nrm (A.reduceFiltration p.1 (z v).ctr) = ∑ v, nrm (z v).ctr :=
    Finset.sum_congr rfl fun v _ => (mean_reduction_and_norm_reduction p.1 _).2
  rw [hsa] at hdef
  have hNL : normLoss (tt s) (eta s) s.lam (lineNorm (eta s) s.lam j) (lo (eta s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((halves (tt s) : ℝ) + 2) =
      normLoss (tt s) (eta s) s.lam (lineNorm (eta s) s.lam j) (lo (eta s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold normLoss
    ring
  have hdiff : ∑ v, nrm (z v).ctr - nrm h₀.ctr ≤
      normLoss (tt s) (eta s) s.lam (lineNorm (eta s) s.lam j) (lo (eta s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ total (tt s) := by rw [hT0]; positivity
  have hlo0 : 0 ≤ lo (eta s) s.lam := by linarith
  have hX : ∑ v, nrm (z v).ctr ≤ total (tt s) * (lineNorm (eta s) s.lam j + lo (eta s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [hT0]
    have := two_add_le hH0 (show r ≤ lineNorm (eta s) s.lam j + lo (eta s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have hwd : 0 ≤ wd (eta s) := by linarith [hw.wd_ge, hw.pos]
  have hslope : (total (tt s) : ℝ) * lo (eta s) s.lam * slope s =
      total (tt s) * ((1 + 3 / √(tt s)) * lo (eta s) s.lam ^ 2 * wd (eta s)) := by
    rw [AbcNumberFields.LiftsT.slope]
    ring
  have hfac : nrm h₀.ctr * (∑ v, nrm (z v).ctr - nrm h₀.ctr) ≤ total (tt s) * lo (eta s) s.lam * slope s := by
    rw [hslope]
    refine mul_sub_le dist_nonneg hT (by have := mul_nonneg hlo0 hε0; linarith) hX hdiff hprod (by positivity)
  have hlogQ := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.ctr, hrat.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact card_mul_le hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact fibre_height_le le_rfl hDz hlogQ hTlo (by linarith)
  · refine (near.and hred).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : halves (tt s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((hl7.trans hJ7).trans (this.trans q.2.1))
    have hc := Double.node_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [Site.inclusion_integerNodeFiber _ hc]
    have h4 : ∑ v, dist (A.reduceFiltration q.1 (z v)) ((𝒮 q).inc (share v • U.x q v)) ≤
        2 * ((halves (tt s) : ℝ) + 2) + (2 + (halves (tt s) : ℝ) / 2) * (lo (eta s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_two_add]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Site.inc_smul]
      have d1 := dist_triangle (A.reduceFiltration q.1 (z v)) (share v • A.reduceFiltration q.1 (y v)) (share v • (𝒮 q).inc (U.x q v))
      rw [HCone.dist_smul] at d1
      have d2 : dist (A.reduceFiltration q.1 (z v)) (share v • A.reduceFiltration q.1 (y v)) ≤ 2 := by
        rw [← Arith.reduceFil_smul]
        exact (lipschitz_dist_reduction_le q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (share v))
      linarith
    have h5 := (Double.dist_redF_ctr_le q.1 h₀ _).trans (add_le_add hmh ((h₂ fun v => (𝒮 q).inc (share v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [hT0]
    have := two_add_le hH0 (le_refl (lo (eta s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end AbcNumberFields.E.LiftsS
