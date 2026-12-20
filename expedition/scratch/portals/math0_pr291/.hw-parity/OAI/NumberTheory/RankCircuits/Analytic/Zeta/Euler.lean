/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Split
import OAI.NumberTheory.RankCircuits.XL.Seed.Paint
public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Evaluate the real moments using the Hecke series of the trivial character. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open DirSeries PNT NumberField Real
open scoped ENNReal

variable (K : Type*) [Field K]

def coeff (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p * (gfac K q.p : ℝ) else 0

def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k

def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))

lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by unfold coeff; split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)

lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]

lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  cash [q.k_pos] unfold [von, lc, PP.y]

variable [NumberField K] [IsGalois ℚ K] {σ : ℝ}

lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  unfold coeff
  split
  · cash [factor_count K q.p, efac_pos K q.p] unfold [d]
  exact (d_pos K).le

lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    cash [q.k_pos, coeff_nonneg K q, coeff_le K q] unfold [lc]

lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'

lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'

lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩

lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by cash [q.y_pos])) (lc_nonneg K q)

open XL.Seed
open scoped Classical

omit [IsGalois ℚ K] in
private lemma gfac_eq_card (p : Nat.Primes) : gfac K p = (above K p).card := by
  have eq : (bp p).primesOver (𝓞 K) =
      IsDedekindDomain.HeightOneSpectrum.asIdeal '' (above K p : Set (V K)) := by
    ext P
    constructor
    · rintro ⟨hp,ho⟩
      let v : V K := ⟨P,hp,Ideal.ne_bot_of_liesOver_of_ne_bot (bp_nonzero p) P⟩
      refine ⟨v,mem_above.mpr (Subtype.ext ?_),rfl⟩
      change (P.under ℤ).absNorm = _
      rw [← Ideal.over_def P (bp p)]
      simp [bp]
    · rintro ⟨v,hv,rfl⟩
      obtain rfl := mem_above.mp hv
      exact ⟨inferInstance,⟨(V.under_eq v).symm⟩⟩
  rw [gfac,eq,Set.ncard_image_of_injective _
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective,Set.ncard_coe_finset]

private lemma trivial_log :
    (Paint.echo ∅ (0 : Tint K)).logWt = fun q ↦ (lc K q : ℂ) := by
  funext q
  have h (v : V K) (hv : v ∈ above K q.p) :
      (Paint.leaf ∅ 0 v).echo q = if ffac K q.p ∣ q.k then (ffac K q.p : ℂ) else 0 := by
    have hp := mem_above.mp hv
    have : v.asIdeal.LiesOver (bp q.p) := ⟨by rw [← hp]; exact v.under_eq.symm⟩
    have he : ffac K q.p = v.f := Ideal.inertiaDegIn_eq_inertiaDeg (bp q.p) v.asIdeal Gal(K/ℚ)
    simp [Paint.leaf_apply,Paint.val_atom,he,hp]
  rw [Echo.logWt,Paint.echo_apply,Finset.sum_congr rfl h,Finset.sum_const,lc,coeff,gfac_eq_card]
  split <;> simp [nsmul_eq_mul, mul_comm]

lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  let a (J : D K) := if 0 ≤ J then exp (-σ * log J.norm) else 0
  have h : HasSum (fun J ↦ (a J : ℂ)) (exp (logits K σ).re : ℂ) := by
    have h := Paint.hasSum ∅ (0 : Tint K) (s := σ) hs
    rw [Echo.L, trivial_log] at h
    rw [Complex.ofReal_exp, (sum_real_logits K hs).2]
    refine h.congr_fun fun J ↦ ?_
    by_cases hj : 0 ≤ J <;> simp [Paint.ink,Paint.val,Away.empty,hj,a]
  have hr := Complex.hasSum_ofReal.mp h
  have ha (J) : 0 ≤ a J := by unfold a; split <;> positivity
  have hs' := zero_lt_one.trans hs
  let e : D K ≃ Zeta.FI K := (Equiv.neg _).trans ⟨D.fi,XL.Seed.FI.fac,D.fac_fi,D.fi_fac⟩
  rw [moment, lintegral_charge K (show Measurable (fun t ↦ ep (σ*t)) by fun_prop),
    Point.integrate ((continuous_ep.measurable.fun_comp
      (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W), ← e.tsum_eq,
    ENNReal.ofReal_mul (infFactor_pos K hs').le, ← hr.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg ha hr.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun J ↦ ?_
  have hj : 1 ≤ (-J).fi ↔ 0 ≤ J := by rw [← D.fi_zero,D.fi_le,neg_nonpos]
  rw [show e J = (-J).fi from rfl,cell_charge K _ hs',if_congr hj rfl rfl]
  unfold a
  split
  · rw [D.fi_neg,mass_inv,mul_neg,neg_mul]; rfl
  simp

end OAI.NumberTheory.RankCircuits.Zeta
