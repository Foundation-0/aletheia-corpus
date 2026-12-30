module

public import AbcConjecture.Foundations.Places.Real.Place
public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences
public import AbcConjecture.Foundations.Places.Real.Limits.TowerTag

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale} {d : Degree A} (R : (sys d σ).Real)
  {𝔏 : Type} [RkLat 𝔏] (𝔘 : RkLat.IsUltra σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem mass_le (A : Arith) (_J : ℕ) : mass (A.M.Sub Unit) ≤ 1 := A.mass.le
def cls (lam : ℕ → ℕ) (y : ℕ → A.M.F) : Fil 𝔏 :=
  (𝔘.exists_fil 1 (mass_le A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure Fits (σ : RScale) (lam : ℕ → ℕ) : Prop where
  tend : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem Fits.ne_zero (hl : Fits σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tend.eventually_ne_atTop 0

private theorem cls_spec (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) :
    ip (cls 𝔘 lam y) (cls 𝔘 lam z) = ulim σ.𝒰 (fun J => ip ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.exists_fil 1 (mass_le A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        cls 𝔘 lam y ⊞₂ cls 𝔘 lam z ∧
      ∀ a, (cls 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.exists_fil 1 (mass_le A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [Fil.Within.clip_eq_self (hy.within J), Fil.Within.clip_eq_self (hz.within J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem cls_step (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (β : ℝ) :
    (cls 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(cls_spec 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.cls_congr (hl.ne_zero.mono fun J hJ => Fil.inv_smul_step hJ _ _)
theorem cls_step_le (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) {b β : ℝ} (h : b < β) :
    (cls 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (cls_step 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem le_cls_step (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (cls 𝔘 lam y).step β := by
  rw [cls_step 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem within_cls (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) : (cls 𝔘 lam y).Within c where
  low a ha := by
    refine top_le_iff.1 (𝔘.cls_top.ge.trans (le_trans (𝔘.cls_congr ?_).le (le_cls_step 𝔘 hl hy a)))
    filter_upwards [hl.ne_zero] with J hJ
    rw [← Fil.inv_smul_step hJ, (hy.within J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((cls_step_le 𝔘 hl hy h₂).trans ((𝔘.cls_congr ?_).trans 𝔘.cls_bot).le)
    filter_upwards [hl.ne_zero] with J hJ
    rw [← Fil.inv_smul_step hJ, (hy.within J).high b h₁, Pi.bot_apply]
theorem tendsto_inner_cls (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) :
    Tendsto (fun J => ip (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (ip (cls 𝔘 lam y) (cls 𝔘 lam z))) := by
  have bound : ∀ J, |ip ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (abs_coneInner_le _ _).trans (mul_le_mul ((hy.within J).nrm_le c.cast_nonneg (mass_le A J))
      ((hz.within J).nrm_le c.cast_nonneg (mass_le A J)) (nrm_nonneg _) c.cast_nonneg)
  rw [(cls_spec 𝔘 hy hz).1]
  refine (tendsto_ultralimit_of_bounded σ.𝒰 (.of_forall bound)).congr' (hl.ne_zero.mono fun J _ => ?_)
  simp only [coneInner_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem cls_const (hl : Fits σ lam) : (cls 𝔘 lam fun J => (Fil.const (lam J) : A.M.F)) = Fil.const 1 := by
  have hy := IsNarrowFiltrationSeq.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [Fil.const_step_of_le h]
    refine top_le_iff.1 (𝔘.cls_top.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (le_cls_step 𝔘 hl hy β)))
    exact Fil.const_step_of_le (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [Fil.const_step_of_lt h, (within_cls 𝔘 hl hy).high β (by simpa using h)]
theorem mean_cls (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) :
    Tendsto (fun J => (y J).mean / lam J) σ.𝒰 (𝓝 (cls 𝔘 lam y).mean) := by
  have lim := tendsto_inner_cls 𝔘 hl ((IsNarrowFiltrationSeq.const A lam).of_le (Nat.le_add_left 1 c)) (hy.of_le (Nat.le_add_right c 1))
  rw [cls_const 𝔘 hl, Fil.inner_const_left, one_mul] at lim
  refine lim.congr' (hl.ne_zero.mono fun J hJ => ?_)
  simp only [Fil.inner_const_left]
  field_simp
theorem cls_box (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) :
    cls 𝔘 lam (fun J => y J ⊞₂ z J) = cls 𝔘 lam y ⊞₂ cls 𝔘 lam z := by
  have _ := hl
  rw [← (cls_spec 𝔘 hy hz).2.1, cls]
  simp only [smul_box]
theorem dist_smul_cls (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • cls 𝔘 lam y) (cls 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [RkLat L] (a b : Fil L), dist (ξ • a) b ^ 2 = ξ ^ 2 * ip a a + ip b b - 2 * ξ * ip a b :=
    fun a b => by rw [dist_sq_eq, nrm_smul, coneInner_smul_left, coneInner_self, coneInner_self]; ring
  have lim := ((((tendsto_inner_cls 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendsto_inner_cls 𝔘 hl hz hz)).sub
    ((tendsto_inner_cls 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem cls_mv_step (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (g : ℕ → GG Name) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (cls 𝔘 lam fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)).step β = γ₀ ((cls 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, lip⟩ := 𝔘.exists_map 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FiniteLengthSystem.val_eq_length, A.act_length, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [cls_step 𝔘 hl hy, cls_step 𝔘 hl (hy.mv g), iInf_subtype', iInf_subtype',
    RkLat.map_iInf_of_directed γ.mono lip anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem slim_of_isIntegerLabel_le {r : ℕ → ℕ} (hy : ∀ J, A.Fin' (y J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (r J) ∧ r J ≤ c * lam J) :
    A.IsNarrowFiltrationSeq lam c y := fun J => ⟨(hy J).1, (hy J).2.1.of_le (hy J).2.2⟩
theorem tendsto_mean_mul_log (hl : Fits σ lam) (hz : A.IsNarrowFiltrationSeq lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • cls 𝔘 lam z).mean) := by
  rw [Fil.mean_smul]
  refine (hx.mul (mean_cls 𝔘 hl hz)).congr' (hl.ne_zero.mono fun J hJ => ?_)
  field_simp

theorem exists_tower (hl : Fits σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.Fin' (z J) ∧ HarderNarasimhan.IsIntegerLabel (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : RealTag A σ, l.IsBoundedBelowTag ∧ R.U l = ((place R 𝔘).joinMap (ξ • cls 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.Word U →
        d.bFin (l.S J) (l.t J) U = d.bFin (towerSub (z J) (r J)) (towerRow (x J) (r J)) U := by
  have T : TowerData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.IsNarrowFiltrationSeq lam c z := slim_of_isIntegerLabel_le fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.tag, T.floored, ?_, fun _ _ _ => rfl⟩
  have mem := (T.floored.U R).1
  have barC := fun S => ((place R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.pw (-(ξ * b')) ((place R 𝔘).bar ((cls 𝔘 lam z).step b)) ≤ R.U T.tag := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((Closed.uniformizerPow_le_uniformizerPow_iff _ (barC _) (barC _)).2 ((place R 𝔘).bar.mono (cls_step_le 𝔘 hl hs hb))).trans ?_
    rw [place_bar R 𝔘 _ word]
    exact (R.U_sh _ _).ge.trans (R.mono (T.sh_sub_le_tag b' word fun _ => le_rfl))
  have le : ((place R 𝔘).joinMap (ξ • cls 𝔘 lam z)).pt.1 ≤ R.U T.tag := by
    refine (place R 𝔘).nuTilde_le ((within_cls 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [HCone.zero_smul, Fil.zero_step]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(within_cls 𝔘 hl hs).low _ le_rfl] at this
        exact (Closed.uniformizerPow_anti (by simpa using hβ) (barC _)).trans this
      · rw [Place.bar_bot, Closed.uniformizerPow_bot]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine Closed.le_of_forall_le_piPow mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [Fil.smul_step hξ, show -β = -ε + -(β - ε) by ring, Closed.uniformizerPow_add _ _ (barC _)]
      exact (Closed.uniformizerPow_le_uniformizerPow_iff _ (R.C.power_mem_aux _ _ (barC _)) (R.mem _)).2 this
  refine (Closed.eq_of_le_of_vol_le ((place R 𝔘).joinMap _).pt.2 mem le ?_).symm
  exact (T.vol_le R (tendsto_mean_mul_log 𝔘 hl hs hx)).trans ((place R 𝔘).vol_nuTilde _).ge
theorem tendsto_bFin {l : RealTag A σ} (h : l.IsBoundedBelowTag) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.Word (U J)) :
    Tendsto (fun J => d.bFin (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.bSub (R.U (sub U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, vol⟩ := h.U R
  obtain ⟨pure, rk⟩ := pure_sub R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed.index_inf_uniformizerPow pure mem φ).2
  rw [← Closed.bSub_eq_idx pure mem (Closed.Bounded.mono hφ₀ h₁).2, Closed.pow_unit, mul_comm] at value
  have lim := (vol.sub (tendsto_ratVolume_fromCols_div R h hU φ)).add (rk.mul (σ.tendsto_log_Npow φ))
  have err := (((RScale.Cubic.const_mul l.rank 2).add σ.cubic_one).tendsto_margin_div).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.map_eq_top, σ.eventually_pos] with J hJ top hu
  have norm : NormLe (l.t J) (Npow (σ.u J) φ) := fun k i => (hJ k i).trans <| by
    rw [Npow, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have inf1 := d.bFin_approx_vol (l.word J) top (hU J) (Npow_pos (σ.u J) φ) norm
  rw [Fintype.card_fin] at inf1
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : Place 𝔏} {n : v.T.toNormSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Word (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.bSub (v.bar (𝔘.cls U)) n.pt.1)))
include lim

theorem eventually_lip (hy : ∀ J, A.Fin' (y J)) (hb : v.T.Bounded n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have worst : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, bad⟩ := h 0 0 le_rfl
    exact bad.not_ge (h a b hab).1
  choose a b hab worst using worst
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_val fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.abs_bSub_bar_sub_le hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJ => worst J hJ.le

theorem tendsto_integral_step (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (hφ : 0 ≤ φ) (hb : v.T.Bounded n.pt.1 φ)
    (h0 : v.vol n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (cls 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n Chain.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have Kpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, Kδ⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [Kδ, mul_one]; exact hK') Kpos
  rw [← Kδ, mul_assoc, mul_div_cancel_left₀ _ Kpos.ne'] at small
  have near := v.abs_b_sub_sum_le (within_cls 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => cls_step_le 𝔘 hl hy (by push_cast; linarith)) (fun i => le_cls_step 𝔘 hl hy _) (K := K) (by linarith)
  have sums := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sums (ε / 3) (by positivity), hl.ne_zero,
    eventually_lip 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne lip
  have h₂ := (hy.within J).abs_integral_sub_sum_le ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) lip (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← Kδ]; field_simp
  have m : mass (A.M.Sub Unit) = 1 := A.mass
  simp only [Fil.inv_smul_step ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ near
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, near.1, near.2]
end Sum

theorem tendsto_centringLineBundle (hl : Fits σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteLengthSystem.lg ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.ne_zero] with J hJ
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FiniteLengthSystem.lg ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (RkLat.val_le_mass _).trans (mass_le A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FiniteLengthSystem.length_nonneg₃ _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem tendsto_sum_bFin_of_centringLineBundle (hl : Fits σ lam) {l : RealTag A σ} (h : l.IsBoundedBelowTag) {r : ℕ → ℕ}
    (hy : ∀ J, A.Fin' (y J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.pw (R.C.toNormSys.vol (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toNormSys.vol (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.bFin (l.S J) (l.t J) ((y J).step i) -
      FiniteLengthSystem.lg ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((place R 𝔘).b (cls 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, vol⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.bFin (l.S J) (l.t J) U - FiniteLengthSystem.lg U * d.ratVolume (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.bFin_bot (l.word J), FiniteLengthSystem.length_bot₂]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.bFin_top, show FiniteLengthSystem.lg (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.Word (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.bSub ((place R 𝔘).bar (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := pure_sub R U hU
    rw [place_bar R 𝔘 U hU, hn, ← neg_neg (R.C.toNormSys.vol _), Closed.bSub_uniformizerPow pure mem, neg_mul, mul_comm]
    exact ((tendsto_bFin R h U hU).sub (rk.mul vol)).congr fun J => by simp only [χ]; ring
  have hb : R.C.Bounded n.pt.1 (|φ| + |R.C.toNormSys.vol (R.U l)|) :=
    hn ▸ (Closed.Bounded.mono hφ (le_abs_self φ)).pw (R.mem l) _
  have h0 : (place R 𝔘).vol n = 0 := by
    change R.C.toNormSys.vol n.pt.1 = 0
    rw [hn, Closed.vol_uniformizerPow _ mem]
    simp
  have main := tendsto_integral_step 𝔘 (v := place R 𝔘) lim hl (slim_of_isIntegerLabel_le hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratVolume (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using vol.sub ha
  have sum := main.add (tendsto_centringLineBundle (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.ne_zero.mono fun J hJ => ?_)
  simp only [Fil.inv_smul_step hJ]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_step _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem tendsto_sum_bFin (hl : Fits σ lam) {l : RealTag A σ} (h : l.IsBoundedBelowTag) {r : ℕ → ℕ}
    (hy : ∀ J, A.Fin' (y J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.pw (R.C.toNormSys.vol (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.bFin (l.S J) (l.t J) ((y J).step i) -
      FiniteLengthSystem.lg ((y J).step i) * (R.C.toNormSys.vol (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((place R 𝔘).b (cls 𝔘 lam y) n)) :=
  tendsto_sum_bFin_of_centringLineBundle R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.eventually_pos.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end RealTag
end AbcFoundations
