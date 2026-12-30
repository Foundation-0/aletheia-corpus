module

public import AbcConjecture.Foundations.Places.Place.Join
public import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.Busemann
public import AbcConjecture.Foundations.Preliminaries.Chains.DistanceDifference

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations
open HCone Hadamard Fil
namespace Closed
namespace PureBar
variable {T : Closed}

theorem vol_sup_add_inf {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toNormSys.vol (A ⊔ B) + T.toNormSys.vol (A ⊓ B) = T.toNormSys.vol A + T.toNormSys.vol B :=
  NormSys.vol_modular (N := T.toNormSys) ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_vol_sub_le (F G : T.toNormSys.X) : |T.toNormSys.vol F.pt.1 - T.toNormSys.vol G.pt.1| ≤ dist F G := by
  have h := (ValLat.abs_val_sub_le F.pt G.pt).trans (Chain.d1_le F G)
  rwa [rank_unit, Real.sqrt_one, one_mul] at h

theorem abs_bSub_sub_le_dist {S : T.Sub Unit} (hS : T.Pure S) (F G : T.toNormSys.X) :
    |T.bSub S F.pt.1 - T.bSub S G.pt.1| ≤ dist F G := by
  have h₁ := bSub_sub_le hS F.pt.2 G.pt.2
  have h₂ := bSub_sub_le hS G.pt.2 F.pt.2
  have h₃ := rel_le_dist F G
  have h₄ := rel_le_dist G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bSub_o_left {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.bSub T.o n = T.toNormSys.vol n := by
  simpa [pow_unit] using bSub_top (ι := Unit) hn

theorem bounded_o {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded T.o φ :=
  ⟨T.powUniformizerLe φ hφ _ o_mem_C_unit, (uniformizerPow_zero o_mem_C_unit).ge.trans (uniformizerPow_anti (neg_nonpos.2 hφ) o_mem_C_unit)⟩

theorem piPow_inf_piPow_o {S : T.Sub Unit} (hS : T.Pure S) {φ M : ℝ} (h : φ ≤ M) :
    T.pw (-M) S ⊓ T.pw (-φ) T.o = T.pw (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit] at pure
  rw [show -φ = -M + (M - φ) by ring, uniformizerPow_add _ _ o_mem_C_unit, uniformizerPow_add _ _ hS.1,
    ← uniformizerPow_inf _ hS.1 (T.power_mem_aux _ _ o_mem_C_unit), pure]

private theorem vol_inf_eq {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.Pure S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.Bounded n φ) (hM : φ ≤ M) (low : T.pw (-φ) S ≤ G) (high : G ≤ T.pw (-M) S ⊔ T.pw φ T.o) :
    T.toNormSys.vol (n ⊓ G) = T.bSub S n + (T.toNormSys.vol (G ⊓ T.pw φ T.o) - T.toNormSys.vol (T.pw φ T.o) +
      T.toNormSys.vol (T.pw (-φ) S ⊔ T.pw φ T.o) - φ * T.rk S) := by
  have hE : T.pw φ T.o ∈ T.L Unit := uniformizerPow_mem_L φ o_mem_L_unit
  have hW : T.pw (-φ) S ⊔ T.pw φ T.o ∈ T.L Unit := by
    simpa only [pow_unit] using T.window_mem φ _ (T.power_mem_aux (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.pw φ T.o = n ⊓ (T.pw (-φ) S ⊔ T.pw φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.pw φ T.o) ≤ T.pw (-φ) T.o ⊓ (T.pw (-M) S ⊔ T.pw φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.pw (-φ) S ⊔ T.pw φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, piPow_inf_piPow_o hS hM]
  have h₁ := vol_sup_add_inf ((T.L Unit).inf_mem hn hG) hE
  have h₂ := vol_sup_add_inf hn hW
  have h₃ := (index_inf_uniformizerPow hS hn φ).2
  rw [← bSub_eq_idx hS hn hb.2, pow_unit] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [RkLat 𝔏] {P : T.PureBar 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem IsJoin.vol_inf_sub (h : P.IsJoin s G) (hs : Stair s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded n φ) (e : s (-φ) = s φ) :
    T.toNormSys.vol (n ⊓ G) - T.toNormSys.vol (T.o ⊓ G) = T.bSub (P.bar (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.exists_range
  have high : G ≤ T.pw (-(R + φ)) (P.bar (s φ)) ⊔ T.pw φ T.o := h.le_of fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((uniformizerPow_le_uniformizerPow_iff _ (P.bar_mem _) o_mem_C_unit).2 (P.bar_le_o _)).trans
        (uniformizerPow_anti (by linarith) o_mem_C_unit)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((uniformizerPow_le_uniformizerPow_iff _ (P.bar_mem _) (P.bar_mem _)).2 (P.bar.monotone (e ▸ hs.anti h₁))).trans
        (uniformizerPow_anti (by linarith) (P.bar_mem _))).trans le_sup_left
    · rw [top β h₂, P.bar_bot, uniformizerPow_bot]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [vol_inf_eq (P.pure _) (h.mem_L hs) hn hb hM (h.le φ) high,
    vol_inf_eq (P.pure _) (h.mem_L hs) o_mem_L_unit (bounded_o hφ) hM (h.le φ) high, bSub_o (P.pure _)]
  ring

variable (P) in
def bLev (y : Fil 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.bSub (P.bar (y.step β)) n - if β < 0 then T.toNormSys.vol n else 0

theorem bLev_eq_zero {y : Fil 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.bLev y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [bLev, h₂, P.bar_top, bSub_o_left hn, ite_eq_left h₁, sub_self]
  · rw [bLev, h₂, P.bar_bot, bSub_bot hn, ite_eq_right h₁.not_gt, sub_self]

private def integrand (F : T.toNormSys.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toNormSys.vol (n ⊓ T.pw (ξ * a) F.pt.1) - T.toNormSys.vol (T.o ⊓ T.pw (ξ * a) F.pt.1) -
    if a < 0 then T.toNormSys.vol n else 0

private theorem integral_integrand (F H : T.toNormSys.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist Chain.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, integrand F H.pt.1 ξ a := by
  have hξ' : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt) -
    val ((Chain.o : T.toNormSys.X).pt ⊓ ShiftLat.shift β F.pt) -
      if 0 < β then val H.pt - val (Chain.o : T.toNormSys.X).pt else 0) (-ξ)
  rw [← Chain.dist_sq_sub_dist_sq, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hξ'), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hξ'.le, mul_neg_of_pos_of_neg hξ'⟩
  have base : val (Chain.o : T.toNormSys.X).pt = 0 := ShiftLat.val_base
  have shift : T.pw (ξ * a) F.pt.1 = (ShiftLat.shift (-ξ * a) F.pt).1 := by rw [coe_shift, neg_mul, neg_neg]
  simp only [integrand, sign, base, sub_zero, shift, ← coe_chain_o]
  rfl

private theorem measurable_integrand (F : T.toNormSys.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (integrand F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toNormSys.vol (m ⊓ T.pw (ξ * a) F.pt.1) := fun m hm a b h =>
    vol_le_vol ((T.L Unit).inf_mem hm (uniformizerPow_mem_L _ F.pt.2)) ((T.L Unit).inf_mem hm (uniformizerPow_mem_L _ F.pt.2))
      (inf_le_inf_left m (uniformizerPow_anti (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.L_le _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ o_mem_L_unit).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem abs_integrand_le (F H : T.toNormSys.X) (ξ : ℝ≥0) (a : ℝ) :
    |integrand F H.pt.1 ξ a| ≤ 2 * dist H Chain.o := by
  have h₁ := (ValLat.abs_val_sub_le _ _).trans ((ValLat.d1_inf_le H.pt (Chain.o : T.toNormSys.X).pt
    ⟨_, uniformizerPow_mem_L (ξ * a) F.pt.2⟩).trans (Chain.d1_le H Chain.o))
  have h₂ := abs_vol_sub_le H Chain.o
  rw [rank_unit, Real.sqrt_one, one_mul] at h₁
  rw [show T.toNormSys.vol (Chain.o : T.toNormSys.X).pt.1 = 0 from T.toNormSys.vol_o Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toNormSys.vol H.pt.1 else 0| ≤ dist H Chain.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [integrand, ← coe_chain_o, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : Fil 𝔏} {F : T.toNormSys.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem integrand_eq (hy : (range y.step).Finite) (h : P.IsJoin (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.Bounded n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : integrand F n ξ a = P.bLev y n a := by
  have hξ' : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := stair_of_finite (finite_smul hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.pw hs (-(ξ * a))).vol_inf_sub (hs.sub _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [integrand, this, bLev]

variable {γ : ℝ≥0 → T.toNormSys.X} {c : ℝ}

private theorem busemann_eq_integral_of_bounded (hy : (range y.step).Finite) (h : ∀ ξ, P.IsJoin (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = Chain.o) (H : T.toNormSys.X) (hφ : 0 ≤ φ) (hb : T.Bounded H.pt.1 φ) :
    auxiliaryFunction₃ γ H = ∫ β, P.bLev y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stair_of_finite hy).exists_range
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine busemann_eq_of_tendsto (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => integrand (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H Chain.o)
    (.of_forall fun ξ => (measurable_integrand _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [busemannQuotient, h₀, integral_integrand _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact abs_integrand_le _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [integrand_eq hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), bLev_eq_zero H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [integrand_eq hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), bLev_eq_zero H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [ae_eventually_step_eq hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (integrand_eq hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_bLev (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.bLev y n) := by
  have int := integrable_comp_step hy (fun S => T.bSub (P.bar S) n - val S * T.toNormSys.vol n)
    (by rw [P.bar_bot, bSub_bot hn, RkLat.val_bot, zero_mul, sub_self])
    (by rw [P.bar_top, bSub_o_left hn, ← mass, P.mass_one, one_mul, sub_self])
  refine (int.add ((stair_of_finite hy).integrable_lev.mul_const (T.toNormSys.vol n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, lev, bLev, P.mass_one]
  split_ifs <;> ring

private theorem continuous_integral_bLev (hy : (range y.step).Finite) :
    Continuous fun H : T.toNormSys.X => ∫ β, P.bLev y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stair_of_finite hy).exists_range
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_bLev hy H.pt.2) (integrable_bLev hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (abs_bSub_sub_le_dist (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (abs_vol_sub_le H H')
      rw [indicator_of_mem hβ, bLev, bLev, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, bLev_eq_zero H.pt.2 off, bLev_eq_zero H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem busemann_eq_integral (hy : (range y.step).Finite) (h : ∀ ξ, P.IsJoin (ξ • y).step (γ ξ).pt.1)
    (ray : IsRay γ c) (h₀ : γ 0 = Chain.o) (H : T.toNormSys.X) : auxiliaryFunction₃ γ H = ∫ β, P.bLev y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := exists_trunc H
  refine tendsto_nhds_unique ((ray.continuous_busemann₂.tendsto H).comp lim)
    ((((continuous_integral_bLev hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := bounded_o (T := T) (Nat.cast_nonneg φ)
  refine (busemann_eq_integral_of_bounded hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end PureBar
end Closed
end AbcFoundations
