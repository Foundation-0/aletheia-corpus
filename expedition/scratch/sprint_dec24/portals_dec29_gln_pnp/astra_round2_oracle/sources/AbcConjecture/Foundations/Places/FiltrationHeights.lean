module

public import AbcConjecture.Foundations.Places.MergeDefects
public import AbcConjecture.Foundations.Places.Volume
public import AbcConjecture.Foundations.Places.PureIndexFunction
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.Places.FiltrationHeights.TailEntropy
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
open Arith
variable {A : Arith} (d : Degree A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_deg (h : A.Fin' y) : Integrable fun a => d.deg (y.step a) :=
  Fil.integrable_comp_step h.1 d.deg d.deg_bot d.deg_top
theorem D_nonneg (h : A.Fin' y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem D_zero : d.D 0 = 0 := by
  simp only [D, Fil.zero_step, apply_ite d.deg, d.deg_top, d.deg_bot, ite_self, integral_zero, neg_zero]
theorem D_ind {S : A.M.Sub Unit} : d.D (Fil.ind S) = -d.deg S := by
  have e : (fun a => d.deg ((Fil.ind S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Fil.ind_step_of_nonpos S h₀, d.deg_top, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Fil.ind_step_of_mem S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Fil.ind_step_of_one_lt S h₁, d.deg_bot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem D_mv (g : GG Name) (h : A.Fin' y) : d.D (A.toLeveledPartitionPartyModel.mv g y) = d.D y := by
  simp only [D, LeveledPartitionPartyModel.mv_step, d.act g _ (h.2 _)]
theorem D_smul (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).addConst c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).addConst c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [HCone.zero_smul', d.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, Fil.smul_step hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_round (h : A.Fin' y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.round δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using Fil.exists_round_le h.1 hδ (fun S => -d.deg S) (by rw [d.deg_bot, neg_zero])
    (by rw [d.deg_top, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem D_clip_le (h : A.Fin' y) (a : ℝ≥0) : d.D (y.clip a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_deg h) (d.integrable_deg (h.clip a)) fun b => ?_)
  simp only [Fil.step_clip_eq_ite]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_top.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_bot.symm
theorem party_eventually_heightBound : ∀ᶠ C in atTop, d.PartyHeightBound C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √normalM4) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.Fin' (((A.F x).round δ θ hδ).clip a) := by
    refine ⟨Fil.finite_range_step_clip_round₂ _ θ hδ a, fun b => ?_⟩
    rw [Fil.step_clip_eq_ite]
    split_ifs
    exacts [word_top, word_step ⟨x, _, hx, rfl⟩, word_bot]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).round δ θ hδ).clip a).step b) ≤
      (3 + 4 * √normalM4) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Fil.step_clip_eq_ite]
    split_ifs
    · rw [d.deg_top, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toLeveledPartitionPartyModel.length_step_of_plus hx]
      refine binEntropy_normalTail_le x.norm_nonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_deg fin).neg ((integrable_inv_one_add_div_sq hs).const_mul _) bound
  rw [integral_const_mul, integral_inv_one_add_div_sq hs] at le
  rw [D, ← integral_neg, (A.toLeveledPartitionPartyModel.mean_F hx).2]
  exact le.trans (by nlinarith)
theorem boxLaw : ∀ᶠ C in atTop, d.BoxLaw C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR fy fz hy hz
  have h := d.merge_integral hδ hR fy fz hy hz d.deg d.deg_bot d.deg_top (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_le hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [colInf, D]
  linarith

include d in
theorem col_at (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).vol n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.col ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.merge_integral hδ (le_max_right R δ) fy fz (hy.mono_range (le_max_left R δ))
    (hz.mono_range (le_max_left R δ)) (fun S => A.bAt ℓ S n) (bAt_bot ℓ n) (bAt_top ℓ hn)
    (fun ℓ' => if ℓ' = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun ℓ' => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [b_eq_integral_bAt ℓ fy.1 hn, b_eq_integral_bAt ℓ fz.1 hn, b_eq_integral_bAt ℓ (fy.box fz).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [bAt_sup ℓ d hS hS' n]
include d in
theorem red_box (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R) (P : Nat.Primes) :
    dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2 ≤ 8 * R * A.col P y z ∧
      ip (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ ip y z + 4 * R * A.col P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg FiniteLengthSystem.lg (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [FiniteLengthSystem.length_bot₂, ← FiniteLengthSystem.mass, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := Fil.dist_sq_le_of_within (mesh_reduceFiltration P (hy.box hδ hz)).within
    ((mesh_reduceFiltration P hy).box hδ (mesh_reduceFiltration P hz)).within
  have h₃ := mul_le_mul_of_nonneg_left (d.l1_red_box hδ fy fz hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [norm_reduceFil, nrm_box_sq, nrm_box_sq, norm_reduceFil, norm_reduceFil] at h₂
  constructor <;> linarith

variable (ν : Twist A) {S : A.M.Sub ι}
include d in
theorem tauTwAt_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.Word S) (n : A.X ℓ) :
    0 ≤ A.tauTwAt ℓ t S n := by
  have pure := (A.bar_pure ℓ (ker t S)).1
  rw [bar_ker] at pure
  have h := Closed.bSub_le_map t (A.bar_pure ℓ S).1 pure (A.bar_pure ℓ (Arith.img t S)).1 (A.bar_map ℓ t S)
    (tauAtE_ne_top ℓ (d.summable t S hS)) n.pt.2
  simp only [tauTwAt, tauAt, bAt, bar_ker]
  linarith
theorem _root_.AbcFoundations.Arith.tauTwAt_split [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.tauTwAt ℓ t S n = 0 := by
  rw [tauTwAt, tauAt_eq, tauAtE_split ℓ h, ker_split h, bAt_bot, bAt_img_split ℓ h]
  simp
theorem vol_eq_degTw (t : Matrix κ ι ℤ) (hS : A.Word S) :
    d.vol S t = d.degTw ν S - d.degTw ν (ker t S) - d.degTw ν (Arith.img t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.tauTwAt ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.tauAt ℓ.1 t S) := by
  rw [vol, Arith.tau, ← (summable_tau (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [degTw, tauTwAt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem degTw_le_vol (t : Matrix κ ι ℤ) (hS : A.Word S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degTw ν S - d.degTw ν (ker t S) - d.degTw ν (Arith.img t S) + ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ t S ≤
      d.vol S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.tauAt ℓ t S ≤ A.tau t S := by
    rw [← Finset.sum_union hs]
    exact (summable_tau (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have tw : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.tauTwAt ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.tauTwAt_nonneg ℓ t hS _)
  simp only [tauTwAt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at tw
  simp only [vol, degTw]
  linarith
theorem degTw_triv (S : A.M.Sub ι) : d.degTw (Twist.triv A) S = d.deg S := by simp [degTw, Twist.triv]
theorem Dnu_triv (y : A.M.F) : d.Dnu (Twist.triv A) y = d.D y := by simp [Dnu, Twist.triv]
theorem degTw_bot : d.degTw ν (⊥ : A.M.Sub ι) = 0 := by simp [degTw, d.deg_bot, bAt_bot]
theorem degTw_top : d.degTw ν (⊤ : A.M.Sub ι) = 0 := by simp [degTw, d.deg_top, bAt_top _ (ν.vol _)]
theorem vol_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.Word S) :
    d.vol S t = d.degTw ν S - d.degTw ν (Arith.img t S) := by
  rw [d.vol_eq_degTw ν t hS, ker_split h, d.degTw_bot]
  simp [tauTwAt_split _ h, tauAt_eq, tauAtE_split _ h]
theorem degTw_directSum {S' : A.M.Sub κ} (hS : A.Word S) (hS' : A.Word S') :
    d.degTw ν (subDirectSum S S') = d.degTw ν S + d.degTw ν S' := by
  simp only [degTw, d.oplus S S' hS hS', bAt_directSum, mul_add, Finset.sum_add_distrib]
  ring
theorem degTw_familyDirectSum {U : ι → A.M.Sub Unit} (h : ∀ j, A.Word (U j)) :
    d.degTw ν (HarderNarasimhan.directSumSub U) = ∑ j, d.degTw ν (U j) := by
  simp only [degTw, d.deg_tensorDirectSum h, bAt_tensorDirectSum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem Dnu_eq_integral (h : A.Fin' y) : d.Dnu ν y = -∫ a, d.degTw ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.bAt ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (Fil.integrable_comp_step h.1 (fun S => A.bAt ℓ S (ν.n ℓ)) (bAt_bot ℓ _) (bAt_top ℓ (ν.vol ℓ))).const_mul _
  simp only [Dnu, D, degTw, b_eq_integral_bAt _ h.1 (ν.vol _)]
  rw [integral_add (d.integrable_deg h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem Dnu_eq_sum (h : A.Fin' y) {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) :
    d.Dnu ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degTw ν (y.step i) := by
  rw [d.Dnu_eq_integral ν h, (mesh_iff_intLab.2 hy).integral_step one_pos (d.degTw ν) (d.degTw_bot ν)
    (d.degTw_top ν) (mul_one _).ge]
  simp
theorem _root_.AbcFoundations.Arith.b_eq_sum (ℓ : Nat.Primes) {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).vol n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.bAt ℓ (y.step i) n := by
  have hy' := mesh_iff_intLab.2 hy
  rw [b_eq_integral_bAt ℓ (hy'.finite_range one_pos) hn,
    hy'.integral_step one_pos (fun S => A.bAt ℓ S n) (bAt_bot ℓ n) (bAt_top ℓ hn) (mul_one _).ge]
  simp
theorem Dnu_box {C : ℝ} (hC : d.BoxLaw C) (hδ : 0 < δ) (hR : δ ≤ R) (fy : A.Fin' y) (fz : A.Fin' z)
    (hy : Mesh y δ R) (hz : Mesh z δ R) :
    d.Dnu ν (y ⊞₂ z) ≤ d.Dnu ν y + d.Dnu ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR fy fz hy hz
  have part := (d.summable_col hδ fy fz hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (col_nonneg ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.col_at hδ fy fz hy hz ℓ (ν.n ℓ) (ν.vol ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [colInf] at box
  simp only [Dnu]
  linarith
theorem _root_.AbcFoundations.Arith.gain_eq_sum {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.gain u y z = ∑ ℓ ∈ s, A.gainAt ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.gainAt ℓ u y z = 0
  rw [gainAt, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).nu_ray_laws z z).2.2.2.1, Place.b_o, mul_zero]
theorem _root_.AbcFoundations.Arith.abs_gain_le {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.gain u y z| ≤ Real.log |(u : ℝ)| * (nrm z.ctr * nrm y.ctr) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.gainAt ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (nrm z.ctr * nrm y.ctr) := fun ℓ => by
    obtain ⟨-, -, ray, base, -⟩ := (A.pl ℓ).nu_ray_laws z z
    have h := (A.pl ℓ).abs_b_le y ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, ray (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [gainAt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [gain_eq_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasSum_log_padicValInt u)

end Degree
end AbcFoundations
