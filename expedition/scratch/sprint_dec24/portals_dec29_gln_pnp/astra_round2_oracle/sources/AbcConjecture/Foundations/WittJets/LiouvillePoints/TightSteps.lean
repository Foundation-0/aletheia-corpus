module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainAdditivity
import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.LargestDegreeStep
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone ValLat FiltrationInterval

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}

theorem exists_step_window (x : S.X) (β : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ T, S.Tm T ∧
    (S.emb x).step (β + 2 * ϱ) ≤ S.cls T ∧ S.cls T ≤ (S.emb x).step (β - ϱ) ∧
    ∀ z, S.data.Top (P₀ R) z → S.bν x z = S.D x →
      -(nrm z * √(val ((S.emb x).step (β - ϱ)) - val ((S.emb x).step (β + 2 * ϱ)))) ≤ S.Psi z T := by
  lift ϱ to ℝ≥0 using hϱ.le
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.cls_step_le (tendsto_level ha) (sub_le_self β hϱ.le)
  have low := rep.step_le_cls (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendsto_level ha).add (tendsto_level hk')) (by linarith)
  obtain ⟨xm, hm, tight⟩ := exists_tight_window (k := k) (c := 2 * ϱ + 3) rep least a
    (S.one_le_lam.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' best using fun i => exists_best_step (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := tm_and_neg_mul_dg_le_height hm.1 hϱ word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (best i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.cls fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.cls fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have near := (dist_window_le hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (val_mono high) (val_mono low))) hϱ.le)
  have lip := (bν_sub_le xm _ z).trans (mul_le_mul_of_nonneg_right near dist_nonneg)
  rw [bν_smul] at lip
  refine le_of_mul_le_mul_left ?_ hϱ
  rw [Psi]
  linarith [tight z top e]

private theorem Tm.Psi_nonpos (h : S.Tm T) (top : S.data.Top (P₀ R) z) : S.Psi z T ≤ 0 := by
  have le : S.bν (S.cl T) z ≤ S.D (S.cl T) := top _
  rw [Psi]
  linarith [h.D_cl_le]

private theorem Tm.Psi_sub_norm_le_limitDeg (h : S.Tm T) (z : S.X) : S.Psi z T - nrm z ≤ S.dg T := by
  have one : dist (S.cl T) 0 ≤ 1 := by
    refine (emb_preservesConeInner.nrm _).ge.trans (h.emb_cl ▸ (Fil.norm_centered_le mass_subobjectUltraproduct _).trans ?_)
    exact (sq_le_one_iff₀ (nrm_nonneg _)).1 ((Fil.nrm_ind_sq _).trans_le ((Fil.val_le_mass _).trans_eq mass_subobjectUltraproduct))
  have zero : S.bν 0 z = 0 := by simpa only [BoxCone.zero_smul', NNReal.coe_zero, zero_mul] using bν_smul 0 0 z
  have lip := (bν_sub_le (S.cl T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [Psi]
  linarith

private theorem exists_diagonal {T : ℕ → S.SubobjectSeq} (tm : ∀ n, S.Tm (T n)) {s : S.SubobjectUltraproduct}
    (lim : Tendsto (fun n => d1 (S.cls (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.dg (T n)) :
    ∃ V, S.Tm V ∧ S.cls V = s ∧ ∀ δ, Tendsto (fun n => S.dg (T n)) atTop (𝓝 δ) → S.dg V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := exists_diag R.U R.hU (fun n i =>
      dist (S.dg (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      d1 (T n i) (S.out s i) ≤ d1 (S.cls (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have near := S.ultra.tendsto_d1 (T n) (S.out s)
    rw [S.cls_out] at near
    exact ((Metric.tendsto_nhds.1 (tm n).tendsto_deg_div_limitDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (near.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have tmV : S.Tm fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.one_le_lam, TameOperations.one_le_J R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, tmV, ?_, fun δ hδ => tendsto_nhds_unique tmV.tendsto_deg_div_limitDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (eq_of_d1 (tendsto_nhds_unique (S.ultra.tendsto_d1 _ (S.out s)) ?_)).trans (S.cls_out s)
    exact squeeze_zero' (.of_forall fun _ => d1_nonneg _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem exists_step (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.emb x).step c)) β) {z₀ : S.X}
    (h₀ : S.data.Top (P₀ R) z₀) (e₀ : S.bν x z₀ = S.D x) : ∃ T, S.cls T = (S.emb x).step β ∧
    ∀ z, S.data.Top (P₀ R) z → S.bν x z = S.D x → S.Tight z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => exists_step_window x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.emb x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.emb x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have near : ∀ n, d1 (S.cls (T n)) ((S.emb x).step β) ≤ ε n := fun n =>
    sub_le_sub (val_mono (sup_le (high n) ((S.emb x).anti (by linarith [pos n]))))
      (val_mono (le_inf (low n) ((S.emb x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (Fil.val_nonneg _)).trans ((Fil.val_le_mass _).trans_eq mass_subobjectUltraproduct))
  obtain ⟨V, tmV, cls, deg⟩ := exists_diagonal tm (squeeze_zero (fun _ => d1_nonneg _ _) near hε)
    (C := 2 * nrm z₀) fun n => by
      linarith [(tm n).Psi_sub_norm_le_limitDeg z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ nrm z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨tmV, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.Psi z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (nrm z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).Psi_nonpos top
  have auxiliaryFunction₃ : Tendsto (fun n => S.bν (S.cl (T n)) z) atTop (𝓝 (S.bν (S.cl V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (nrm z)))
    have close : dist (S.cl (T n)) (S.cl V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).dist_cl_sq tmV).trans (cls ▸ near n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ nrm z)
    exact abs_sub_le_iff.2 ⟨(bν_sub_le _ _ z).trans this, (bν_sub_le _ _ z).trans (dist_comm (S.cl V) _ ▸ this)⟩
  rw [Psi, deg _ (by simpa only [Psi, add_sub_cancel_right] using psi.sub auxiliaryFunction₃), zero_sub, neg_add_cancel]

end Setup
end AbcFoundations.Heights
