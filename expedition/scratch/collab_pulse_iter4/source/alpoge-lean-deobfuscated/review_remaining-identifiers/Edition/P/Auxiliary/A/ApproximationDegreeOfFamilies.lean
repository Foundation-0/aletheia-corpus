/- Reading edition
Defines the approximation degree of an approximable family through generated saturated
families at Frobenius levels, proves level-raising invariance, semicontinuity under
limits, and a submodular inequality for joins and meets.
-/

module
public import P.Auxiliary.C.CompleteValuedLatticeOfApproximableFamilies
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LatticeApproximation2
open ValuedLattice ApproximableFamily
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem Q_succ (Λ : FrobeniusData K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [FrobeniusData.Q, FrobeniusData.Q, pow_succ', Nat.cast_mul]

theorem coe_Q_pos (Λ : FrobeniusData K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.qpow_pos f)

theorem chartMatrix_det_ne_zero (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by
  rw [det_chartMatrix]; exact one_ne_zero

theorem degree_frobenius_scaling (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).degree4 / Λ.Q (f + 1) = 𝔟.degree4 / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.pull_degree_eq Λ).2.2, Q_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem pull_frobeniusPairing_smul (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalizedEvalAt Λ (f + 1) s z = 𝔟.normalizedEvalAt Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, Q_succ, mul_smul, SaturatedFamily.local_pairing_frobenius_scaling, Λ.up_one_down_succ, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem ofReal_add_toReal_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem nonempty_lift_int {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degree4 / Λ.Q g = 𝔟.degree4 / Λ.Q f ∧ ∀ s z, 𝔠.normalizedEvalAt Λ g s z = 𝔟.normalizedEvalAt Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_degree_eq Λ).2.1.2 hc, (gen_succ_pull g hc).trans e, (degree_frobenius_scaling 𝔠 g).trans d,
      fun s z => (pull_frobeniusPairing_smul 𝔠 g s z).trans (c s z)⟩

theorem controlledApprox_iff_dist_le {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    ControlledApprox Λ x.1 f 𝔟 ε ↔ dist2 x (gen Λ f 𝔟 h) ≤ ε := by
  rw [ApproximableFamily.dist_le_iff_forall]; exact and_iff_right h

theorem eq_gen_const (S : M.Sub Unit) : constantLift Λ S = gen Λ 0 (SaturatedFamily.const S) (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 :=
    ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 S _).symm

def approxDegree (x : ApproximableFamily Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : ControlledApprox Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree4 / Λ.Q f)

omit [Infinite K] in
theorem eq_of_definition (x : ApproximableFamily Λ M) : degree4 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), approxDegree x ε := rfl

theorem approxDegree_le_of_dist_le {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {h : 𝔟.HasFiniteDegree} {ε : ℝ} (controlled_approx_of_same_point : dist2 x (gen Λ f 𝔟 h) ≤ ε) :
    approxDegree x ε ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) := by
  unfold approxDegree; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((controlledApprox_iff_dist_le h).2 controlled_approx_of_same_point) le_rfl)

theorem energy_gen_le (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : degree4 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) := by
  rw [eq_of_definition]; exact iSup₂_le fun ε hε => approxDegree_le_of_dist_le ((valDist_self _).le.trans (le_of_lt hε))

theorem exists_approx_energy (x : ApproximableFamily Λ M) (hx : degree4 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, dist2 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degree4 / Λ.Q g ≤ (degree4 x).toReal + ε := by
  have le : approxDegree x ε ≤ degree4 x := by rw [eq_of_definition]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : approxDegree x ε < ENNReal.ofReal ((degree4 x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [approxDegree, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := nonempty_lift_int n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (controlledApprox_iff_dist_le n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem degree_le_of_approx2 {x : ApproximableFamily Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, dist2 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree4 / Λ.Q f ≤ c + ε) : degree4 x ≤ ENNReal.ofReal c := by
  rw [eq_of_definition]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc approxDegree x ε ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) := approxDegree_le_of_dist_le (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem energy_le_of_tendsto (x : ℕ → ApproximableFamily Λ M) (y : ApproximableFamily Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => dist2 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degree4 (x i) ≤ c) : degree4 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine degree_le_of_approx2 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (exists_approx_energy (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [valDist_triangle y (x i) (gen Λ f 𝔟 hb), valDist_comm y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem degree_add_degree_le_of_approx {u v : ApproximableFamily Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, dist2 u (gen Λ f 𝔞 ha) ≤ ε ∧ dist2 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degree4 / Λ.Q f + 𝔟.degree4 / Λ.Q f + r ≤ c + ε) : degree4 u + degree4 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      approxDegree u ε + ENNReal.ofReal r + approxDegree v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, hNu, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.degree_nonneg (coe_Q_pos Λ f).le
    have hBQuotientNonneg := div_nonneg 𝔟.degree_nonneg (coe_Q_pos Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.degree4 / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.degree4 / Λ.Q f) := by
          gcongr
          exacts [approxDegree_le_of_dist_le (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            approxDegree_le_of_dist_le (hNu.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.degree4 / Λ.Q f + 𝔟.degree4 / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) hBQuotientNonneg,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [eq_of_definition, eq_of_definition, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem dist_sup_inf_gen_le {x y : ApproximableFamily Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedFamily M} {ha : 𝔞.HasFiniteDegree} {hb : 𝔟.HasFiniteDegree} {η : ℝ}
    (hxPolar : dist2 x (gen Λ f 𝔞 ha) ≤ η) (ny : dist2 y (gen Λ f 𝔟 hb) ≤ η) :
    dist2 (x ⊔ y) (gen Λ f _ (ha.join2 hb)) ≤ 2 * η ∧ dist2 (x ⊓ y) (gen Λ f _ (ha.inf2 hb)) ≤ 2 * η := by
  rw [gen_sup f ha hb, gen_inf f ha hb]
  have h1 : dist2 (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + dist2 (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      dist2 x (gen Λ f 𝔞 ha) + dist2 y (gen Λ f 𝔟 hb) := dist_sup_inf_le_add _ _ _ _
  have h2 : dist2 x (gen Λ f 𝔞 ha) + dist2 y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add hxPolar ny
  exact ⟨(le_add_of_nonneg_right (valDist_nonneg _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (valDist_nonneg _ _)).trans (h1.trans h2)⟩

theorem energy_sup_add_inf_le (x y : ApproximableFamily Λ M) : degree4 (x ⊔ y) + degree4 (x ⊓ y) ≤ degree4 x + degree4 y := by
  rcases eq_or_ne (degree4 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (degree4 y) ∞ with hy | hy; · simp [hy]
  suffices H : degree4 (x ⊔ y) + degree4 (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((degree4 x).toReal + (degree4 y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, ofReal_add_toReal_of_ne_top hx hy] at H
  refine degree_add_degree_le_of_approx le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, hInPolar, hApproxA⟩, 𝔟, hb, nb, hApproxB⟩ :=
    ((exists_approx_energy x hx (half_pos hε)).and (exists_approx_energy y hy (half_pos hε))).exists
  have hd : (𝔞.join2 𝔟).degree4 + (𝔞.inf2 𝔟).degree4 ≤ 𝔞.degree4 + 𝔟.degree4 := by simpa using SaturatedFamily.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (coe_Q_pos Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.join2 hb, ha.inf2 hb, ?_, ?_, by linarith⟩
  · linarith [(dist_sup_inf_gen_le hInPolar nb).1]
  · linarith [(dist_sup_inf_gen_le hInPolar nb).2]

theorem val_inf_le_val_pointwise_inf (x y : ApproximableFamily Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← val_apply2 s (x ⊓ y)]
  exact val_mono (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : ApproximableFamily (FrobeniusData.one2 K) M) (T : Finset (OnePoint K)) :
    degree4 (x ⊔ y) + degree4 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ degree4 x + degree4 y := by
  rcases eq_or_ne (degree4 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (degree4 y) ∞ with hy | hy; · simp [hy]
  have hInfValDiffNonneg : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (val_inf_le_val_pointwise_inf x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg hInfValDiffNonneg, ← ofReal_add_toReal_of_ne_top hx hy]
  refine degree_add_degree_le_of_approx (Finset.sum_nonneg hInfValDiffNonneg) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, hInPolar, hApproxA⟩, 𝔟, hb, nb, hApproxB⟩ :=
    ((exists_approx_energy x hx hδ).and (exists_approx_energy y hy hδ)).exists
  have hj := dist_sup_inf_gen_le hInPolar nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FiniteRankModel.size2 (𝔞.eval2 (point2 s) ⊓ 𝔟.eval2 (point2 s)) - (𝔞.inf2 𝔟).growthRate) + 4 * δ := by
    intro s _
    have e1 := (ApproximableFamily.dist_le_iff_forall _ _ _).1 hInPolar s
    have e2 := (ApproximableFamily.dist_le_iff_forall _ _ _).1 nb s
    change dist2 (x.1 s) (𝔞.eval2 (point2 ((FrobeniusData.one2 K).onePointInverseIterate f s))) ≤ δ at e1
    change dist2 (y.1 s) (𝔟.eval2 (point2 ((FrobeniusData.one2 K).onePointInverseIterate f s))) ≤ δ at e2
    rw [FrobeniusData.one_down] at e1 e2
    have hFibreInfDist := dist_sup_inf_le_add (x.1 s) (𝔞.eval2 (point2 s)) (y.1 s) (𝔟.eval2 (point2 s))
    have hFibreInfValBounds := abs_le.1 (abs_val_sub_le_valDist (x.1 s ⊓ y.1 s) (𝔞.eval2 (point2 s) ⊓ 𝔟.eval2 (point2 s)))
    have hInfValBounds := abs_le.1 (abs_val_sub_le_valDist (x ⊓ y) (gen (FrobeniusData.one2 K) f _ (ha.inf2 hb)))
    have hFibreSupBound := valDist_nonneg (x.1 s ⊔ y.1 s) (𝔞.eval2 (point2 s) ⊔ 𝔟.eval2 (point2 s))
    rw [val_gen] at hInfValBounds
    change _ ≤ val (𝔞.eval2 (point2 s) ⊓ 𝔟.eval2 (point2 s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := SaturatedFamily.drop ha hb T
  simp only [FrobeniusData.one_qpow, NNReal.coe_one, div_one] at hApproxA hApproxB ⊢
  exact ⟨f, _, _, ha.join2 hb, ha.inf2 hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end LatticeApproximation2
end LocalModels
end AuxiliaryTheory
