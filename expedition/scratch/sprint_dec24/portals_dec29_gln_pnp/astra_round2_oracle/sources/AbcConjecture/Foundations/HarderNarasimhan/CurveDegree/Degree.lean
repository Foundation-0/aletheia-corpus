module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeCompleteness
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace CurveDegree
open ValLat Cv
variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem Q_succ (Λ : Lev K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Lev.Q, pow_succ']

theorem coe_Q_pos (Λ : Lev K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.Q_pos f

theorem det_ne_zero (s : OnePoint K) : (nodeMat s).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero

theorem degree_pullback_div (𝔟 : Subbundle₂ M) (f : ℕ) : (𝔟.pull Λ).dg / Λ.Q (f + 1) = 𝔟.dg / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull_rank_degree Λ).2.2, Q_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem conAt_pull (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).conAt Λ (f + 1) s z = 𝔟.conAt Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [Subbundle₂.conAt, Subbundle₂.conAt, Q_succ, mul_smul, Subbundle₂.con_pull, Lev.root_succ, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem exists_lift {f g : ℕ} {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.dg / Λ.Q g = 𝔟.dg / Λ.Q f ∧ ∀ s z, 𝔠.conAt Λ g s z = 𝔟.conAt Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (gen_pull _ hc).trans e, (degree_pullback_div 𝔠 _).trans deg,
      fun s z => (conAt_pull 𝔠 _ s z).trans (con s z)⟩

theorem near_iff {x : Cv Λ M} {f : ℕ} {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) {ε : ℝ} :
    Near Λ x.1 f 𝔟 ε ↔ d1 x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (d1_le_iff x (gen Λ f 𝔟 h) ε).symm

theorem cst_eq_gen (S : M.Sub Unit) : cst Λ S = gen Λ 0 (Subbundle₂.const S) (Subbundle₂.const_finDeg S).1 :=
  Cv.ext fun _ => (Subbundle₂.const_fib S _).symm

def leastDegreeNear (x : Cv Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : Subbundle₂ M) (_ : Near Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.dg / Λ.Q f)

omit [Infinite K] in
theorem degree_eq_iSup_leastDegreeNear (x : Cv Λ M) : dg x = ⨆ ε ∈ Set.Ioi (0 : ℝ), leastDegreeNear x ε := rfl

theorem leastDegreeNear_le {x : Cv Λ M} {f : ℕ} {𝔟 : Subbundle₂ M} {h : 𝔟.FinDeg} {ε : ℝ} (near : d1 x (gen Λ f 𝔟 h) ≤ ε) :
    leastDegreeNear x ε ≤ ENNReal.ofReal (𝔟.dg / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((near_iff h).2 near) le_rfl))

theorem degree_gen_le (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : dg (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.dg / Λ.Q f) :=
  iSup₂_le fun _ hε => leastDegreeNear_le (h := h) ((d1_self _).trans_le hε.le)

theorem exists_near (x : Cv Λ M) (hx : dg x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, d1 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.dg / Λ.Q g ≤ (dg x).toReal + ε := by
  have lt : leastDegreeNear x ε < ENNReal.ofReal ((dg x).toReal + ε) :=
    calc leastDegreeNear x ε ≤ dg x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (dg x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [leastDegreeNear, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, near, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, deg', -⟩ := exists_lift (Λ := Λ) near.1 hg
  exact ⟨𝔠, hc, e ▸ (near_iff near.1).1 near,
    deg' ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem degree_le_ofReal_of_approx {x : Cv Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, d1 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.dg / Λ.Q f ≤ c + ε) : dg x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, near, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc leastDegreeNear x ε ≤ ENNReal.ofReal (𝔟.dg / Λ.Q f) := leastDegreeNear_le (near.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem degreeEnvelope_le_of_tendsto (x : ℕ → Cv Λ M) (y : Cv Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => d1 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, dg (x i) ≤ c) : dg y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (degree_le_ofReal_of_approx fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, near, deg⟩ := (exists_near (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [d1_triangle y (x i) (gen Λ f 𝔟 hb), d1_comm y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem degree_add_degree_le_of_approx {u v : Cv Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, d1 u (gen Λ f 𝔞 ha) ≤ ε ∧ d1 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.dg / Λ.Q f + 𝔟.dg / Λ.Q f + r ≤ c + ε) : dg u + dg v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [degree_eq_iSup_leastDegreeNear, degree_eq_iSup_leastDegreeNear, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, nv, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have h𝔞 := div_nonneg 𝔞.subbundle_degree_nonneg (coe_Q_pos Λ f).le
  have h𝔟 := div_nonneg 𝔟.subbundle_degree_nonneg (coe_Q_pos Λ f).le
  calc leastDegreeNear v ε' + (leastDegreeNear u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.dg / Λ.Q f) + (ENNReal.ofReal (𝔞.dg / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (leastDegreeNear_le (nv.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (leastDegreeNear_le (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.dg / Λ.Q f + (𝔞.dg / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h𝔟 (add_nonneg h𝔞 hr), ENNReal.ofReal_add h𝔞 hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem near_join_inf {x y : Cv Λ M} {f : ℕ} {𝔞 𝔟 : Subbundle₂ M} {ha : 𝔞.FinDeg} {hb : 𝔟.FinDeg} {η : ℝ}
    (nx : d1 x (gen Λ f 𝔞 ha) ≤ η) (ny : d1 y (gen Λ f 𝔟 hb) ≤ η) :
    d1 (x ⊔ y) (gen Λ f _ (ha.join hb)) ≤ 2 * η ∧ d1 (x ⊓ y) (gen Λ f _ (ha.inf hb)) ≤ 2 * η := by
  have := d1_sup_sup_add_d1_inf_inf_le x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_join, ← gen_inf] at this
  constructor <;> linarith [d1_nonneg (x ⊔ y) (gen Λ f _ (ha.join hb)), d1_nonneg (x ⊓ y) (gen Λ f _ (ha.inf hb))]

omit [Infinite K] in
private theorem ofReal_add_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem degree_submodular (x y : Cv Λ M) : dg (x ⊔ y) + dg (x ⊓ y) ≤ dg x + dg y := by
  rcases eq_or_ne (dg x + dg y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← ofReal_add_toReal hx hy, ← add_zero (dg (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine degree_add_degree_le_of_approx le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, nx, dx⟩, 𝔟, hb, ny, dy⟩ :=
    ((exists_near x hx (half_pos hε)).and (exists_near y hy (half_pos hε))).exists
  obtain ⟨nj, ni⟩ := near_join_inf nx ny
  have drop := div_le_div_of_nonneg_right (Subbundle₂.drop ha hb ∅) (coe_Q_pos Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem val_inf_le (x y : Cv Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (val_ev s _).ge.trans (val_mono ((ev s).monotone.map_inf_le x y))

theorem drop (x y : Cv (Lev.one K) M) (T : Finset (OnePoint K)) :
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ dg x + dg y := by
  rcases eq_or_ne (dg x + dg y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (val_inf_le x y s)
  rw [← ofReal_add_toReal hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine degree_add_degree_le_of_approx (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, nx, dx⟩, 𝔟, hb, ny, dy⟩ := ((exists_near x hx hη).and (exists_near y hy hη)).exists
  obtain ⟨nj, ni⟩ := near_join_inf nx ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FiniteLengthSystem.lg (M := M) (𝔞.fib (pt s) ⊓ 𝔟.fib (pt s)) - (𝔞.inf 𝔟).rk) + 4 * η := fun s _ => by
    have h₁ := (d1_le_iff ..).1 nx s
    have h₂ := (d1_le_iff ..).1 ny s
    simp only [gen, Subbundle₂.at, Lev.one_root] at h₁ h₂
    have h₃ := d1_sup_sup_add_d1_inf_inf_le (x.1 s) (𝔞.fib (pt s)) (y.1 s) (𝔟.fib (pt s))
    have h₄ := (abs_le.1 (abs_val_sub_le (x.1 s ⊓ y.1 s) (𝔞.fib (pt s) ⊓ 𝔟.fib (pt s)))).2
    have h₅ := (abs_le.1 ((abs_val_sub_le _ _).trans ni)).1
    rw [val_gen] at h₅
    rw [← FiniteLengthSystem.val_eq_length]
    linarith [d1_nonneg (x.1 s ⊔ y.1 s) (𝔞.fib (pt s) ⊔ 𝔟.fib (pt s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, nj.trans (by linarith), ni.trans (by linarith), ?_⟩
  simp only [Lev.one_Q, NNReal.coe_one, div_one] at dx dy ⊢
  linarith [Subbundle₂.drop ha hb T]

end CurveDegree
end HarderNarasimhan
end AbcFoundations
