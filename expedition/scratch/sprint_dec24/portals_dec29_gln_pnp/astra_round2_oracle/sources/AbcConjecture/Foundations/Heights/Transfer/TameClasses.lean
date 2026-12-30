module

public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone TameOperations
namespace Setup
variable {R : Regime} (S : Setup R)
abbrev SetupConeUltralimit := AbcFoundations.Heights.FiltrationConeUltralimit R S.lam S.A
abbrev Adm := AbcFoundations.Heights.Adm S.d R S.lam
abbrev Rep := AbcFoundations.Heights.Rep S.d R S.lam
abbrev Bdd := AbcFoundations.Heights.Bdd S.d R S.lam
abbrev Tame := AbcFoundations.Heights.Tame S.d R S.lam
abbrev ClassHeight := AbcFoundations.Heights.ClassHeight S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ulim R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem mv_lip (g : GroupSeq) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toLeveledPartitionPartyModel.isometry_mv (g i)).lipschitzWith
theorem mv_zero (g : GroupSeq) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [LeveledPartitionPartyModel.smul_def, LeveledPartitionPartyModel.mv_zero, dist_self, mul_zero]⟩
def ultralimitSMul (g : GroupSeq) : S.SetupConeUltralimit → S.SetupConeUltralimit := (MetricUltralimit₂.exists_map (fun i y => g i • y) 1 (S.mv_lip g) (S.mv_zero g)).choose
theorem lipschitz_clip_center (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.clip (a * S.lam i)).ctr :=
  .of_dist_le_mul fun y z => (Fil.dist_centered_le₂ (mass_one S.A) _ _).trans ((Fil.lipschitzWith_one_clip _).dist_le_mul y z)
theorem clip_center_zero_bounded (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).clip (a * S.lam i)).ctr) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TameOperations.clip_zero, Fil.centering_zero, dist_self, mul_zero]⟩
def ultralimitClip (a : ℝ≥0) : S.SetupConeUltralimit → S.SetupConeUltralimit :=
  (MetricUltralimit₂.exists_map (fun i y => (y.clip (a * S.lam i)).ctr) 1 (S.lipschitz_clip_center a) (S.clip_center_zero_bounded a)).choose

private abbrev Pre := PreULim R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitz_ultralimitSMul (g : GroupSeq) : LipschitzWith 1 (S.ultralimitSMul g) :=
  (MetricUltralimit₂.exists_map _ 1 (S.mv_lip g) (S.mv_zero g)).choose_spec.1

private def Pre.map {S : Setup R} (f : ℕ → S.A.M.F → S.A.M.F) (lip : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.Pre) : S.Pre :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (lip i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def Pre.mv {S : Setup R} (g : GroupSeq) : S.Pre → S.Pre :=
  Pre.map (fun i y => g i • y) (S.mv_lip g) fun i => S.A.toLeveledPartitionPartyModel.mv_zero (g i)
private def Pre.clip {S : Setup R} (a : ℝ≥0) : S.Pre → S.Pre :=
  Pre.map (fun i y => (y.clip (a * S.lam i)).ctr) (S.lipschitz_clip_center a) fun i => by rw [TameOperations.clip_zero, Fil.centering_zero]

private theorem ultralimitSMul_mk (g : GroupSeq) (p : S.Pre) : S.ultralimitSMul g (MetricUltralimit₂.mk p) = MetricUltralimit₂.mk (p.mv g) :=
  (MetricUltralimit₂.exists_map _ 1 (S.mv_lip g) (S.mv_zero g)).choose_spec.2 p _ fun _ => rfl
private theorem ultralimitClip_mk (a : ℝ≥0) (p : S.Pre) : S.ultralimitClip a (MetricUltralimit₂.mk p) = MetricUltralimit₂.mk (p.clip a) :=
  (MetricUltralimit₂.exists_map _ 1 (S.lipschitz_clip_center a) (S.clip_center_zero_bounded a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.SetupConeUltralimit} {y y' : ℕ → S.A.M.F}
private theorem Pre.tendsto_dist (p q : S.Pre) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (MetricUltralimit₂.mk p) (MetricUltralimit₂.mk q))) :=
  (MetricUltralimit₂.tendsto_dist p q).congr fun i => abs_one_div_mul S i _

private theorem Pre.rep (p : S.Pre) (h : S.Adm y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.Rep y (MetricUltralimit₂.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, MetricUltralimit₂.mk_eq_mk.2 (e.congr fun i => (abs_one_div_mul S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [abs_one_div_mul] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem mean_of_near (h : (fun i => (y i).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mean - (y' i).mean) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Fil.abs_mean_sub_le (mass_one S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (isLittleO_lam S e))

private theorem near_of_le {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_div_lam S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem Adm.height_of_le (h : S.Adm y) (fin : ∀ i, S.A.Fin' (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem Rep.tendsto_dist (h : S.Rep y x) (h' : S.Rep y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact Pre.tendsto_dist ⟨y, b⟩ ⟨y', b'⟩
theorem Rep.tendsto_inner_rep_div (h : S.Rep y x) (h' : S.Rep y' z) :
    Tendsto (fun i => HCone.ip (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (HCone.ip x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (MetricUltralimit₂.tendsto_inner_mk ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem Rep.tendsto_nrm (h : S.Rep y x) :
    Tendsto (fun i => HCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (HCone.nrm x)) ∧
    Tendsto (fun i => HCone.nrm (y i).ctr / S.lam i) (R.U : Filter ℕ) (𝓝 (HCone.nrm x)) ∧
    Tendsto (fun i => dist (y i) (y i).ctr / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).ctr / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_center_self (mass_one S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have whole : Tendsto (fun i => HCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (HCone.nrm x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (MetricUltralimit₂.tendsto_nrm ⟨y, b⟩).congr fun i => abs_one_div_mul S i _
  refine ⟨whole, whole.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem Adm.tendsto_ht (h : S.Adm y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := abs_div_le S h.height
  have lim := tendsto_ultralimit_of_bounded R.U hC
  exact ⟨lim, ge_of_tendsto lim ((scale_pos S).mono fun i hi => div_nonneg (S.d.D_nonneg (h.fin i)) hi.le)⟩
theorem Adm.exists_rep (h : S.Adm y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), HCone.nrm (y i) ≤ C * S.lam i) :
    ∃ x, S.Rep y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, one_le_lam S] with i hi h₁
  rwa [abs_one_div_mul, div_le_iff₀ (by linarith)]
theorem Rep.of_near (h : S.Rep y x) (h' : S.Adm y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.Rep y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact Pre.rep ⟨y, b⟩ h' e
theorem adm_of_eventually (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.Adm y' ∧ (∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.Fin' (y' i) ∧ HarderNarasimhan.IsIntegerLabel (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.zero, HarderNarasimhan.IsIntegerLabel.zero.of_le (Nat.zero_le _)⟩]
  have same : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (same.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (same.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, same⟩
private theorem Adm.ht_le (h : S.Adm y) (h' : S.Adm y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_ht.1 (h.tendsto_ht.1.const_mul t) ((scale_pos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem rep_zero : S.Rep (fun _ => 0) 0 :=
  ⟨⟨fun _ => .zero, ⟨fun _ => 0, fun _ => .zero, const_isBigO_range R _⟩,
    by simpa only [Fil.mean_zero] using isLittleO_zero _ _,
    by simpa only [S.d.D_zero] using isBigO_zero _ _⟩, _, MetricUltralimit₂.zero_def⟩
private theorem Adm.box (h : S.Adm y) (h' : S.Adm y') :
    S.Adm (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hρ'⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hρ').add (const_isBigO_range R _)
  have margin := (sq_isLittleO S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    D_box_le S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((lab i).of_le (by omega))
      ((lab' i).of_le (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.Adm fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (lab i).box_mesh (lab' i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hρ'
    · simpa only [Fil.mean_box] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add margin.isBigO)
      exact (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_ht.1.add h'.tendsto_ht.1).add margin.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_ht.1 lim ((scale_pos S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem Rep.box (h : S.Rep y x) (h' : S.Rep y' z) :
    S.Rep (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨adm', b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := MetricUltralimit₂.box_mk (⟨y, b⟩ : S.Pre) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(Adm.box adm adm').1, hw, sum⟩, (Adm.box adm adm').2⟩
theorem Rep.smul (h : S.Rep y x) (t : ℝ≥0) : ∃ y', S.Rep y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, HarderNarasimhan.IsIntegerLabel (y i) ρ → HarderNarasimhan.IsIntegerLabel (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD near lab using fun i => exists_smul S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    near_of_le (.of_forall fun i => (dist_comm _ _).trans_le (near i))
  have adm' : S.Adm y' :=
    ⟨fin, ⟨_, fun i => lab i _ (hy i), ceil_isBigO_range (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      mean_of_near (by simpa only [Fil.mean_smul] using adm.mean.const_mul_left t) e, Adm.height_of_le adm fin hD⟩
  exact ⟨y', Pre.rep (MetricUltralimit₂.preSmul t ⟨y, b⟩) adm' e, Adm.ht_le adm adm' hD, near, lab⟩
theorem Rep.mv (h : S.Rep y x) (g : GroupSeq) :
    S.Rep (fun i => g i • y i) (S.ultralimitSMul g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.D_mv (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).mv _, ⟨ρ, fun i => intLab_mv (hy i) _, hρ⟩, ?_, ?_⟩, _, S.ultralimitSMul_mk g ⟨y, b⟩⟩, ?_⟩
  · simpa only [LeveledPartitionPartyModel.smul_def, LeveledPartitionPartyModel.mean_mv] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem Rep.clip (h : S.Rep y x) (a : ℝ≥0) : ∃ y', S.Rep y' (S.ultralimitClip a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).clip (a * S.lam i)).ctr) ≤ 3) ∧
    ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD near lab using fun i => exists_isIntegerLabel_near_clip S.d (adm.fin i) (hy i) (a * S.lam i)
  have lab' : ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using lab i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).clip (a * S.lam i)).ctr (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    near_of_le (.of_forall fun i => (dist_comm _ _).trans_le (near i))
  have adm' : S.Adm y' :=
    ⟨fin, ⟨_, lab', ceil_isBigO_range (fun i => by positivity) ((lam_isBigO_range S).const_mul_left _) 0⟩,
      mean_of_near (by simpa only [Fil.mean_centered (mass_one S.A)] using isLittleO_zero _ _) e,
      Adm.height_of_le adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ Adm.ht_le adm adm' hD', fun i => (near i).trans (by norm_num), lab'⟩
  rw [S.ultralimitClip_mk a ⟨y, b⟩]
  exact Pre.rep _ adm' e

theorem Bdd.tame {a} (h : x ∈ S.Bdd a) : x ∈ S.Tame :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem Bdd.mono {a a'} (h : x ∈ S.Bdd a) (ha : a ≤ a') : x ∈ S.Bdd a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.of_le (Nat.ceil_mono (by gcongr))⟩
theorem Bdd.smul {a} (h : x ∈ S.Bdd a) (t : ℝ≥0) : t • x ∈ S.Bdd (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', rep', -, -, lab⟩ := Rep.smul rep t
  obtain ⟨ρ, hy', -⟩ := rep'.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).clip (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine near_of_le (c := t + 2) (hy.mono fun i hi => ?_)
    have move := dist_clip_clip_le_abs_sub (mass_one S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [clip_eq_self_of_isIntegerLabel (lab i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (rep'.1.fin i).clip (n i)
  have lab' := fun i => isIntegerLabel_clip (hy' i) (n i)
  refine ⟨fun i => (y' i).clip (n i), rep'.of_near ⟨fin, ⟨n, lab', ?_⟩, mean_of_near rep'.1.mean e, ?_⟩ e,
    .of_forall lab'⟩
  · exact ceil_isBigO_range (fun i => by positivity) ((lam_isBigO_range S).const_mul_left _) 0
  · exact Adm.height_of_le rep'.1 fin fun i => (S.d.D_clip_le (rep'.1.fin i) _).trans_eq (one_mul _).symm
private theorem Bdd.box {a a'} (h : x ∈ S.Bdd a) (h' : z ∈ S.Bdd a') : x ⊞₂ z ∈ S.Bdd (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', rep', hy'⟩ := h'
  refine ⟨_, (Rep.box rep rep').1, ?_⟩
  filter_upwards [hy, hy', one_le_lam S] with i hi hi' h₁
  refine (hi.box_mesh hi').of_le (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem Bdd.mv {a} (h : x ∈ S.Bdd a) (g : GroupSeq) : S.ultralimitSMul g x ∈ S.Bdd a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (Rep.mv rep g).1, hy.mono fun i hi => intLab_mv hi (g i)⟩
private theorem Rep.ultralimitClip_mem_bounded_of_rep (h : S.Rep y x) (a : ℝ≥0) : S.ultralimitClip a x ∈ S.Bdd (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.clip a
  exact ⟨y', rep, .of_forall lab⟩
theorem Rep.tame (h : S.Rep y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).clip (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.Tame := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.ultralimitClip a x, Set.mem_iUnion.2 ⟨_, h.ultralimitClip_mem_bounded_of_rep a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_nrm.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.ultralimitClip_mk a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (Pre.tendsto_dist _ _) bound ?_
  filter_upwards [ha, one_le_lam S] with i hi h₁
  have tri := dist_triangle (y i) (y i).ctr ((y i).clip (a * S.lam i)).ctr
  have short := Fil.dist_centered_le₂ (mass_one S.A) (y i) ((y i).clip (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (tri.trans (by linarith)) (Nat.cast_nonneg _)
private theorem tame_map {f : S.SetupConeUltralimit → S.SetupConeUltralimit} (hf : Continuous f) (rep : ∀ y x, S.Rep y x → ∃ y', S.Rep y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.Bdd a, ∃ a', f x ∈ S.Bdd a') : ∀ x ∈ S.Tame, f x ∈ S.Tame := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem tame_zero : (0 : S.SetupConeUltralimit) ∈ S.Tame :=
  Bdd.tame (a := 0) ⟨_, rep_zero, .of_forall fun _ => HarderNarasimhan.IsIntegerLabel.zero.of_le (Nat.zero_le _)⟩
theorem tame_smul (t : ℝ≥0) : ∀ x ∈ S.Tame, t • x ∈ S.Tame :=
  tame_map (LipschitzWith.of_dist_le_mul fun x z => (HCone.dist_smul t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, Bdd.smul h t⟩
theorem tame_box : ∀ x ∈ S.Tame, ∀ z ∈ S.Tame, x ⊞₂ z ∈ S.Tame := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (Rep.box hy hy').1⟩, map_mem_closure₂ continuous_box hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, Bdd.box ha ha'⟩
theorem ultralimitSMul_mem_tame (g : GroupSeq) : ∀ x ∈ S.Tame, S.ultralimitSMul g x ∈ S.Tame :=
  tame_map (S.lipschitz_ultralimitSMul g).continuous (fun _ _ h => ⟨_, (h.mv g).1⟩) fun a _ h => ⟨a, Bdd.mv h g⟩
theorem ultralimitClip_mem_bounded_of_tame (a : ℝ≥0) : ∀ x ∈ S.Tame, S.ultralimitClip a x ∈ S.Bdd (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => Rep.ultralimitClip_mem_bounded_of_rep hy a
theorem ultralimitSMul_one (x : S.SetupConeUltralimit) : S.ultralimitSMul 1 x = x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective x
  exact (S.ultralimitSMul_mk 1 p).trans (MetricUltralimit₂.mk_congr (.of_forall fun i => one_smul _ (p.val i)))
theorem ultralimitSMul_mul (g h : GroupSeq) (x : S.SetupConeUltralimit) : S.ultralimitSMul (g * h) x = S.ultralimitSMul g (S.ultralimitSMul h x) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective x
  rw [S.ultralimitSMul_mk, S.ultralimitSMul_mk, S.ultralimitSMul_mk]
  exact MetricUltralimit₂.mk_congr (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem ultralimitSMul_box (g : GroupSeq) (x z : S.SetupConeUltralimit) : S.ultralimitSMul g (x ⊞₂ z) = S.ultralimitSMul g x ⊞₂ S.ultralimitSMul g z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective z
  obtain ⟨w, hw, sum⟩ := MetricUltralimit₂.box_mk p q
  obtain ⟨w', hw', sum'⟩ := MetricUltralimit₂.box_mk (Pre.mv g p) (Pre.mv g q)
  rw [sum, S.ultralimitSMul_mk, S.ultralimitSMul_mk, S.ultralimitSMul_mk, sum']
  refine MetricUltralimit₂.mk_congr (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toLeveledPartitionPartyModel.mv_box (g i) _ _)
theorem ultralimitSMul_smul (g : GroupSeq) (t : ℝ≥0) (x : S.SetupConeUltralimit) : S.ultralimitSMul g (t • x) = t • S.ultralimitSMul g x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective x
  rw [MetricUltralimit₂.smul_mk, S.ultralimitSMul_mk, S.ultralimitSMul_mk, MetricUltralimit₂.smul_mk]
  exact MetricUltralimit₂.mk_congr (.of_forall fun i => S.A.toLeveledPartitionPartyModel.mv_smul (g i) t (p.val i))
theorem inner_ultralimitSMul (g : GroupSeq) (x z : S.SetupConeUltralimit) : HCone.ip (S.ultralimitSMul g x) (S.ultralimitSMul g z) = HCone.ip x z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective z
  rw [S.ultralimitSMul_mk, S.ultralimitSMul_mk]
  refine tendsto_nhds_unique (MetricUltralimit₂.tendsto_inner_mk _ _) ((MetricUltralimit₂.tendsto_inner_mk p q).congr fun i => ?_)
  exact congrArg _ (S.A.toLeveledPartitionPartyModel.inner_move_move₃ (g i) (p.val i) (q.val i)).symm
end Setup

end AbcFoundations.Heights
