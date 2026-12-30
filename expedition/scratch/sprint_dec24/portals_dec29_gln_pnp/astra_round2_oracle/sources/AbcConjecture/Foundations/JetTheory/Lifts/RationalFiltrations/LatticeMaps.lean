module

public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice
public import AbcConjecture.Foundations.JetTheory.BlockGradings
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Preliminaries.Probability.NormalMoments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

section Exact
variable {L : Type*} [RkLat L]
private theorem inRange_iff {z : Fil L} {R : ℝ} : InRange z R ↔ z.Within R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem InRange.mono {z : Fil L} {R R' : ℝ} (h : InRange z R) (hR : R ≤ R') : InRange z R' :=
  inRange_iff.2 ((inRange_iff.1 h).mono hR)
theorem InRange.zero_le {z : Fil L} {R : ℝ} (h : InRange z R) (hL : mass L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [RkLat.val_bot, ← mass, hL] at e
  exact one_ne_zero e
theorem InRange.nrm_le {z : Fil L} {R : ℝ} (h : InRange z R) (hL : mass L = 1) : nrm z ≤ R ∧ |z.mean| ≤ R :=
  have le := (inRange_iff.1 h).nrm_le (h.zero_le hL) hL.le
  ⟨le, (Fil.abs_mean_le_nrm hL z).trans le⟩
theorem InRange.smul {z : Fil L} {R : ℝ} (h : InRange z R) (c : ℝ≥0) : InRange (c • z) (c * R) :=
  inRange_iff.2 ((inRange_iff.1 h).smul c)
theorem InRange.addConst {z : Fil L} {R : ℝ} (h : InRange z R) (c : ℝ) : InRange (z.addConst c) (R + |c|) :=
  ⟨(inRange_iff.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem InRange.box {y z : Fil L} {R R' : ℝ} (h : InRange y R) (h' : InRange z R') :
    InRange (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := Fil.inf_le_box_step y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Fil.box_step]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem inRange_clip_self (a : ℝ≥0) (z : Fil L) : InRange (z.clip a) a := inRange_iff.2 (z.within_clip_self a)
theorem InRange.clip_eq_self_of_inRange {z : Fil L} {a : ℝ≥0} (h : InRange z a) : z.clip a = z := (inRange_iff.1 h).clip_eq_self
theorem dist_centered_le (hL : mass L = 1) (y : Fil L) {x : Fil L} (hx : x.mean = 0) :
    dist y.ctr x ≤ dist y x ∧ |y.mean| ≤ dist y x := by
  have e : x.ctr = x := by rw [Fil.ctr, hx, neg_zero, Fil.addConst_zero]
  exact ⟨by simpa only [e] using Fil.dist_centered_le₂ hL y x, by simpa only [hx, sub_zero] using Fil.abs_mean_sub_le hL y x⟩

private theorem cut_sq_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem HasSubGaussianMoments.dist_clip_sq_le_of_subGaussian {L : Type} [RkLat L] {x : Fil L} (h : HasSubGaussianMoments x) {σ : ℝ} (hσ : nrm x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.clip a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast doubleFactorial_le_pow k
  have := nrm_nonneg x
  calc dist x (x.clip a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.law := Fil.dist_clip_sq a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.law :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (cut_sq_le ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem ratio_pow_le {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem eventually_dist_clip_le₂ (c : ℕ) : ∀ᶠ s : Sc in adm, ∀ {L : Type} [RkLat L] (x : Fil L) (a : ℝ≥0), HasSubGaussianMoments x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * nrm x ≤ a → dist x (x.clip a) ≤ s.ti c := by
  filter_upwards [ev_pos, ev_J 1 (4 * c), eventually_error_pos_antitone] with s ⟨ht, hl, hJ⟩ hJc ⟨_, _, ti, _⟩ L _ x a hx ha hσ
  have hl0 : 0 < s.lam := by linarith
  have hJ0 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := nrm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (nrm_nonneg x))
    have range : InRange x (0 : ℝ≥0) := zero ▸ ⟨Fil.const_step_of_le (by simp), fun _ => Fil.const_step_of_lt⟩
    rw [range.clip_eq_self_of_inRange, dist_self]
    exact (ti c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (ti c).le two_ne_zero).1 ?_
  calc dist x (x.clip a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * nrm x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_clip_sq_le_of_subGaussian le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact ratio_pow_le ht pos (nrm_nonneg x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJc
    _ = s.ti c ^ 2 := by rw [Sc.ti, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem party_subG_F_of_plus {x : LeveledPartitionParty Name} (h : x.Plus) : HasSubGaussianMoments (W.F x) := fun k => by
  have law : (W.F x).law = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine Fil.law_unique _ fun a => ?_
    rw [FiniteLengthSystem.val_eq_length, W.length_step_of_plus h, normalTail, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.mean_F h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_even_pow_normal]
  exact ⟨(integrable_pow_normal _).const_mul _, (mul_comm _ _).le⟩
theorem plus_negCoordinatePartition (I : Finset Name) : (LeveledPartitionParty.FT ⊤ I).Plus := ⟨I, LeveledPartitionParty.isOn_variablePartition le_top⟩
end Model
theorem subGaussian_varFiltration {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} {Z : NameSampleSpace → Γ} (h : Loc Z) : HasSubGaussianMoments (FZ W Z) :=
  party_subG_F_of_plus (plus_F h)
theorem subGaussian_negCoordinateFiltration {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (I : Finset Name) :
    HasSubGaussianMoments (negCoordinateFiltration W I) ∧ nrm (negCoordinateFiltration W I) ^ 2 = H (CoordinateRestriction₂ I) :=
  ⟨party_subG_F_of_plus (plus_negCoordinatePartition I), by rw [(opp_nrm (opp_negCoordinateFiltration (W := W) I)).1, norm_sq_varFiltration (uniform_coordinateRestriction I).1]⟩
theorem renaming_smul_clip {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) (a : ℝ≥0) (u : W.M.F) :
    g • u.clip a = (g • u).clip a := Fil.mapVal_clip_comm _ (W.act_length g Unit) (W.act.hom g).app_top a u
theorem InRange.prZ {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} (Z : NameSampleSpace → Γ) {u : W.M.F} {R : ℝ}
    (h : InRange u R) : InRange (prZ Z u) R := by
  lift R to ℝ≥0 using h.zero_le W.mass
  have cc := (cone_fix (X := W.M.F) Z).1.cconv (cone_fix Z).2
  have fix : Fix Z ((JetTheory.prZ Z u).clip R) := fun g hg =>
    (renaming_smul_clip g R _).trans (congrArg _ (Hadamard.proj_mem cc u g hg))
  have near := (Fil.lipschitzWith_one_clip R).dist_le_mul u (JetTheory.prZ Z u)
  rw [h.clip_eq_self_of_inRange, NNReal.coe_one, one_mul] at near
  rw [JetTheory.prZ, ← Hadamard.proj_unique cc fix near]
  exact inRange_clip_self R _
theorem mapVal_range {L L' : Type*} [RkLat L] [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : Fil L} {δ R : ℝ} : (InRange u R → InRange (Fil.mapVal f hv ht u) R) ∧
      (OnMesh u δ R → OnMesh (Fil.mapVal f hv ht u) δ R) :=
  have range : InRange u R → InRange (Fil.mapVal f hv ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (Fil.map_bot_of_val f hv)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem g_step_range {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) {u : W.M.F} {δ R : ℝ} :
    (InRange u R → InRange (g • u) R) ∧ (OnMesh u δ R → OnMesh (g • u) δ R) :=
  mapVal_range _ (W.act_length g Unit) (W.act.hom g).app_top

end AbcFoundations.JetTheory
