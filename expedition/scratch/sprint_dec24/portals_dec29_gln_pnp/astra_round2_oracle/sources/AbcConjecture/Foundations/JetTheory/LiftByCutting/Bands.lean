module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.DigitBandSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ}

theorem cast_ne (h : Par p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.p7), ZMod.val_cast_of_lt (hb.trans_le h.p7)] at this
  exact hab this
theorem card_nodesZeroTwoThree (h : Par p η l) : (NodesZeroTwoThree p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast cast_ne h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [NodesZeroTwoThree, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem six_notMem (h : Par p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ NodesZeroTwoThree p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast cast_ne h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [NodesZeroTwoThree, h₁, h₂, h₃]
theorem four_ne (h : Par p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast cast_ne h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem indep_single {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : Vec p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def three (p : ℕ) (l : ℝ) : ℝ≥0 := ((NodesZeroTwoThree p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem coe_theta (h : Par p η l) : (theta η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.l2]) (by linarith [h.η4]))
omit [Fact p.Prime] in
theorem coe_windowUpperEndNNReal (h : Par p η l) : (WindowUpperEndNNReal η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.l2]) (by linarith [h.η0]))
theorem three_eq (h : Par p η l) : three p l = WindowUpperEndNNReal η l + theta η l := by
  refine NNReal.eq ?_
  rw [three, card_nodesZeroTwoThree h, NNReal.coe_add, coe_theta h, coe_windowUpperEndNNReal h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.l2])]
  push_cast
  ring

structure CurveProfiles (p : ℕ) [Fact p.Prime] (η l : ℝ) (γp γm : ℝ → ℝ≥0) : Prop where
  hp : IsBoundedBorelProfile p γp
  hm : IsBoundedBorelProfile p γm
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, γm μ ≤ theta η l ∧ γp μ - theta η l = psi η l μ
  curve : ∀ (M : FiniteLengthSystem.{0} (Kb p)) (B : Bands p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      hR p (NodesZeroTwoThree p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (planeLine₂ p d d' v)) (6 : ZMod p) =
        B.F (S.indicator γp) (planeLine₂ p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator γm) (planeLine₂ p d d' (2 : ZMod p))
theorem exists_curveProfiles (h : Par p η l) : ∃ γp γm, CurveProfiles p η l γp γm :=
  let ⟨γp, γm, hp, hm, val, curve⟩ := curve_six_profiles h
  ⟨γp, γm, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, curve⟩

theorem indicator_mul_windowIndicator (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ win η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ win η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ win η l <;> simp [windowIndicator, h₁, h₂]

variable {γp γm : ℝ → ℝ≥0} {S : Set ℝ}
theorem CurveProfiles.pos (hb : CurveProfiles p η l γp γm) (h : Par p η l) (hA : win η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    levelDigitProfile η l j (three p l) (S.indicator γp) i μ - theta η l = levelDigitProfile η l j (WindowUpperEndNNReal η l) (psi η l) i μ ∧
      levelDigitProfile η l j (three p l) (S.indicator γm) i μ - theta η l = levelDigitProfile η l j (WindowUpperEndNNReal η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [three_eq h]
  by_cases hw : μ ∈ win η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [levelDigitProfile, windowIndicator, ite_apply, hw, hA hw, v₂, v₃]
    · simp [levelDigitProfile, windowIndicator, ite_apply, hw, lt, lt.ne]
  · have z : psi η l μ = 0 := by simpa [hw] using (h.psi_le μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases i₀ : i = 0 <;> simp [levelDigitProfile, windowIndicator, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem CurveProfiles.mul_psi (hb : CurveProfiles p η l γp γm) (h : Par p η l) (hA : win η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator γp μ * psi η l μ : ℝ) = psi η l μ * psi η l μ + theta η l * psi η l μ := by
  rcases (zero_le (a := psi η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : theta η l ≤ γp μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.psi_le μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : Digits W)
theorem CurveProfiles.curve_six_eq_band_box_band (hb : CurveProfiles p η l γp γm) (hS : MeasurableSet S) {e e' : NameSampleSpace → ZMod p} (he : Unif (pair e e')) :
    hR p (NodesZeroTwoThree p) (fun v => D.band (S.indicator fun _ => l.toNNReal) (planeLine e e' v)) (6 : ZMod p) =
      D.band (S.indicator γp) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.band (S.indicator γm) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := exists_indep Unit (unif_vec he).1
  obtain ⟨B, hB, -⟩ := (unif_vec he).exists_blk i.symm
  obtain ⟨B', -, link, -⟩ := D.exists_bands_at (unif_vec he) hB
  have line : ∀ γ, IsBoundedBorelProfile p γ → ∀ v,
      B'.F γ (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.band γ (planeLine e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [planeLine]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [planeLine]
  have := hb.curve _ B' _ _ (indep_single zero_ne_one) S hS
  simp only [line _ ((IsBoundedBorelProfile.const _).indicator hS), line _ (hb.hp.indicator hS), line _ (hb.hm.indicator hS)] at this
  simpa [planeLine] using this

theorem CurveProfiles.digits (hb : CurveProfiles p η l γp γm) (h : Par p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair X Y)) :
    c • DigitModelSum D η l j X Y ⊞₂ digitModelCurve D η l j (S.indicator fun _ => l.toNNReal) (NodesZeroTwoThree p) X Y (6 : ZMod p) =
      dg D η l j c (S.indicator γp) (pl 1 6 X Y) ⊞₂ dg D η l j c (S.indicator γm) (pl 1 2 X Y) := by
  have hw : MeasurableSet (win η l) := measurableSet_Ioo
  have uA := uniform_carryFreeForm one_ne_zero 6 hE
  have e : pl (-4) 1 Y (pl 1 6 X Y) = pl 1 2 X Y := funext fun ω => by
    simp only [pl, Equiv.apply_symm_apply]
    congr 1
    module
  have uA' := uniform_carryFreeForm (neg_ne_zero.2 (four_ne h)) 1 (unif_swap uA)
  rw [e] at uA'
  have uB := unif_swap uA'
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 uB
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsBoundedBorelProfile p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [isBoundedBorelProfile_windowIndicator η l, IsBoundedBorelProfile.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsBoundedBorelProfile p a → ∀ i, IsBoundedBorelProfile p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, IsBoundedBorelProfile.const 0]
  have prof : ∀ a : ℝ → ℝ≥0, levelDigitProfile η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [levelDigitProfile, add_assoc]
    simp [ω]
  have V : DigitModelSum D η l j X Y = digitSum D (j + 1) ω (pl 1 6 X Y) ⊞₂ digitSum D (j + 1) ω (pl 1 2 X Y) := by
    rw [DigitModelSum, LevelAuxiliaryPoint, digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) (unif_pair_iff.1 hE).1,
      digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) (unif_pair_iff.1 hE).2.1,
      ← digitSum_shear D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, box_comm, box_comm (digitSum D _ ω (pl 1 6 X Y)),
      ← e, digitSum_shear D hω hω (fun _ _ _ => le_rfl) (unif_swap uA) (neg_ne_zero.2 (four_ne h)) 1]
  have p₁ := hb.hp.indicator (hS.diff hw)
  have p₂ := hb.hm.indicator (hS.diff hw)
  have p₃ := hb.hp.indicator (hS.inter hw)
  have p₄ := hb.hm.indicator (hS.inter hw)
  have hc : ∀ i, IsBoundedBorelProfile p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (γ i)) → (∀ i, IsBoundedBorelProfile p (δ i)) → ∀ i, IsBoundedBorelProfile p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [dg, dg, prof, prof]
  simp only [indicator_mul_windowIndicator]
  rw [(two_add D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) uB).1,
    (two_add D (one p₁) (one p₂) (one p₃) (one p₄) uB).1,
    (digitSum_add hω hω c u).2.1, (digitSum_add hω hω c u').2.1, ← smul_box, ← V,
    digitSum_single₂ D j.succ_pos _ u, digitSum_single₂ D j.succ_pos _ u', digitSum_single₂ D j.lt_succ_self _ u,
    digitSum_single₂ D j.lt_succ_self _ u', digitModelCurve, (indicator_mul_windowIndicator _ _).1, (indicator_mul_windowIndicator _ _).2,
    hb.curve_six_eq_band_box_band D (hS.diff hw) (uniform_digit_pair hE j.succ_pos), hb.curve_six_eq_band_box_band D (hS.inter hw) (uniform_digit_pair hE j.lt_succ_self),
    digit_comp_pl _ _ _ _ j.succ_pos, digit_comp_pl _ _ _ _ j.succ_pos, digit_comp_pl _ _ _ _ j.lt_succ_self, digit_comp_pl _ _ _ _ j.lt_succ_self]
  rfl

end AbcFoundations.JetTheory.CutLift
