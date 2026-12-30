module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.WittJets.LevelOperators.InitialForms.AssociatedGraded
import AbcConjecture.Foundations.WittJets.LevelOperators.InitialForms.StepFunctionInduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

namespace Lvl
variable (m : Lvl M)
def zg (k : ℕ) : IntGrading M := (m.exists_intGrading two_ne_zero k).choose
def inOp (k : ℕ) (φ : End M) : End M := ((m.zg k).exists_sum fun i => (m.zg k).π i * φ).choose
def inSub (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.zg k).ge i).mapEnd ((m.zg k).π i)
def Conv (φ φ₀ : End M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FiniteLengthSystem.rk (m.inOp k φ - φ₀)) atTop (𝓝 0)
def InitialStepsTendsto (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => ValLat.d1 (m.inSub k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ ψ₀ : End M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem zg_proj_eq_pr_two (m : Lvl M) (k : ℕ) (i : ℤ) : (m.zg k).π i = m.pr 2 k i :=
  (m.exists_intGrading two_ne_zero k).choose_spec.1 i
private theorem zg_ge_eq_up_step (m : Lvl M) (k : ℕ) (i : ℤ) : (m.zg k).ge i = m.up.step (i / 2 ^ k) := by
  simpa [zg] using (m.exists_intGrading two_ne_zero k).choose_spec.2.2.1 i
private theorem zg_lt_le_dn_step (m : Lvl M) (k : ℕ) (i : ℤ) : (m.zg k).lt i ≤ m.dn.step (-(i / 2 ^ k)) := by
  have lt : (m.zg k).lt i = _ := (m.exists_intGrading two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.dn.anti (by simpa using hb.le))
private theorem stab_ge (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.zg k).ge i) :=
  zg_ge_eq_up_step m k i ▸ h _
private theorem stab_π (h : m.KeepsSub S) (k : ℕ) (i : ℤ) : Stab ((m.zg k).π i) S := zg_proj_eq_pr_two m k i ▸ stab_fn h _
private theorem inOp_eq (m : Lvl M) (k : ℕ) (φ : End M) : m.inOp k φ = InitialForms.inOp (m.zg k) φ := rfl
private theorem inSub_eq' (m : Lvl M) (k : ℕ) (S : M.Sub Unit) : m.inSub k S = InitialForms.inSub (m.zg k) S := rfl

theorem inSub_mono (h : S ≤ T) : m.inSub k S ≤ m.inSub k T := InitialForms.inSub_mono (m.zg k) h
theorem length_initialPart (S : M.Sub Unit) : FiniteLengthSystem.lg (m.inSub k S) = FiniteLengthSystem.lg S := InitialForms.length_initialForm (m.zg k) S
theorem inSub_eq (h : m.KeepsSub S) : m.inSub k S = S := InitialForms.inSub_eq (stab_π h k)
theorem inOp_mul (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.inOp k (φ * ψ) = m.inOp k φ * m.inOp k ψ := InitialForms.inOp_mul (stab_ge h k) (stab_ge h' k)
theorem mapEnd_inSub (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.inSub k S).mapEnd (m.inOp k φ) ≤ m.inSub k (S.mapEnd φ) := InitialForms.mapEnd_inSub (stab_ge h k) S

theorem Conv.one : m.Conv 1 1 :=
  ⟨fun _ => Stab.one _, by simp [inOp_eq, InitialForms.inOp_one, FiniteLengthSystem.rk_eq_zero.2 rfl]⟩

private theorem Conv.zero : m.Conv 0 0 :=
  ⟨fun _ => Stab.zero _, by simp [inOp_eq, InitialForms.inOp_zero, FiniteLengthSystem.rk_eq_zero.2 rfl]⟩

theorem Conv.mul (h : m.Conv φ φ₀) (h' : m.Conv ψ ψ₀) : m.Conv (φ * ψ) (φ₀ * ψ₀) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.inOp k φ * m.inOp k ψ - φ₀ * ψ₀ = (m.inOp k φ - φ₀) * m.inOp k ψ + φ₀ * (m.inOp k ψ - ψ₀) := by
    noncomm_ring
  rw [inOp_mul h.1 h'.1, split]
  exact (FiniteLengthSystem.rk_add_le _ _).trans (add_le_add (FiniteLengthSystem.rk_mul_le _ _).1 (FiniteLengthSystem.rk_mul_le _ _).2)

private theorem Conv.add (h : m.Conv φ φ₀) (h' : m.Conv ψ ψ₀) : m.Conv (φ + ψ) (φ₀ + ψ₀) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [inOp_eq, InitialForms.inOp_add, add_sub_add_comm]
  exact FiniteLengthSystem.rk_add_le _ _

private theorem Conv.smul (c : K) (h : m.Conv φ φ₀) : m.Conv (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun k => ?_) h.2⟩
  rw [inOp_eq, InitialForms.inOp_smul, ← smul_sub]
  exact InitialForms.rk_smul_le _ _

private theorem Conv.of_tendsto {a a₀ : ℕ → End M} (h : ∀ n, m.Conv (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FiniteLengthSystem.rk (a n - φ)) atTop (𝓝 0))
    (lim₀ : Tendsto (fun n => FiniteLengthSystem.rk (a₀ n - φ₀)) atTop (𝓝 0)) : m.Conv φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (FiniteLengthSystem.rk_nonneg _), fun ε hε => ?_⟩⟩
  have third : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const third).and (lim₀.eventually_lt_const third)).exists
  filter_upwards [(h n).2.eventually_lt_const third] with k hk
  have small : FiniteLengthSystem.rk (m.inOp k φ - m.inOp k (a n)) ≤ FiniteLengthSystem.rk (a n - φ) := by
    rw [InitialForms.rk_sub_comm, inOp_eq, inOp_eq, ← InitialForms.inOp_sub]
    exact InitialForms.rk_inOp_le (stab_ge (fun b => ((h n).1 b).sub (hφ b)) k)
  linarith [InitialForms.rk_sub_le (m.inOp k φ) (m.inOp k (a n)) φ₀, InitialForms.rk_sub_le (m.inOp k (a n)) (a₀ n) φ₀]

theorem InitialStepsTendsto.of_keeps (h : m.Keeps x) : m.InitialStepsTendsto x x := fun a => by
  simpa only [inSub_eq (h a), ValLat.d1_self] using tendsto_const_nhds

private theorem inSub_le_of_box (h : m.Keeps x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.inSub k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.zg k).ge i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [zg_ge_eq_up_step, ← e]
    exact Fil.inf_le_box_step _ _ _ _
  have keep := stab_π (m.opp.keeps_box h m.opp.keeps_left (a + i / 2 ^ k)) k i
  have dn := ((m.zg k).im_π_le_lt (lt_add_one i)).trans (zg_lt_le_dn_step m k _)
  refine (le_inf ((PP.Sub.mapEnd_mono _ up).trans keep) ((mapEnd_le_im _ _).trans dn)).trans ?_
  refine (Fil.inf_le_box_step _ _ _ _).trans (le_of_eq ?_)
  rw [m.opp.box_cancel h]
  congr 1
  push_cast
  ring

private theorem tendsto_step (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have mesh : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (mesh.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ RkLat.tendsto_val_iInf anti

theorem InitialStepsTendsto.of_box (h : m.Keeps x₀) (law : x.law = x₀.law) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.InitialStepsTendsto x x₀ := by
  intro a
  have lim := ((tendsto_step x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun k => ?_) lim
  have len : val (m.inSub k (x.step a)) = val (x₀.step a) :=
    (length_initialPart _).trans (by rw [← FiniteLengthSystem.val_eq_length, ← Fil.law_Ici, law, Fil.law_Ici])
  have tri := ValLat.d1_triangle (m.inSub k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ValLat.d1_of_le (inSub_le_of_box h e k a), ValLat.d1_comm (x₀.step (a - _)),
    ValLat.d1_of_le (x₀.anti (sub_le_self a (by positivity))), len] at tri
  linarith

section HalfLine
variable (N : Lvl M) (a : ℝ)
private theorem simp_Ici : IsSimp ((Set.Ici a).indicator (1 : ℝ → K)) := .indicator measurableSet_Ici
private theorem simp_Iio : IsSimp ((Set.Iio a).indicator (1 : ℝ → K)) := .indicator measurableSet_Iio

private theorem fn_Ici_idem :
    N.fn ((Set.Ici a).indicator 1) * N.fn ((Set.Ici a).indicator 1) = N.fn ((Set.Ici a).indicator 1) := by
  rw [fn, ← cellCalculus_mul (simp_Ici a) (simp_Ici a), ← Set.inter_indicator_one, Set.inter_self]

private theorem im_one_sub_fn_Ici_le : im (1 - N.fn ((Set.Ici a).indicator 1)) ≤ N.dn.step (-a) := by
  have compl : 1 - N.fn ((Set.Ici a).indicator 1) = N.fn ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', fn, fn, ← cellCalculus_add (simp_Ici a) (simp_Iio a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, cellFunction_one]
  rw [compl, ← N.im_fn_Iic, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, fn, cellCalculus_mul (.indicator measurableSet_Iic) (simp_Iio a)]
  exact im_mul_le _ _

private theorem im_one_sub_fn_Ici (ha : N.up.law {a} = 0) :
    im (1 - N.fn ((Set.Ici a).indicator 1)) = N.dn.step (-a) := by
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ (im_one_sub_fn_Ici_le N a) ?_
  have idem : IsCompl (im _) (im _) := PP.Sub.isCompl_of_idem (fn_Ici_idem N a)
  have add := FiniteLengthSystem.length_add_of_isCompl idem
  rw [im_fn_Ici] at add
  linarith [FiniteLengthSystem.length_add_of_isCompl (N.opp.isCompl ha)]
end HalfLine

private theorem Conv.fn_Ici {N N₀ : Lvl M} (h : N.Keeps m.up) (up : m.InitialStepsTendsto N.up N₀.up) (dn : m.InitialStepsTendsto N.dn N₀.dn)
    {a : ℝ} (ha : N₀.up.law {a} = 0) :
    m.Conv (N.fn ((Set.Ici a).indicator 1)) (N₀.fn ((Set.Ici a).indicator 1)) := by
  have stab := fun b => stab_fn (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨stab, squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun k => ?_) (by simpa using (up a).add (dn (-a)))⟩
  refine (InitialForms.rk_sub_idem_le (fn_Ici_idem N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [im_fn_Ici, ← N.im_fn_Ici]
    exact (ValLat.rel_mono_left (InitialForms.im_inOp_le (stab_ge stab k)) _).trans (InitialForms.rel_le_d1 _ _)
  · rw [im_one_sub_fn_Ici N₀ a ha, inOp_eq, ← InitialForms.inOp_one (m.zg k), ← InitialForms.inOp_sub]
    refine (ValLat.rel_mono_left ?_ _).trans (InitialForms.rel_le_d1 _ _)
    exact (InitialForms.im_inOp_le (stab_ge (fun b => (Stab.one _).sub (stab b)) k)).trans
      (inSub_mono (im_one_sub_fn_Ici_le N a))

theorem Conv.fn {N N₀ : Lvl M} (h : N.Keeps m.up) (up : m.InitialStepsTendsto N.up N₀.up) (dn : m.InitialStepsTendsto N.dn N₀.dn) (f : ℝ → K) :
    m.Conv (N.fn f) (N₀.fn f) := by
  by_cases hf : IsSimp f
  · have closed : InitialForms.Closed fun f : ℝ → K => m.Conv (cfn N.cells f) (cfn N₀.cells f) :=
      { one := by simpa only [cellFunction_one] using Conv.one
        add := fun f g hf hg p q => by simpa only [cellCalculus_add hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [cellCalculus_mul hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [cellCalculus_smul c hf] using p.smul c
        lim := fun f g hf hg p lim => Conv.of_tendsto p (fun b => stab_fn (h b) f)
          (InitialForms.tendsto_rank_cfn_sub_of_eventually_eq _ hf hg lim) (InitialForms.tendsto_rank_cfn_sub_of_eventually_eq _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.law {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.all_real (atoms.dense_compl ℝ) (fun a ha => Conv.fn_Ici h up dn (by simpa using ha)) hf
  · have zero : ∀ n : Lvl M, n.fn f = 0 := fun n => (exists_cellCalculus n.cells).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact Conv.zero

private theorem Conv.tendsto_mapEnd (h : m.Conv φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ValLat.d1 (m.inSub k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ValLat.d1 (L := M.Sub Unit) ((m.inSub k S).mapEnd (m.inOp k φ)) (S₀.mapEnd φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (ValLat.d1_triangle _ ((m.inSub k S).mapEnd φ₀) _).trans (add_le_add ?_ (InitialForms.d1_mapEnd_le _ _ _))
  simpa using FiniteLengthSystem.d1_mapEnd_le (m.inOp k φ) φ₀ (m.inSub k S)

theorem InitialStepsTendsto.unit {u u₀ : (End M)ˣ} (h : m.Conv u.1 u₀.1) (h' : m.Conv u⁻¹.1 u₀⁻¹.1) (hx : m.InitialStepsTendsto x x₀) :
    m.InitialStepsTendsto (ofUnit u • x) (ofUnit u₀ • x₀) := fun a =>
  (h.tendsto_mapEnd (hx a)).congr fun k => by
    rw [ofUnit_step, ofUnit_step, inSub_eq', inSub_eq', inOp_eq,
      InitialForms.mapEnd_inSub_unit (stab_ge h.1 k) (stab_ge h'.1 k)]

theorem shifts_of_conv (h : m.Conv φ φ₀) (hx : m.InitialStepsTendsto x x₀) (hy : m.InitialStepsTendsto y y₀) (s : Shifts φ x y c) :
    Shifts φ₀ x₀ y₀ c := fun a =>
  ValLat.le_of_tendsto_d1 (h.tendsto_mapEnd (hx a)) (hy (a - c))
    (.of_forall fun _ => (mapEnd_inSub h.1 _).trans (inSub_mono (s a)))

theorem near_of_conv (hx : m.InitialStepsTendsto x x₀) (hy : m.InitialStepsTendsto y y₀) (s : Near x y c) : Near x₀ y₀ c :=
  ⟨fun a => ValLat.le_of_tendsto_d1 (hx a) (hy (a - c)) (.of_forall fun _ => inSub_mono (s.1 a)),
    fun a => ValLat.le_of_tendsto_d1 (hy a) (hx (a - c)) (.of_forall fun _ => inSub_mono (s.2 a))⟩
end Lvl

end AbcFoundations.WittJets
