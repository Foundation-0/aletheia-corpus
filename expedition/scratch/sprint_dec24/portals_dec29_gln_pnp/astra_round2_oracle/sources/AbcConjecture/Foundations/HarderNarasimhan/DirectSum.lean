module

public import AbcConjecture.Foundations.HarderNarasimhan.Forms
import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import AbcConjecture.Foundations.HarderNarasimhan.IntegerSteps.IntegerFiltrations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
theorem IsFil.of_bounded {L : Type*} [RkLat L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsFil f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := Fil.integrableOn_of_range anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_directSumSub (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (directSumSub A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FiniteLengthSystem.mem_iInf_of_finite.trans (forall_congr' fun j => PP.Sub.mem_comap_selection_iff (f := fun _ : Unit => j))
theorem length_directSumSub (A : J → M.Sub Unit) : FiniteLengthSystem.lg (directSumSub A) = ∑ j, FiniteLengthSystem.lg (A j) := by
  have e : directSumSub A = (PP.Sub.pi A).comap (sel K (Equiv.uniqueProd J Unit)) := PP.Sub.ext fun x => by
    rw [mem_directSumSub, PP.Sub.mem_comap_selection_iff, PP.Sub.mem_pi]
    rfl
  rw [e, FiniteLengthSystem.length_comap_equiv, FiniteLengthSystem.length_pi₂]
theorem directSumSub_inf (A B : J → M.Sub Unit) : directSumSub A ⊓ directSumSub B = directSumSub fun j => A j ⊓ B j := PP.Sub.ext fun x =>
  ((and_congr (mem_directSumSub A x) (mem_directSumSub B x)).trans forall_and.symm).trans (mem_directSumSub (fun j => A j ⊓ B j) x).symm
theorem directSumSub_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : directSumSub A ≤ directSumSub B :=
  fun x hx => (mem_directSumSub B x).2 fun j => h j ((mem_directSumSub A x).1 hx j)
theorem directSumSub_top : directSumSub (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (mem_directSumSub _ x).2 fun _ => trivial
theorem directSumSub_bot : directSumSub (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((mem_directSumSub _ x).1 hx j) ()
theorem isFiltration_directSum (x : J → M.F) : IsFil fun a => directSumSub fun j => (x j).step a :=
  Fil.isFil_of_short (f := directSumSub) (fun _ _ => directSumSub_mono) directSumSub_top directSumSub_bot
    (fun U V _ => by simp only [FiniteLengthSystem.val_eq_length, length_directSumSub, Finset.sum_sub_distrib, le_refl]) x
def directSumFiltration (x : J → M.F) : Fil (M.Sub J) := (isFiltration_directSum x).fil
private theorem directSumFiltration_step (x : J → M.F) (a : ℝ) : (directSumFiltration x).step a = directSumSub fun j => (x j).step a := rfl
private theorem law2_directSumFiltration (x y : J → M.F) : Fil.law2 (directSumFiltration x) (directSumFiltration y) = ∑ j, Fil.law2 (x j) (y j) :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [directSumFiltration_step, directSumFiltration_step, directSumSub_inf, FiniteLengthSystem.val_eq_length, length_directSumSub, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => Fil.jointLaw_Ici_prod_Ici (x j) (y j) a b
private theorem mean_directSumFiltration (x : J → M.F) : (directSumFiltration x).mean = ∑ j, (x j).mean := by
  simp only [fun j => Fil.mean_eq_fst (x j) (x j), Fil.mean_eq_fst (directSumFiltration x) (directSumFiltration x), law2_directSumFiltration]
  exact integral_finsetSum_measure fun j _ => Fil.integrable_fst _ _
theorem inner_directSumFiltration (x y : J → M.F) : ip (directSumFiltration x) (directSumFiltration y) = ∑ j, ip (x j) (y j) := by
  simp only [Fil.ip_eq_integral_law2, law2_directSumFiltration]
  exact integral_finsetSum_measure fun j _ => Fil.integrable_fst_mul_snd _ _
theorem directSumFiltration_box (x y : J → M.F) : directSumFiltration x ⊞₂ directSumFiltration y = directSumFiltration fun j => x j ⊞₂ y j := by
  refine Fil.box_eq_of_levels (fun a b => ?_) ?_
  · rw [directSumFiltration_step, directSumFiltration_step, directSumSub_inf]
    exact directSumSub_mono fun j => Fil.inf_le_box_step _ _ a b
  · simp only [mean_directSumFiltration, Fil.mean_box, Finset.sum_add_distrib, le_refl]
theorem directSumFiltration_smul (c : ℝ≥0) (x : J → M.F) : c • directSumFiltration x = directSumFiltration fun j => c • x j := by
  refine Fil.ext (funext fun a => ?_)
  simp only [directSumFiltration_step, Fil.smul_def, Fil.scale_step, Fil.const_step]
  split_ifs
  exacts [directSumSub_top.symm, directSumSub_bot.symm, rfl]
end

private theorem IsIntegerLabel.range {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) : z.Within R := IntegerSteps.IntStep.within h.1 h.2.1 h.2.2
private theorem intLab_of_range {z : M.F} {R : ℕ} (h : IntegerSteps.IntStep z) {r : ℝ} (hr : z.Within r) (le : r ≤ R) :
    IsIntegerLabel z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem intPart_step (R : ℕ) (z : M.F) (a : ℝ) : (intPart R z).step a = (z.clip R).step (⌈a⌉ : ℤ) := by
  simp only [intPart, Fil.round_step, sub_zero, div_one, one_mul, zero_add]
theorem intLab_intPart (R : ℕ) (z : M.F) : IsIntegerLabel (intPart R z) R := by
  have range := Fil.within_clip_self z R
  refine ⟨fun a => by rw [intPart_step, intPart_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [intPart_step]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem IsIntegerLabel.intPart {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) : intPart R z = z :=
  Fil.ext (funext fun a => by rw [intPart_step, Fil.Within.clip_eq_self (R := R) h.range, ← h.1 a])
theorem IsIntegerLabel.mono {z : M.F} {R R' : ℕ} (h : IsIntegerLabel z R) (hR : R ≤ R') : IsIntegerLabel z R' :=
  intLab_of_range h.1 h.range (Nat.cast_le.2 hR)
theorem IsIntegerLabel.zero : IsIntegerLabel (0 : M.F) 0 :=
  ⟨IntegerSteps.IntStep.zero, Fil.const_step_of_le (by simp), Fil.const_step_of_lt (by simp)⟩
theorem IsIntegerLabel.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerLabel z R) (h' : IsIntegerLabel z' R') : IsIntegerLabel (z ⊞₂ z') (R + R') :=
  intLab_of_range (IntegerSteps.IntStep.box h.1 h'.1) (IntegerSteps.within_box h.range h'.range) (Nat.cast_add R R').ge
theorem IsIntegerLabel.box_step {z z' : M.F} {R R' : ℕ} (h : IsIntegerLabel z R) (h' : IsIntegerLabel z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [IntegerSteps.IntStep.box_step h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerLabel.smul {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) (n : ℕ) : IsIntegerLabel ((n : ℝ≥0) • z) (n * R) :=
  intLab_of_range (IntegerSteps.IntStep.smul h.1 n) (h.range.smul n) (by simp)
theorem IsIntegerLabel.addConst {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) (q : ℤ) : IsIntegerLabel (z.addConst q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨IntegerSteps.IntStep.addConst h.1 q, h.range.low _ ?_, h.range.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem IsIntegerLabel.mean_eq {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) :
    z.mean + R * M.mass = ∑ i ∈ Finset.range (2 * R), FiniteLengthSystem.lg (z.step (R - i)) :=
  IntegerSteps.IntStep.mean_eq h.1 h.range
theorem IsIntegerLabel.nrm_sq {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) :
    nrm z ^ 2 = R ^ 2 * M.mass + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteLengthSystem.lg (z.step (R - i)) :=
  IntegerSteps.IntStep.nrm_sq h.1 h.range
theorem IsIntegerLabel.inner_indicator_add_eq_sum_length {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) (S : M.Sub Unit) :
    ip (Fil.ind S) z + R * FiniteLengthSystem.lg S = ∑ i ∈ Finset.range (2 * R), FiniteLengthSystem.lg (M := M) (S ⊓ z.step (R - i)) :=
  IntegerSteps.IntStep.inner_indicator_add_eq_sum_val h.1 h.range S

end HarderNarasimhan
end AbcFoundations
