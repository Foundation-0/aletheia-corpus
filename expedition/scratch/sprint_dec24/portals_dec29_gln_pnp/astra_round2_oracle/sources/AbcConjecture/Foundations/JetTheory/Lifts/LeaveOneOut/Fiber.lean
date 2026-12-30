module

public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Defs
public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Mesh

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LeaveOne
open HCone

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem pt_ne_zero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem bundle_degree_nonneg (𝔟 : HarderNarasimhan.Subbundle₂ M) (h : 𝔟.FinDeg) : 0 ≤ 𝔟.dg := by
  refine le_ciSup_of_le h 0 ?_
  have top : FiniteLengthSystem.lg (⊤ : M.Sub (Fin 0)) = 0 := by simp [FiniteLengthSystem.length_top_eq]
  have := FiniteLengthSystem.length_strictMono.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem curve_degree_nonneg (c : HarderNarasimhan.Curve M) : 0 ≤ c.dg := integral_nonneg fun a => bundle_degree_nonneg _ (c.deg a)

theorem intLab_zero : HarderNarasimhan.IsIntegerLabel (0 : M.F) 0 := by
  refine ⟨fun a => ?_, Fil.const_step_of_le (by norm_num), Fil.const_step_of_lt (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [Fil.zero_step, h₀]

variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem h_spec (D : HarderNarasimhan.Data M k) : D.Deg (D.h hM) = (D.h hM).genericProduct (D.h hM) ∧ ∀ p ≠ 0,
    HarderNarasimhan.IsIntegerLabel ((D.h hM).fib p) D.RR ∧ ((D.h hM).fib p).mean = ∑ v, (D.z v).mean ∧
      nrm ((D.h hM).fib p) ^ 2 = (D.h hM).genericProduct (D.h hM) :=
  ⟨D.degree_harderNarasimhan, fun _ hp => ⟨D.intLab_fib hp, D.mean_fib hp, (D.hn.genericProduct_self hp).symm⟩⟩

abbrev cur : HarderNarasimhan.Curve M := (indData c hc U).h hM

theorem hnCurve_fib_mean (s : K) : ((cur hM hc U).fib (s, 1)).mean = ∑ v, val (U v) := by
  refine (((h_spec hM (indData c hc U)).2 _ (pt_ne_zero s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => Fil.mean_ind (U v)

theorem hnCurve_fib_norm_sq (s : K) : nrm ((cur hM hc U).fib (s, 1)) ^ 2 = (cur hM hc U).genericProduct (cur hM hc U) :=
  ((h_spec hM (indData c hc U)).2 _ (pt_ne_zero s)).2.2

theorem hnCurve_fib_step_zero (s : K) : ((cur hM hc U).fib (s, 1)).step 0 = ⊤ := by
  let D₀ : HarderNarasimhan.Data M k := { indData c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => intLab_zero }
  have top : ((D₀.h hM).fib (s, 1)).step (-(D₀.RR : ℝ)) = ⊤ :=
    ((h_spec hM D₀).2 _ (pt_ne_zero s)).1.2.1
  have RR : D₀.RR = 0 := Finset.sum_const_zero
  rw [RR, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine HarderNarasimhan.Subbundle₂.fib_mono (HarderNarasimhan.hnCurve_step_mono D₀ (indData c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (Fil.ind (U v)).step a
  rw [Fil.zero_step, Fil.ind_step]
  split_ifs <;> simp

theorem hnCurve_fib_step_of_lt (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((cur hM hc U).fib (s, 1)).step a = ⊥ := by
  have lab : HarderNarasimhan.IsIntegerLabel ((cur hM hc U).fib (s, 1)) (indData c hc U).RR :=
    ((h_spec hM (indData c hc U)).2 _ (pt_ne_zero s)).1
  have RR : (indData c hc U).RR = k := by simp [HarderNarasimhan.Data.RR, indData]
  rw [RR] at lab
  rw [lab.1, eq_bot_iff, ← lab.2.2]
  refine Fil.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem hnCurve_norm_sq_add_degree_le (s : K) : nrm ((cur hM hc U).fib (s, 1)) ^ 2 + (cur hM hc U).dg ≤
    ∑ v, ip (Fil.ind (U v)) ((cur hM hc U).fib (c v, 1)) := by
  have deg : (indData c hc U).Deg (cur hM hc U) = (cur hM hc U).genericProduct (cur hM hc U) :=
    (h_spec hM (indData c hc U)).1
  rw [hnCurve_fib_norm_sq, ← deg, HarderNarasimhan.Data.Deg, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [indData, nodeMat_coe] using
    (HarderNarasimhan.conInt_bounds (nodeMat_det (c v)) (cur hM hc U) (Fil.ind (U v)) 1 (intLab_ind (U v))).2

theorem dist_hnCurve_update_bot_le_one (v : Fin k) (s : K) :
    dist ((cur hM hc U).fib (s, 1)) ((cur hM hc (Function.update U v ⊥)).fib (s, 1)) ≤ 1 := by
  refine (HarderNarasimhan.dist_harderNarasimhan_fiber_le (indData c hc U) (indData c hc (Function.update U v ⊥)) rfl _ (pt_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [indData, Function.update_of_ne hw]) (by simp)]
  simpa [indData, Fil.ind_bot, nrm] using nrm_ind_le (L := M.Sub Unit) hM (U v)

theorem hnCurve_update_bot {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (cur hM hc (Function.update U v ⊥)).fib (s, 1) =
      (cur hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fib (s, 1) := by
  have := HarderNarasimhan.hnCurve_fiber_congr (indData _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (indData c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [indData]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [indData, Fil.ind_bot]

theorem dist_hnCurve_fib_le_two {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((cur hM hc U).fib (s, 1)) ((cur hM hc' U').fib (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_hnCurve_update_bot_le_one hM hc U v s
  have h₂ := dist_hnCurve_update_bot_le_one hM hc' U' v s
  have ec : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have eU : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [hnCurve_update_bot] at h₁ h₂
  simp only [ec, eU] at h₂
  linarith [dist_triangle_right ((cur hM hc U).fib (s, 1)) ((cur hM hc' U').fib (s, 1))
    ((cur hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fib (s, 1))]

end AbcFoundations.JetTheory.LeaveOne
