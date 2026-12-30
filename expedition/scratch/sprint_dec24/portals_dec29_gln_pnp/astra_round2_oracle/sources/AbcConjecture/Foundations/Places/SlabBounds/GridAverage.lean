module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.ChainJoin

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.SlabBounds
open Closed Purity

theorem antitone_step {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_of_increments {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have int' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub int') fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) int', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have bottom := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top bottom
  linarith

theorem integral_sub_le_of_increments {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_of_increments mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_step hm).intervalIntegrable,
    integral_step hc' hc (antitone_step hm), intervalIntegral.integral_div]
  linarith

variable {T : Closed} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def cutVol (n : T.Sub ι) (t : ℝ) : ℝ := T.toNormSys.vol (n ⊓ T.pw (-t) (T.o.pow ι))

private theorem cut_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.pw t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (uniformizerPow_mem_L t (T.o_mem ι))

private theorem monotone_cutVol (hn : n ∈ T.L ι) : Monotone (cutVol n) := fun _ _ h =>
  vol_mono (cut_mem hn _) (cut_mem hn _) (inf_le_inf_left n (uniformizerPow_anti (neg_le_neg h) o_mem_C))

private theorem ell_le_cutVol_sub (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.pw (-t) S ≤ n) (hφ : 0 ≤ φ) : T.ell S φ ≤ cutVol n t - cutVol n (t - φ) := by
  have low : T.pw (-(t - φ)) (T.o.pow ι) ≤ T.pw (-t) (T.o.pow ι) := uniformizerPow_anti (by linarith) o_mem_C
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone_cutVol hn (sub_le_self t hφ))) ?_
  rw [cutVol, cutVol, ← rel_eq_ofReal_vol (cut_mem hn _) (cut_mem hn _) (inf_le_inf_left n low),
    ← rel_uniformizerPow_eq_rel (-t) hS (piPow_o_mem_closed φ), uniformizerPow_uniformizerPow_integers, show -t + φ = -(t - φ) by ring]
  refine (T.rel_mono_left (le_inf le ((uniformizerPow_le_uniformizerPow_iff _ hS o_mem_C).2 ho)) _).trans_eq (T.rel_congr ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_cutVol (hn : n ∈ T.L ι) :
    Tendsto (fun t => cutVol n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := uniformizerPow_mem_L t (T.o_mem ι)
    rw [Function.comp_apply, ← T.rel_inf, inf_comm, rel_eq_ofReal_vol ht (cut_mem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (vol_mono ht (cut_mem hn t) inf_le_right)), vol_uniformizerPow t (T.o_mem ι),
      NormSys.vol_o, cutVol, neg_neg]
    ring

theorem integral_ell_sub_le (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.pw (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.ell (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.ell (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toNormSys.vol n :=
  integral_sub_le_of_increments (monotone_cutVol hn) (fun _ => vol_mono hn (cut_mem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_cutVol hn) (fun x _ h => ell_mono (ho x) (anti h) hφ.le)
    (fun b => ell_le_cutVol_sub hn (hA b) (ho b) (le b) hφ.le) int

end AbcFoundations.SlabBounds
