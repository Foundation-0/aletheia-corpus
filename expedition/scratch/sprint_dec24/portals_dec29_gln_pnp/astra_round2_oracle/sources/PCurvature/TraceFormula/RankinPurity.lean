import PCurvature.TraceFormula.RankinPowerSums
import PCurvature.TraceFormula.FrobeniusPowers.Main
import PCurvature.TraceFormula.DeterminantalWeights.Main
import Mathlib.Data.Multiset.Fintype
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PCurvatureTheory.Trace.Rankin
open Polynomial Matrix
open Fintype (card)
open scoped PowerSeries
variable {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι] {q : K[X]} {Q : ℕ}

theorem pow_pow_mul {α : K} {n : ℕ} (h : α ^ Q ^ n = α) (m : ℕ) : α ^ Q ^ (n * m) = α := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add_one, pow_add, pow_mul α, ih, h]

theorem frobAt_mul (g : Matrix ι ι K⟦X⟧) {α : K} {n : ℕ} (h : α ^ Q ^ n = α) (m : ℕ) : frobAt q Q g α (n * m) = frobAt q Q g α n ^ m := by
  induction m with
  | zero => simp [frobAt]
  | succ m ih =>
    rw [pow_succ, ← ih, mul_add_one]
    simp only [frobAt, List.range_add, List.map_append, List.prod_append, List.map_map, Function.comp_def, pow_add, pow_mul α, pow_pow_mul h]

variable [IsAlgClosed K]

theorem trace_pow (M : Matrix ι ι K) (m : ℕ) : (M ^ m).trace = powSum M.charpoly.roots m := Powers.trace_pow M m

theorem mem_roots_iff {M : Matrix ι ι K} {a : K} : a ∈ M.charpoly.roots ↔ a ∈ spectrum K M := by
  rw [mem_roots M.charpoly_monic.ne_zero, mem_spectrum_iff_isRoot_charpoly]

theorem inv_mem_roots {M : Matrix ι ι K} (h : M.det ≠ 0) {a : K} : a⁻¹ ∈ M⁻¹.charpoly.roots ↔ a ∈ M.charpoly.roots := by
  obtain ⟨u, rfl⟩ := M.isUnit_iff_isUnit_det.2 h.isUnit
  rw [mem_roots_iff, mem_roots_iff, ← coe_units_inv, spectrum.inv₀_mem_inv_iff]

theorem le_norm_root (j : K →+* ℂ) {M : Matrix ι ι K} {w : ℝ} (hw : 0 < w) (det : ‖j M.det‖ = w ^ card ι)
    (le : ∀ a ∈ M.charpoly.roots, ‖j a‖ ≤ w) {a : K} (ha : a ∈ M.charpoly.roots) : w ≤ ‖j a‖ := by
  have prod (s : Multiset K) (h : ∀ a ∈ s, ‖j a‖ ≤ w) : ‖j s.prod‖ ≤ w ^ s.card := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.forall_mem_cons] at h
      simpa [pow_succ'] using mul_le_mul h.1 (ih h.2) (norm_nonneg _) hw.le
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
  rw [det_eq_prod_roots_charpoly, ← M.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree, hs] at det
  simp only [Multiset.prod_cons, map_mul, norm_mul, Multiset.card_cons, pow_succ'] at det
  have := mul_le_mul_of_nonneg_left (prod s fun b hb => le b (by simp [hs, hb])) (norm_nonneg (j a))
  exact le_of_mul_le_mul_right (det ▸ this) (pow_pos hw _)

variable [IsUltrametricDist K] [CharZero K] [CompleteSpace K] {I : Type*} [Fintype I] {S : I → Sys K ι} {g : I → Matrix ι ι K⟦X⟧} (j : K →+* ℂ)

theorem frobAt_origin (hq : Unital q) (hQ : Q ≠ 0) (g : Matrix ι ι K⟦X⟧) (n : ℕ) : frobAt q Q g 0 n = g.map PowerSeries.constantCoeff ^ n := by
  simp [frobAt, hQ, funext (value_at_zero hq)]

theorem norm_le [Nonempty ι] (hq : ∀ s, (S s).q = q) (h : ∀ s, IsCrystal (S s) Q (g s)) (irred : ∀ s, (S s).Irred) (c : I → K) {w : I → ℝ} {R : ℝ}
    (hw : ∀ s, 0 < w s) (det : ∀ s, ‖j ((g s).map PowerSeries.constantCoeff).det‖ = w s ^ card ι) (hR : 0 < R) (le : ∀ s, ‖j (c s)‖ * w s ≤ R)
    (real : ∀ n > 0, ∀ α ∈ points q (Q ^ n), (j (∑ s, c s ^ n * (frobAt q Q (g s) α n).trace)).im = 0)
    (s : I) {n : ℕ} (hn : 0 < n) {α : K} (hα : α ∈ points q (Q ^ n)) {a : K} (ha : a ∈ (frobAt q Q (g s) α n).charpoly.roots) :
    ‖j (c s)‖ ^ n * ‖j a‖ ≤ R ^ n := by
  classical
  have hQ := (h s).stable.one_lt
  let t n α := j (∑ s, c s ^ n * (frobAt q Q (g s) α n).trace)
  have poles (k : ℕ) [NeZero k] : PolesWithin (Q * R ^ k) fun n => ∑ α ∈ points q (Q ^ n), t n α ^ k := by
    have each (σ : Fin k → I) : PolesWithin (Q * R ^ k) fun n =>
        j ((∏ i, c (σ i)) ^ n * ∑ α ∈ points q (Q ^ n), ∏ i, (frobAt q Q (g (σ i)) α n).trace) := by
      obtain ⟨B, Γ, eq, hB⟩ := exists_poles_tensor (fun i => hq (σ i)) fun i => h (σ i)
      refine ⟨(B.map (((∏ i, c (σ i)) * Q) * ·)).map j, (Γ.map ((∏ i, c (σ i)) * ·)).map j, ?_, fun n hn => ?_⟩
      · simp only [Multiset.forall_mem_map_iff]
        intro β hβ
        obtain ⟨v, u, P, hv, hu, inv, eigen⟩ := hB β hβ
        obtain ⟨m, hm, e⟩ := invariant_weight (fun i => irred (σ i)) hv hu inv
          (fun i e => (pow_pos (hw (σ i)) _).ne (by rw [← det, e, map_zero, norm_zero])) eigen
        replace e := congrArg (‖j ·‖) e
        simp only [map_pow, norm_pow, map_prod, norm_prod, det, Finset.prod_pow, ← pow_mul] at e
        rw [pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hw _).le) (mul_pos Fintype.card_pos hm).ne'] at e
        have : ∏ i, ‖j (c (σ i))‖ * w (σ i) ≤ ∏ _ : Fin k, R := by
          gcongr with i
          exacts [fun i _ => mul_nonneg (norm_nonneg _) (hw (σ i)).le, le (σ i)]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        simp only [map_mul, norm_mul, map_prod, norm_prod, e, map_natCast, Complex.norm_natCast]
        nlinarith [Q.cast_nonneg (α := ℝ)]
      · rw [← map_powSum, ← map_powSum, ← map_sub, ← mul_powSum, ← mul_powSum]
        simp only [eq n hn, powSum]
        congr 1
        ring
    convert PolesWithin.sum .univ each using 1
    ext n
    simp only [Finset.sum_apply, t, ← map_pow, ← map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  let M := (Finset.univ.val.bind fun s => (frobAt q Q (g s) α n).charpoly.roots.map (c s ^ n * ·)).map j
  have hM m : powSum M m = t (n * m) α := by
    simp only [M, t, ← map_powSum, frobAt_mul _ ((mem_points (one_lt_pow₀ hQ hn.ne')).1 hα).1, trace_pow, pow_mul, mul_powSum]
    simp only [powSum, Multiset.map_bind, Multiset.sum_bind, Finset.sum_map_val]
  have key (k : ℕ) (hk : 0 < k) : ‖j (c s ^ n * a)‖ ^ (2 * k) ≤ (Q * R ^ (2 * k)) ^ n := by
    have : NeZero (2 * k) := ⟨by positivity⟩
    refine (poles (2 * k)).norm_pow_le (by positivity) (M := M) hn (fun m hm => ?_)
      (Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨s, Finset.mem_univ s, Multiset.mem_map_of_mem _ ha⟩))
    have re β (hβ : β ∈ points q (Q ^ (n * m))) : (t (n * m) β ^ (2 * k)).re = (t (n * m) β).re ^ (2 * k) := by
      obtain ⟨x, hx⟩ : ∃ x : ℝ, t (n * m) β = x := ⟨_, Complex.ext rfl (real _ (by positivity) β hβ)⟩
      rw [hx]; norm_cast
    rw [hM, Complex.re_sum, Finset.sum_congr rfl re]
    rw [mem_points (one_lt_pow₀ hQ hn.ne')] at hα
    exact Finset.single_le_sum (f := fun β => (t (n * m) β).re ^ (2 * k)) (fun _ _ => (even_two_mul k).pow_nonneg _)
      ((mem_points (one_lt_pow₀ hQ (by positivity))).2 ⟨pow_pow_mul hα.1 m, hα.2⟩)
  by_contra! lt
  obtain ⟨k, big, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ ((one_lt_div (pow_pos hR n)).2 lt) two_ne_zero)).eventually_gt_atTop
    ((Q : ℝ) ^ n)).and (Filter.eventually_gt_atTop 0)).exists
  rw [← pow_mul, div_pow, lt_div_iff₀ (by positivity), pow_right_comm, ← mul_pow] at big
  exact big.not_ge (by simpa using key k hk)

theorem purity (hq : ∀ s, (S s).q = q) (h : ∀ s, IsCrystal (S s) Q (g s)) (irred : ∀ s, (S s).Irred)
    (det : ∀ s, ((g s).map PowerSeries.constantCoeff).det ≠ 0)
    (real : ∀ n > 0, ∀ α ∈ points q (Q ^ n), (j (∑ s, (frobAt q Q (g s) α n).trace * (frobAt q Q (g s) 0 n)⁻¹.trace)).im = 0)
    (s : I) {n : ℕ} (hn : 0 < n) {α : K} (hα : α ∈ points q (Q ^ n)) {a b : K} (ha : a ∈ spectrum K (frobAt q Q (g s) α n))
    (hb : b ∈ spectrum K (frobAt q Q (g s) 0 n)) : ‖j a‖ ≤ ‖j b‖ := by
  classical
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp at ha
  have stable : Stable q Q := hq s ▸ (h s).stable
  have hQ : Q ≠ 0 := (zero_lt_one.trans stable.one_lt).ne'
  let φ s : Matrix ι ι K := (g s).map PowerSeries.constantCoeff
  have origin s n : frobAt q Q (g s) 0 n = φ s ^ n := frobAt_origin stable.toUnital hQ _ _
  let w s := ‖j (φ s).det‖ ^ (card ι : ℝ)⁻¹
  have hw s : 0 < w s := Real.rpow_pos_of_pos (by simpa using det s) _
  have determinantAboveP s : ‖j (φ s).det‖ = w s ^ card ι := (Real.rpow_inv_natCast_pow (norm_nonneg _) Fintype.card_ne_zero).symm
  have pos {s c} (hc : c ∈ (φ s)⁻¹.charpoly.roots) : 0 < ‖j c‖ := by
    have : (φ s)⁻¹.det ≠ 0 := by simpa using det s
    rw [det_eq_prod_roots_charpoly] at this
    simpa using fun e : c = 0 => this (Multiset.prod_eq_zero (e ▸ hc))
  rw [origin, spectrum.map_pow_of_pos _ hn] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  rw [← mem_roots_iff, ← inv_mem_roots (det s)] at hb
  let J := Σ s, (φ s)⁻¹.charpoly.roots
  let i : J := ⟨s, b⁻¹, 0, Multiset.count_pos.2 hb⟩
  have : Nonempty J := ⟨i⟩
  obtain ⟨i₀, top⟩ := Finite.exists_max fun i : J => ‖j i.2‖ * w i.1
  have mem : (i₀.2 : K) ∈ (φ i₀.1)⁻¹.charpoly.roots := Multiset.coe_mem
  have key := @norm_le K ι _ _ _ q Q _ _ _ _ J _ (fun i => S i.1) (fun i => g i.1) j _ (fun i => hq _) (fun i => h _) (fun i => irred _) (fun i => i.2)
    (fun i => w i.1) _ (fun i => hw _) (fun i => determinantAboveP _) (mul_pos (pos mem) (hw _)) top fun n hn α hα => by
      rw [← real n hn α hα, Fintype.sum_sigma]
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [origin, ← Matrix.inv_pow', trace_pow, powSum, ← Multiset.map_univ, Finset.sum_map_val, mul_comm, Finset.sum_mul]
  have one : ‖j i₀.2‖ * w i₀.1 ≤ 1 := by
    have := le_norm_root j (hw i₀.1) (determinantAboveP _) (fun a ha => le_of_mul_le_mul_left (by
      simpa using key i₀ one_pos (α := 0) ((mem_points (by simpa using stable.one_lt)).2 (by simp [hQ, ← coeff_zero_eq_eval_zero, stable.zero]))
        (a := a) (by rwa [origin, pow_one])) (pos mem)) ((inv_mem_roots (a := (i₀.2 : K)⁻¹) (det _)).1 (by rwa [inv_inv]))
    rwa [map_inv₀, norm_inv, ← one_div, le_div_iff₀' (pos mem)] at this
  have le : ‖j b⁻¹‖ ^ n * ‖j a‖ ≤ 1 := (key i hn hα (mem_roots_iff.2 ha)).trans (pow_le_one₀ (mul_pos (pos mem) (hw _)).le one)
  rw [← le_div_iff₀' (pow_pos (pos hb) n)] at le
  simpa using le

end PCurvatureTheory.Trace.Rankin
