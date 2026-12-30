import PCurvature.RiemannHilbert.PuiseuxExpansion
import PCurvature.Cusps.LogarithmicCover
import Mathlib.Analysis.Complex.RemovableSingularity

namespace PCurvatureTheory.Riemann
open Filter Topology Matrix Complex Cusp
open scoped Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ℂ} {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)}
  {Y : Chart P → ℂ → Matrix ι ι ℂ} {f : Chart P → ℂ → ι → ℂ} {e k : ℕ} {v z : ℂ} {i : Chart P} {c : Option P}

theorem solvesAt (h : S.Frames M Y) (hz : z ∈ i.set) : S.q.eval z ≠ 0 ∧ IsUnit (Y i z) ∧ S.SolvesAt (Y i) z :=
  ⟨(h.regular z (Chart.notMem hz)).ne_zero, h.unit i z hz, fun a b => by simpa using h.deriv i z hz a b⟩

omit [DecidableEq ι] in
theorem exists_size (M : Cochain P (Matrix ι ι ℂ)) : ∃ n, 0 < n ∧ ∀ i j a b, ‖M i j a b‖ ≤ 2 ^ n :=
  ((eventually_gt_atTop 0).and (by
    simpa only [eventually_all] using fun i j a b => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖M i j a b‖)).exists

theorem cover_mul_log (hv : v ≠ 0) : cover c (e * log v) = point c (v ^ e) := by rw [cover, exp_nat_mul, exp_log hv]

theorem eventually_half (P : Finset ℂ) (he : 0 < e) : ∀ᶠ v in 𝓝[≠] 0, v ≠ 0 ∧ e * log v ∈ half P := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_pow e).norm.tendsto' (0 : ℂ) 0 (by simp [he.ne'])).eventually_lt_const (radius_pos P))]
    with v (hv : v ≠ 0) lt
  rw [← cover_mem_disc (c := none), cover_mul_log hv]
  simpa [disc, hv] using lt

theorem unroll_log (hM : IsRep e M) (hf : Glued M f) (hv : v ≠ 0) (hu : e * log v ∈ half P) (hi : cover c (e * log v) ∈ i.set) :
    ∀ᶠ w in 𝓝 v, unroll M c f (e * log w) = coframe M c i (e * log v) • f i (point c (w ^ e)) := by
  have turns (n : ℕ) (u) (hu : u ∈ half P) : mono M c ^ n • unroll M c f (u + n * (2 * π * I)) = unroll M c f u := by
    induction n with
    | zero => simp
    | succ n h => rwa [pow_succ, mul_smul, Nat.cast_succ, add_one_mul, ← add_assoc, unroll_add hM.1 (by simpa [half] using hu)]
  have per {x : ℂ} (hx : e * x ∈ half P) : Function.Periodic (fun n : ℤ => unroll M c f (e * (x + n * (2 * π * I)))) 1 := fun n => by
    simpa [mono_pow hM, mul_add, add_mul, add_assoc] using turns e (e * (x + n * (2 * π * I))) (by simpa [half] using hx)
  have lim : Tendsto (fun w => e * (log v + log (w / v))) (𝓝 v) (𝓝 (e * log v)) := by
    simpa [hv] using ((((continuousAt_id (x := v)).div_const v).clog (by simp [hv])).tendsto.const_add (log v)).const_mul (e : ℂ)
  filter_upwards [lim.eventually (eventually_unroll hM.1 hu hi hf), eventually_ne_nhds hv, lim.eventually_mem ((isOpen_half P).mem_nhds hu)] with w h hw hx
  have same : exp (log v + log (w / v)) = w := by rw [exp_add, exp_log hv, exp_log (div_ne_zero hw hv), mul_div_cancel₀ _ hv]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((exp_log hw).trans same.symm)
  rw [cover, exp_nat_mul, same] at h
  simpa [← hn, h] using (per hx).int_mul_eq n

theorem analyticAt_unroll (hM : IsRep e M) (he : 0 < e) (hf : IsSection M f) (le : AtMost f (pole P · ^ k)) (c : Option P) :
    AnalyticAt ℂ (fun v => v ^ (e * k + 1) • unroll M c f (e * log v)) 0 := by
  refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ((eventually_half P he).mono fun v ⟨hv, hu⟩ => ?_) ?_
  · have hi := Chart.mem_at (cover_notMem c hu)
    refine (differentiableAt_pow (𝕜 := ℂ) _).smul (.congr_of_eventuallyEq ?_ (unroll_log hM hf.1 hv hu hi))
    generalize Chart.at P _ = i at hi
    rw [cover_mul_log hv] at hi
    exact ((mulVecLin (coframe M c i (e * log v))).toContinuousLinearMap.differentiableAt.comp v
      ((((hf.2 i).differentiableAt (Chart.mem_nhds hi)).comp (v ^ e) (differentiableAt_point c (pow_ne_zero e hv))).comp (f := (· ^ e)) v (differentiableAt_pow e)) :)
  · obtain ⟨n, -, size⟩ := exists_size M
    obtain ⟨Λ, one, hΛ⟩ : ∃ Λ, 1 ≤ Λ ∧ NormLE (ι → ℂ) M Λ := ⟨_, le_max_left .., (NormLE.of_entries size (by positivity)).mono (le_max_right ..)⟩
    obtain ⟨C, -, hC⟩ := exists_pole_le P
    rw [continuousAt_iff_punctured_nhds, zero_pow (by omega), zero_smul]
    refine squeeze_zero_norm' ((eventually_half P he).mono fun v ⟨hv, hu⟩ => ?_)
      (((continuous_norm.const_mul (Λ ^ (e * 4 + 1) * C ^ k)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    have im : |(e * log v).im| ≤ (e * 4 : ℕ) := by
      simpa [log_im, he] using (abs_arg_le_pi v).trans Real.pi_le_four
    have := (pole_pos P (cover c (e * log v))).le
    grw [norm_smul, unroll, coframe, norm_holonomy_smul_le hΛ one (length_back.trans_le (length_word im)),
      show ‖f _ _‖ ≤ pole P _ ^ k from le _ _ (Chart.mem_at (cover_notMem c hu)), hC c _ (cover_mem_disc.2 hu)]
    rw [cover_mul_log hv, coord_point, norm_pow, norm_pow, mul_pow, inv_pow, pow_succ, pow_mul]
    exact le_of_eq (by field_simp)

theorem unrolls_point (h : S.Frames M Y) (hM : IsRep e M) (he : 0 < e) (le : ∀ a, AtMost (fun i z => (Y i z a : ι → ℂ)) (pole P · ^ k))
    (c : Option P) : Unrolls S (point c) := by
  have sec (a) : IsSection M fun i z => (Y i z a : ι → ℂ) :=
    ⟨h.glued a, fun i z hz => differentiableWithinAt_pi.2 fun b => (h.deriv i z hz a b).differentiableAt.differentiableWithinAt⟩
  refine ⟨e, he.ne', e * k + 1, fun v => of fun a => v ^ (e * k + 1) • unroll M c (fun i z => (Y i z a : ι → ℂ)) (e * log v),
    fun a => analyticAt_pi_iff.1 (analyticAt_unroll hM he (sec a) (le a) c), ((eventually_half P he).mono fun v ⟨hv, hu⟩ => ?_).frequently⟩
  obtain ⟨i, hi⟩ : ∃ i : Chart P, cover c (e * log v) ∈ i.set := ⟨_, Chart.mem_at (cover_notMem c hu)⟩
  refine ⟨_, solvesAt (h.conj fun _ => (isUnit_coframe hM.1 hu hi).unit) (cover_mul_log (c := c) hv ▸ hi), ?_⟩
  filter_upwards [eventually_all.2 fun a => unroll_log hM (h.glued a) hv hu hi] with w near
  ext a b
  simp only [of_apply, near, Pi.smul_apply, Matrix.smul_apply, smul_eq_mulVec, ← vecMul_transpose]
  rfl

theorem _root_.PCurvatureTheory.Sys.Frames.tame (h : S.Frames M Y) (hM : IsRep e M) (he : 0 < e)
    (le : ∀ a, AtMost (fun i z => (Y i z a : ι → ℂ)) (pole P · ^ k)) : S.Tame := by
  refine tame_of_unrolls (fun s => ?_) (unrolls_point h hM he le none)
  by_cases hs : s ∈ P
  · exact (funext (add_comm s) : point (some (⟨s, hs⟩ : P)) = _) ▸ unrolls_point h hM he le (some ⟨s, hs⟩)
  have hi := Chart.mem_nhds (Chart.mem_at hs)
  have near := ((continuous_add_const s).tendsto' 0 s (zero_add s)).eventually_mem hi
  refine ⟨1, one_ne_zero, 0, fun v => Y (.at P s) (v + s), fun a b => analyticAt_iff_eventually_differentiableAt.2
    (near.mono fun v hv => ((h.deriv _ _ hv a b).comp_add_const v s).differentiableAt), ((near.filter_mono nhdsWithin_le_nhds).mono fun v hv => ?_).frequently⟩
  exact ⟨Y (.at P s), solvesAt h (by simpa using hv), by simp⟩

end PCurvatureTheory.Riemann
