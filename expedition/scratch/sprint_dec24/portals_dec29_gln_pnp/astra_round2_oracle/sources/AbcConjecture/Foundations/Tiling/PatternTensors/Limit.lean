module

public import AbcConjecture.Foundations.Tiling.PatternTensors.Left

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors
open Flat (V1)

theorem wd_pos (j : ℕ) : 0 < wd j := Real.sqrt_pos.2 (by positivity)

theorem wd_sq (j : ℕ) : wd j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_wd : Tendsto wd atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def off (j : ℕ) : ℝ := √(wd j)

theorem off_pos (j : ℕ) : 0 < off j := Real.sqrt_pos.2 (wd_pos j)

theorem tendsto_off : Tendsto off atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_wd.sqrt

theorem eventually_off_le (x : ℝ) : ∀ᶠ j in atTop, -off j ≤ x * wd j := by
  have h : Tendsto (fun j => x * off j) atTop (𝓝 0) := by simpa using tendsto_off.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : off j * off j = wd j := Real.mul_self_sqrt (wd_pos j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (off j)]
  exact mul_le_mul_of_nonneg_right hj (off_pos j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def frameAbscissa (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * wd j

def lin (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := wd j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def signedFrameEnd (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : End (Regs (n j)) :=
  generalFrameEnd (n j) (lp (off j)) (ax (frameAbscissa e j ξ)) (-lin n e j ξ - off j / 2 * Real.log (Fintype.card (Regs (n j))))

theorem signedFrameEnd_up (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (signedFrameEnd n e ξ j).up h =
    generalFrameEnd (n j) (lp (off j)) (ax (frameAbscissa e j ξ))
      (-lin n e j ξ + h - off j / 2 * Real.log (Fintype.card (Regs (n j)))) :=
  congrArg (generalFrameEnd (n j) (lp (off j)) (ax (frameAbscissa e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem shrinks_signedFrameEnd : Shrinks atTop (signedFrameEnd n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : E2)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => off j + (∑ r, |ξ r / √(e r)|) * wd j) atTop (𝓝 0) := by
    simpa using tendsto_off.add (tendsto_wd.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => End.rad_nonneg _) (fun j => ?_) hlim
  have : Nonempty (signedFrameEnd n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * wd j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (wd_pos j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (off_pos j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (wd_pos j).le
    rw [frameAbscissa, abs_mul, abs_of_pos (wd_pos j)]
    linarith [off_pos j]

theorem frameAbscissa_mix (j : ℕ) (ξ ξ' : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    ax (frameAbscissa e j ((1 - θ) • ξ + θ • ξ')) = (1 - θ) • ax (frameAbscissa e j ξ) + θ • ax (frameAbscissa e j ξ') := by
  funext r
  ext i
  fin_cases i
  · simp [ax, frameAbscissa]
    ring
  · simp [ax]

theorem lin_mix (j : ℕ) (ξ ξ' : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    lin n e j ((1 - θ) • ξ + θ • ξ') = (1 - θ) * lin n e j ξ + θ * lin n e j ξ' := by
  simp only [lin, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem signedFrameEnd_up_mix (j : ℕ) (ξ ξ' : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (signedFrameEnd n e ((1 - θ) • ξ + θ • ξ') j).up ((1 - θ) * h + θ * h') =
      generalFrameEnd (n j) (lp (off j)) ((1 - θ) • ax (frameAbscissa e j ξ) + θ • ax (frameAbscissa e j ξ'))
        ((1 - θ) * ((signedFrameEnd n e ξ j).up h).w0 + θ * ((signedFrameEnd n e ξ' j).up h').w0) := by
  rw [signedFrameEnd_up, signedFrameEnd_up, signedFrameEnd_up, frameAbscissa_mix, lin_mix]
  congr 1
  simp only [generalFrameEnd]
  ring

def Between (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem between_self (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : Between θ a a a :=
  Tag.ext (by module) (by ring)

theorem convex_of_isRk {𝒰 : Filter ℕ} [𝒰.NeBot] {r : HeightedRankFunction _ _} (hr : IsRk F 𝒰 1 (signedFrameEnd n e) (signedFrameEnd n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' bθ : κ → Tag _} {a a' aθ : ι → Tag _} (hb : ∀ k, Between θ (b k) (b' k) (bθ k))
    (ha : ∀ i, Between θ (a i) (a' i) (aθ i)) :
    (r.N bθ aθ m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr bθ aθ m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have hrow := funext fun k => (congrArg₂ (fun ζ h => (signedFrameEnd n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (bθ k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (signedFrameEnd_up_mix n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (signedFrameEnd n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (aθ i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (signedFrameEnd_up_mix n e j _ _ _ _ θ)
  rw [hrow, hcol]
  exact ex_pencil_generalFrameEnd_convex F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_pos : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_excess (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * wd j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have hroot : Tendsto (fun j => √(1 ^ 2 + (d * wd j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_wd.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div hroot two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * wd j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * wd j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * wd j) ^ 2) = s at hsq
  rw [mul_pow, wd_sq] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_pair_signedFrameEnd (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (pair 1 (signedFrameEnd n e ζ j) (signedFrameEnd n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_excess hn r (ξ r / √(e r) - ζ r / √(e r))
  have hval : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [hval] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_pos he hn, eventually_all.2 fun r => eventually_off_le (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_off_le (ζ r / √(e r))] with j hpos hξ hζ
  have hup : ∀ x : ℝ, (!₂[x, 0] : E2) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have htrap : ∀ r, V1 ![lp (off j), ax (frameAbscissa e j ξ) r, lp (off j) + !₂[0, 1], ax (frameAbscissa e j ζ) r + !₂[0, 1]] =
      (frameAbscissa e j ξ r + frameAbscissa e j ζ r + 2 * off j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * wd j) ^ 2)) / 2 := fun r => by
    rw [lp, ax, ax, hup, hup, frameAbscissa, frameAbscissa, V1_trapezoid (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [signedFrameEnd, signedFrameEnd, ex_pair_generalFrameEnd F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_regs_eq_sum_log hpos]
  simp only [htrap, lin, frameAbscissa, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_frameEnd_rank {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : HeightedRankFunction _ _} (hr : IsRk F 𝒰 1 (signedFrameEnd n e) (signedFrameEnd n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (pencil 1 (fun k => (registerEnd (n j) j (b k).c).up (-(b k).h))
      (fun i => (registerEnd (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have hend : ∀ (ξ : Fin q → ℝ) j h, (signedFrameEnd n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      generalFrameEnd (n j) (lp (off j)) (ax fun i => ξ i * wd j) (-(wd j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        off j / 2 * Real.log (Fintype.card (Regs (n j)))) := fun ξ j h => by
    have hcancel : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [signedFrameEnd_up]
    unfold frameAbscissa lin
    simp only [hcancel]
  simp only [one_mul, Function.comp_apply, Tag.map, hend] at hL
  have hcost : Tendsto (fun j => Real.exp (-(off j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_off.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((eventually_pos he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (Regs (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    ex_generalPencil_left F (n := n j) m (fun k i => (b k).c i * wd j)
      (fun k => -(wd j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * wd j)
      (fun k => -(wd j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (off_pos j)
      (fun k i => mul_nonneg (hb k i) (wd_pos j).le) fun k i => mul_nonneg (ha k i) (wd_pos j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hcost) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end AbcFoundations.Tiling.PatternTensors
