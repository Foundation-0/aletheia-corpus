import PCurvature.Cusps.Defs

noncomputable section
namespace PCurvatureTheory.Cusp
open Complex Filter Topology
open scoped Real
variable {P : Finset ℂ} {c : Option P} {z u : ℂ} {G V : Type*} [Monoid G] {M : Cochain P G} {γ δ : List (Chart P × Chart P)} {i j : Chart P} {k l : ℤ} {e : ℕ}

def Linked (γ : List (Chart P × Chart P)) : Prop := ∀ p ∈ γ, (p.1.set ∩ p.2.set).Nonempty

def back (γ : List (Chart P × Chart P)) : List (Chart P × Chart P) := (γ.map Prod.swap).reverse

@[simp] theorem length_back : (back γ).length = γ.length := by simp [back]
@[simp] theorem back_back : back (back γ) = γ := by simp [back]
theorem Linked.nil : Linked (P := P) [] := by simp [Linked]
theorem Linked.cons (h : Linked γ) (m : (i.set ∩ j.set).Nonempty) : Linked ((i, j) :: γ) := List.forall_mem_cons.2 ⟨m, h⟩
theorem Linked.append (h : Linked γ) (h' : Linked δ) : Linked (γ ++ δ) := List.forall_mem_append.2 ⟨h, h'⟩

protected theorem Linked.back (h : Linked γ) : Linked (back γ) := fun p m => by
  obtain ⟨q, n, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  exact Set.inter_comm .. ▸ h q n

theorem Linked.mul_back (l : Linked γ) (h : IsCocycle M) : holonomy M γ * holonomy M (back γ) = 1 := by
  induction γ with
  | nil => simp [back]
  | cons p γ ih =>
    obtain ⟨⟨z, a, b⟩, l⟩ := List.forall_mem_cons.1 l
    rw [show back (p :: γ) = back γ ++ [p.swap] by simp [back], holonomy_append, holonomy_cons, mul_assoc, ← mul_assoc (holonomy M γ), ih l]
    simpa using h.inv a b

theorem Linked.back_mul (l : Linked γ) (h : IsCocycle M) : holonomy M (back γ) * holonomy M γ = 1 := by simpa using l.back.mul_back h

@[simps] def Linked.unit (l : Linked γ) (h : IsCocycle M) : Gˣ := ⟨_, _, l.mul_back h, l.back_mul h⟩

theorem norm_holonomy_smul_le [SeminormedAddCommGroup V] [MulAction G V] {Λ : ℝ} (h : NormLE V M Λ) (one : 1 ≤ Λ) {n : ℕ} (l : γ.length ≤ n) (v : V) :
    ‖holonomy M γ • v‖ ≤ Λ ^ n * ‖v‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one l) (norm_nonneg v))
  clear l
  induction γ with
  | nil => simp
  | cons p γ ih => grw [holonomy_cons, mul_smul, h _ _ _, ih, List.length_cons, pow_succ', mul_assoc]

theorem norm_holonomy_le {𝔸 : Type*} [SeminormedRing 𝔸] {M : Cochain P 𝔸} {Λ : ℝ} (h : ∀ i j, ‖M i j‖ ≤ Λ) (h₁ : ‖(1 : 𝔸)‖ ≤ Λ) (one : 1 ≤ Λ) {n : ℕ}
    (l : γ.length < n) : ‖holonomy M γ‖ ≤ Λ ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ one l)
  clear l
  induction γ with
  | nil => simpa
  | cons p γ ih => rw [pow_succ']; exact norm_mul_le_of_le (h ..) ih

def quarter (k : ℤ) : Fin 4 := ⟨(k % 4).toNat, by omega⟩

def side : Option P → ℤ → Chart P
  | none, k => .loop none (quarter (-k))
  | some s, k => .loop (some s) (quarter k)

theorem side_add_four (c : Option P) (k) : side c (k + 4) = side c k := by
  cases c <;> simp [side, quarter]

theorem le_re_exp (h : |u.im / (π / 2) - k| ≤ 2 / 3) : ‖exp u‖ / 2 ≤ (exp u / I ^ (quarter k : ℕ)).re := by
  have e : I ^ (quarter k : ℕ) = exp (k * (π / 2 * I)) := by
    rw [exp_int_mul, exp_pi_div_two_mul_I, I_zpow_eq_zpow_mod, ← zpow_natCast]
    exact congrArg _ (by simp only [quarter]; omega)
  have l : |u.im - k * (π / 2)| ≤ π / 3 := by
    rw [div_sub' Real.pi_div_two_pos.ne', abs_div, abs_of_pos Real.pi_div_two_pos, div_le_iff₀ Real.pi_div_two_pos, mul_comm] at h
    linarith
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) l
  rw [Real.cos_abs, Real.cos_pi_div_three] at this
  rw [e, ← exp_sub, exp_re, norm_exp, div_eq_mul_one_div]
  simpa using mul_le_mul_of_nonneg_left this (Real.exp_pos u.re).le

theorem mem_side (c : Option P) (hu : u ∈ half P) (h : |u.im / (π / 2) - k| ≤ 2 / 3) : cover c u ∈ (side c k).set := fun t => by
  have m := (cover_mem_disc (c := c)).2 hu
  have key {a b : ℂ} {n : ℕ} (h : ‖a‖ / 2 ≤ (a / I ^ n).re) (l : ‖b - a‖ < ‖a‖ / 2) : 0 < (b / I ^ n).re := by
    have := abs_re_le_norm ((b - a) / I ^ n)
    rw [norm_div, norm_pow, norm_I, one_pow, div_one, sub_div, sub_re] at this
    linarith [(abs_le.1 this).1]
  obtain _ | s := c
  · rw [mem_disc_none (radius_pos P), cover_none] at m
    refine key (le_re_exp (u := -u) (k := -k) (by rwa [neg_im, Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm])) ?_
    rw [cover_none, sub_sub_cancel_left, norm_neg]
    linarith [lt_inv_radius t]
  · obtain rfl | ne := eq_or_ne t s
    · rw [side, Chart.loop, Function.update_self]
      exact key (le_re_exp h) (by simp [cover_some])
    · rw [side, Chart.loop, Function.update_of_ne ne]
      refine key (Chart.exists_side (s - t)).choose_spec ?_
      rw [sub_sub_sub_cancel_right]
      exact m.2.trans (radius_lt ne.symm)

theorem side_meet (c : Option P) (h : (k - l).natAbs ≤ 1) : ((side c k).set ∩ (side c l).set).Nonempty := by
  have a : (k : ℝ) ≤ l + 1 := by norm_cast; omega
  have b : (l : ℝ) ≤ k + 1 := by norm_cast; omega
  refine ⟨cover c ⟨Real.log (radius P) - 1, (k + l) / 2 * (π / 2)⟩, ?_, ?_⟩ <;> refine mem_side c (sub_one_lt (Real.log _)) ?_ <;>
    rw [mul_div_cancel_right₀ _ Real.pi_div_two_pos.ne', abs_le] <;> constructor <;> linarith

def windingChain (c : Option P) (k : ℤ) : List (Chart P × Chart P) :=
  if 0 < k then (side c k, side c (k - 1)) :: windingChain c (k - 1) else if k < 0 then (side c k, side c (k + 1)) :: windingChain c (k + 1) else []
termination_by k.natAbs

theorem linked_winding (c : Option P) (k) : Linked (windingChain c k) := by
  fun_induction windingChain c k
  exacts [.cons ‹_› (side_meet c (by omega)), .cons ‹_› (side_meet c (by omega)), .nil]

@[simp] theorem length_winding (c : Option P) (k) : (windingChain c k).length = k.natAbs := by
  fun_induction windingChain c k <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem holonomy_winding (h : IsCocycle M) (c : Option P) (near : (k - l).natAbs ≤ 1) :
    holonomy M (windingChain c k) = M (side c k) (side c l) * holonomy M (windingChain c l) := by
  have key {k l : ℤ} (near : (k - l).natAbs ≤ 1) (lt : l.natAbs < k.natAbs) : windingChain c k = (side c k, side c l) :: windingChain c l := by
    rw [windingChain]
    split_ifs
    exacts [by rw [show k - 1 = l by omega], by rw [show k + 1 = l by omega], by omega]
  obtain rfl | lt | lt : k = l ∨ l.natAbs < k.natAbs ∨ k.natAbs < l.natAbs := by omega
  · rw [h.refl, one_mul]
  · rw [key near lt, holonomy_cons]
  · obtain ⟨z, a, b⟩ := side_meet c near
    rw [key (by omega) lt, holonomy_cons, ← mul_assoc, h.inv a b, one_mul]

def sector (u : ℂ) : ℤ := round (u.im / (π / 2))

theorem sector_lt (u : ℂ) : |u.im / (π / 2) - sector u| < 2 / 3 := (abs_sub_round _).trans_lt (by norm_num)

def word (c : Option P) (i : Chart P) (u : ℂ) : List (Chart P × Chart P) := (i, side c (sector u)) :: windingChain c (sector u)

theorem linked_word (hu : u ∈ half P) (hi : cover c u ∈ i.set) : Linked (word c i u) :=
  (linked_winding c _).cons ⟨_, hi, mem_side c hu (sector_lt u).le⟩

theorem length_word {n : ℕ} (h : |u.im| ≤ n) : (word c i u).length ≤ n + 1 := by
  have a : |u.im / (π / 2)| ≤ n := by
    rw [abs_div, abs_of_pos Real.pi_div_two_pos]
    exact (div_le_self (abs_nonneg _) Real.one_le_pi_div_two).trans h
  have b : |(sector u : ℝ)| < n + 1 := by linarith [sector_lt u, abs_sub_abs_le_abs_sub (sector u : ℝ) (u.im / (π / 2)), abs_sub_comm (sector u : ℝ) (u.im / (π / 2))]
  have := abs_lt.1 (show |sector u| < n + 1 from mod_cast b)
  simp only [word, List.length_cons, length_winding]
  omega

def frame (M : Cochain P G) (c : Option P) (i : Chart P) (u : ℂ) : G := holonomy M (word c i u)

def coframe (M : Cochain P G) (c : Option P) (i : Chart P) (u : ℂ) : G := holonomy M (back (word c i u))

def mono (M : Cochain P G) (c : Option P) : G := holonomy M (windingChain c 4)

theorem eventually_mem (hu : u ∈ half P) (hi : cover c u ∈ i.set) : ∀ᶠ w in 𝓝 u, w ∈ half P ∧ cover c w ∈ i.set :=
  ((isOpen_half P).inter (i.isOpen.preimage (continuous_cover c))).mem_nhds ⟨hu, hi⟩

def unroll [SMul G V] (M : Cochain P G) (c : Option P) (f : Chart P → ℂ → V) (u : ℂ) : V :=
  coframe M c (.at P (cover c u)) u • f (.at P (cover c u)) (cover c u)

section
variable (h : IsCocycle M)
include h

theorem isUnit_mono (c : Option P) : IsUnit (mono M c) := ((linked_winding c 4).unit h).isUnit

theorem mono_pow_eq_one : mono M c ^ e = 1 ↔ holonomy M (Chart.turn c) ^ e = 1 := by
  have w : windingChain c 4 = [(side c 4, side c 3), (side c 3, side c 2), (side c 2, side c 1), (side c 1, side c 0)] := by simp [windingChain]
  obtain _ | s := c
  · rw [mono, w]; rfl
  · rw [show Chart.turn (some s) = back (windingChain (some s) 4) by rw [w]; rfl]
    let g := (linked_winding (some s) 4).unit h
    change g.val ^ e = 1 ↔ g⁻¹.val ^ e = 1
    simp only [← Units.val_pow_eq_pow_val, Units.val_eq_one, inv_pow, inv_eq_one]

theorem frame_add (c : Option P) (i u) : frame M c i (u + 2 * π * I) = frame M c i u * mono M c := by
  have s : sector (u + 2 * π * I) = sector u + 4 := by
    rw [sector, sector, ← round_add_intCast]
    congr 1; simp; field_simp; ring
  have (k : ℤ) : holonomy M (windingChain c (k + 4)) = holonomy M (windingChain c k) * mono M c := by
    have step {k l : ℤ} (near : (k - l).natAbs ≤ 1) (ih : holonomy M (windingChain c (l + 4)) = holonomy M (windingChain c l) * mono M c) :
        holonomy M (windingChain c (k + 4)) = holonomy M (windingChain c k) * mono M c := by
      rw [holonomy_winding h c near, holonomy_winding h c (k := k + 4) (l := l + 4) (by omega), ih, side_add_four, side_add_four, mul_assoc]
    induction k with
    | zero => rw [show windingChain c 0 = [] by simp [windingChain]]; exact (one_mul _).symm
    | succ k ih | pred k ih => exact step (by omega) ih
  simp only [frame, word, s, holonomy_cons, this, side_add_four, mul_assoc (M _ _)]

variable (hu : u ∈ half P) (hi : cover c u ∈ i.set)
include hu hi

theorem frame_mul_coframe : frame M c i u * coframe M c i u = 1 := (linked_word hu hi).mul_back h
theorem coframe_mul_frame : coframe M c i u * frame M c i u = 1 := (linked_word hu hi).back_mul h
theorem isUnit_frame : IsUnit (frame M c i u) := ((linked_word hu hi).unit h).isUnit
theorem isUnit_coframe : IsUnit (coframe M c i u) := ((linked_word hu hi).back.unit h).isUnit

theorem frame_glued (hj : cover c u ∈ j.set) : frame M c i u = M i j * frame M c j u := by
  simp only [frame, word, holonomy_cons, ← mul_assoc, h.trans hi hj (mem_side c hu (sector_lt u).le)]

theorem coframe_glued (hj : cover c u ∈ j.set) : coframe M c i u * M i j = coframe M c j u :=
  left_inv_eq_right_inv (by rw [mul_assoc, ← frame_glued h hu hi hj, coframe_mul_frame h hu hi]) (frame_mul_coframe h hu hj)

theorem coframe_add : mono M c * coframe M c i (u + 2 * π * I) = coframe M c i u :=
  (left_inv_eq_right_inv (coframe_mul_frame h hu hi) (by rw [← mul_assoc, ← frame_add h, frame_mul_coframe h (by simpa) (by simpa)])).symm

theorem eventually_frame : ∀ᶠ w in 𝓝 u, frame M c i w = frame M c i u := by
  filter_upwards [eventually_mem hu hi, (show ContinuousAt (fun w : ℂ => |w.im / (π / 2) - sector u|) u by fun_prop).eventually_le_const (sector_lt u)] with w m l
  have : |(sector w - sector u : ℝ)| < 2 := by
    linarith [sector_lt w, abs_sub_le (sector w : ℝ) (w.im / (π / 2)) (sector u), abs_sub_comm (sector w : ℝ) (w.im / (π / 2))]
  have := abs_lt.1 (show |sector w - sector u| < 2 from mod_cast this)
  simp only [frame, word, holonomy_cons]
  rw [holonomy_winding h c (k := sector w) (l := sector u) (by omega), ← mul_assoc, h.trans m.2 (mem_side c m.1 (sector_lt w).le) (mem_side c m.1 l)]

theorem eventually_coframe : ∀ᶠ w in 𝓝 u, coframe M c i w = coframe M c i u := by
  filter_upwards [eventually_mem hu hi, eventually_frame h hu hi] with w m e
  exact left_inv_eq_right_inv (e ▸ coframe_mul_frame h m.1 m.2) (frame_mul_coframe h hu hi)

variable [MulAction G V] {f : Chart P → ℂ → V} (hf : Glued M f)
include hf

theorem unroll_eq : unroll M c f u = coframe M c i u • f i (cover c u) := by
  have m := Chart.mem_at (cover_notMem c hu)
  rw [unroll, hf m hi, ← mul_smul, coframe_glued h hu m hi]

theorem frame_smul_unroll : frame M c i u • unroll M c f u = f i (cover c u) := by
  rw [unroll_eq h hu hi hf, ← mul_smul, frame_mul_coframe h hu hi, one_smul]

theorem eventually_unroll : unroll M c f =ᶠ[𝓝 u] fun w => coframe M c i u • f i (cover c w) := by
  filter_upwards [eventually_mem hu hi, eventually_coframe h hu hi] with w m e
  rw [unroll_eq h m.1 m.2 hf, e]

omit hi hf in
theorem unroll_add (c : Option P) (f : Chart P → ℂ → V) : mono M c • unroll M c f (u + 2 * π * I) = unroll M c f u := by
  rw [unroll, cover_add, ← mul_smul, coframe_add h hu (Chart.mem_at (cover_notMem c hu)), unroll]

end

theorem mono_pow (h : IsRep e M) (c : Option P) : mono M c ^ e = 1 := (mono_pow_eq_one h.toIsCocycle).2 (h.turn c)

end PCurvatureTheory.Cusp
