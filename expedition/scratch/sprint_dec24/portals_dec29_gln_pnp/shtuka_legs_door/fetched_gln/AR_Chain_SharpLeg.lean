import GaussianModel.AllRanks.Chain.Stabilizer
import GaussianModel.AllRanks.Chain.Discrete

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n : ℕ} (c : Chain n) {s a b : ℝ} {x : Fin n → 𝔸} {p d : ℕ}

variable (n) in
def zeroAtom (M : ℕ) : Set (Fin n → 𝔸) := {x | real x = 0 ∧ finite x ∈ lattice (Fin n) M ∨ finite x = 0}

def time (M : ℕ) (s : ℝ) : ℝ := limUnder atBot fun a => c.upto a (origin n) + (c.fwd.green a s).real (zeroAtom n M)

structure Timed (M : ℕ) : Prop where
  mono : StrictMonoOn (c.time M) {s | c.Atomic s}
  continuousAt {s : ℝ} : c.Atomic s → ContinuousAt (c.time M) s
  tendsto : Tendsto (fun a => c.time M a - c.upto a (origin n)) atBot (𝓝 0)

variable {c}

theorem Atomic.lineless (h : c.Atomic s) : IsClosedWithoutLine (c.fwd.stab s) := ⟨c.isClosed_stab s, fun a => h (.inl a)⟩

theorem Atomic.eventually (h : c.Atomic s) : ∀ᶠ a in 𝓝 s, c.Atomic a := have ⟨_, g, h⟩ := h.exists_gt; (eventually_le_nhds g).mono fun _ => h.mono

namespace Radii.BeginsSharp

variable (h : c.fwd.BeginsSharp)
include h

theorem spec (A : c.Atomic s) :
    (∀ a, ∀ᵐ x ∂c.fwd.green a s, x ∈ c.fwd.stab s) ∧ ∃ p : ℕ, p.Prime ∧ c.fwd.scale p s ≤ s ∧ ∀ d : ℕ, ¬p ∣ d → c.fwd.scale d s = s :=
  (h s).resolve_left fun a => A (.inr a)

theorem ae_mem (A : c.Atomic s) (a) : ∀ᵐ x ∂c.fwd.green a s, x ∈ c.fwd.stab s := (h.spec A).1 a

theorem box_ne_zero (A : c.Atomic b) (l : a < b) {q : ℚ} (z : q ≠ 0) : c.fwd.green a b (box 0 q) ≠ 0 :=
  A.lineless.measure_ne_zero (h.ae_mem A a) (fun _ => c.fwd.pos l) z

theorem scale_of_ne (A : c.Atomic s) (pp : p.Prime) (e : c.fwd.scale p s ≠ s) : c.fwd.scale p s < s ∧ ∀ l : ℕ, l.Prime → l ≠ p → c.fwd.scale l s = s := by
  obtain ⟨q, qq, le, f⟩ := (h.spec A).2
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qq pp).1 (not_not.1 (mt (f p) e))
  exact ⟨le.lt_of_ne e, fun l ll z => f l (mt (Nat.prime_dvd_prime_iff_eq qq ll).1 z.symm)⟩

theorem eq_of_scale_ne {l : ℕ} (B : c.Atomic b) (le : a ≤ b) (pp : p.Prime) (ll : l.Prime) (e : c.fwd.scale p a ≠ a) (f : c.fwd.scale l b ≠ b) : p = l := by
  by_contra no
  obtain ⟨s, g, S, f'⟩ := (B.eventually.and ((isOpen_ne_fun (c.fwd.scale l).continuous continuous_id).mem_nhds f)).exists_gt
  have z : (p : ℚ) ≠ 0 := mod_cast pp.ne_zero
  have fb := (h.scale_of_ne B ll f).2 p pp no
  have lt := (h.scale_of_ne (B.mono le) pp e).1
  have : c.fwd.green (c.fwd.scale p a) (c.fwd.scale p b) (box 0 p) ≤ c.fwd.green a b (box 0 p) := by
    rw [← c.fwd.map_smul z, Measure.map_apply (continuous_const_smul _).measurable (isCompact_box ..).measurableSet]
    refine measure_mono_ae ((h.ae_mem B a).mono fun x m (i : (p : ℚ) • x ∈ box 0 p) => ?_)
    have i : x ∈ box 0 1 := by simpa only [mem_box_zero, _root_.map_smul, smul_eq_zero_iff_right z, smul_mem_lattice_iff z, inv_mul_cancel₀ z] using i
    exact ⟨i.1, mul_one (p : ℚ) ▸ mem_lattice_of_map pp.ne_zero (h.box_ne_zero S g one_ne_zero)
      (by rw [c.fwd.map_smul z, fb, (h.scale_of_ne S ll f').2 p pp no]) (m b s le_rfl) i⟩
  rw [fb, ← c.fwd.add lt.le le, Measure.add_apply, add_comm] at this
  exact this.not_gt (ENNReal.lt_add_right (isCompact_box ..).measure_ne_top (h.box_ne_zero (B.mono le) lt z))

theorem scale_le (A : c.Atomic s) (z : d ≠ 0) : c.fwd.scale d s ≤ s := by
  obtain ⟨p, pp, le, f⟩ := (h.spec A).2
  obtain ⟨k, e, v, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p pp.ne_one
  induction k with
  | zero => simp [f e v]
  | succ k ih =>
    rw [pow_succ', mul_assoc] at z ⊢
    rw [Nat.cast_mul, c.fwd.scale_mul (mod_cast pp.ne_zero) (mod_cast right_ne_zero_of_mul z)]
    exact ((c.fwd.scale p).monotone (ih (right_ne_zero_of_mul z))).trans le

end Radii.BeginsSharp

variable (c)

theorem exists_leg : ∃ p : ℕ, p.Prime ∧ (c.fwd.BeginsSharp → ∀ d : ℕ, ¬p ∣ d → ∀ s, c.Atomic s → c.fwd.scale d s = s) := by
  by_cases h : c.fwd.BeginsSharp; swap
  · exact ⟨2, Nat.prime_two, (h ·|>.elim)⟩
  obtain ⟨p, pp, f⟩ : ∃ p : ℕ, p.Prime ∧ ∀ l : ℕ, l.Prime → ∀ s, c.Atomic s → c.fwd.scale l s ≠ s → p = l := by
    by_cases e : ∃ p : ℕ, p.Prime ∧ ∃ s, c.Atomic s ∧ c.fwd.scale p s ≠ s
    · obtain ⟨p, pp, a, A, e⟩ := e
      exact ⟨p, pp, fun l ll s S f => (le_total a s).elim (h.eq_of_scale_ne S · pp ll e f) fun g => (h.eq_of_scale_ne A g ll pp f e).symm⟩
    · exact ⟨2, Nat.prime_two, fun l ll s S f => (e ⟨l, ll, s, S, f⟩).elim⟩
  refine ⟨p, pp, fun _ d v s S => ?_⟩
  induction d using Nat.recOnMul with
  | zero => simp at v
  | one => obtain ⟨q, qq, -, f⟩ := (h.spec S).2; exact f 1 qq.not_dvd_one
  | prime l ll => exact by_contra fun e => v (f l ll s S e).dvd
  | mul a b A B =>
    rw [Nat.cast_mul, c.fwd.scale_mul (Nat.cast_ne_zero.2 fun z => by simp [z] at v) (Nat.cast_ne_zero.2 fun z => by simp [z] at v),
      B fun i => v (i.mul_left a), A fun i => v (i.mul_right b)]

def leg : ℕ := c.exists_leg.choose

theorem leg_prime : c.leg.Prime := c.exists_leg.choose_spec.1

theorem eventually_mem_box {K : Set (Fin n → 𝔸)} (k : IsCompact K) {q : ℚ} (z : q ≠ 0) : ∀ᶠ s in atBot, ∀ x ∈ c.fwd.stab s, x ∈ K → x ∈ box 0 q := by
  obtain ⟨b, B⟩ := c.exists_atomic
  obtain ⟨U, sub, o, m⟩ := eventually_nhds_iff.1 (B.lineless.eventually_mem z)
  filter_upwards [c.eventually_disjoint_stab (k.diff o) (·.2 m), eventually_le_atBot b] with s d l x m i
  exact sub x (not_not.1 fun a => d x m ⟨i, a⟩) (c.stab_mono l m)

namespace Radii.BeginsSharp

variable {c} (h : c.fwd.BeginsSharp) (M : ℕ) [NeZero M]
include h

theorem scale_eq (v : ¬c.leg ∣ d) (A : c.Atomic s) : c.fwd.scale d s = s := c.exists_leg.choose_spec.2 h d v s A

theorem inv_smul_mem (v : ¬c.leg ∣ d) (A : c.Atomic s) (m : x ∈ c.fwd.stab s) : (d : ℚ)⁻¹ • x ∈ c.fwd.stab s := by
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by simp [z] at v
  rwa [← (c.carries_scale z).mem_stab_iff, scalarGL_mulVec, smul_inv_smul₀ z, h.scale_eq v A]

theorem map_smul_green (v : ¬c.leg ∣ d) (B : c.Atomic b) (l : a ≤ b) : (c.fwd.green a b).map ((d : ℚ) • ·) = c.fwd.green a b := by
  rw [c.fwd.map_smul (Nat.cast_ne_zero.2 fun z => by simp [z] at v), h.scale_eq v B, h.scale_eq v (B.mono l)]

theorem isLocal (A : c.Atomic s) (m : x ∈ c.fwd.stab s) (r : real x = 0) : IsLocal c.leg (finite x) := by
  obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  obtain ⟨b, g, B⟩ := A.exists_gt
  exact isLocal_of_forall c.leg_prime z fun d v =>
    mem_lattice_of_map (fun z => by simp [z] at v) (h.box_ne_zero B g (by simpa)) (h.map_smul_green v B g.le) (m s b le_rfl) (mem_box_zero.2 ⟨r, i⟩)

omit [NeZero M] in
theorem mem_zeroAtom (A : c.Atomic s) (m : x ∈ c.fwd.stab s) : x ∈ zeroAtom n M ↔ x ∈ box 0 M := by
  rw [mem_box_zero]
  refine or_iff_left_of_imp fun z => ⟨?_, z ▸ zero_mem _⟩
  obtain ⟨ε, p, g⟩ := exists_real_gap A.lineless.1 A.lineless.2 1
  obtain ⟨k, l⟩ := exists_nat_gt (‖real x‖ / ε)
  obtain ⟨d, v, le⟩ : ∃ d, ¬c.leg ∣ d ∧ k < d := ⟨c.leg * k + 1, by simp [Nat.dvd_add_right, c.leg_prime.ne_one], by nlinarith [c.leg_prime.pos]⟩
  have d0 : 0 < d := by omega
  simpa [d0.ne'] using g _ (h.inv_smul_mem v A m) (by simp [z]) (by
    rw [_root_.map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]; push_cast
    rw [norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ (mod_cast d0), ← div_lt_iff₀ p]; exact l.trans (mod_cast le))

omit [NeZero M] in
theorem measure_zeroAtom (A : c.Atomic s) {ν : Measure (Fin n → 𝔸)} (a : ∀ᵐ x ∂ν, x ∈ c.fwd.stab s) : ν.real (zeroAtom n M) = ν.real (box 0 M) :=
  measureReal_congr (a.mono fun _ m => propext (h.mem_zeroAtom M A m))

theorem exists_time_eq : ∃ e, ∀ a ≤ e, ∀ s ≥ a, c.Atomic s → c.time M s = c.upto a (origin n) + (c.fwd.green a s).real (box 0 M) := by
  obtain ⟨e, k⟩ := (c.eventually_mem_box hasCompactSupport_origin (NeZero.ne (M : ℚ))).exists
  refine ⟨e, fun a l s g S => (tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun b le => ?_)).limUnder_eq⟩
  have : c.upto a (origin n) - c.upto b (origin n) = (c.fwd.green b a).real (box 0 M) := by
    rw [c.upto_sub le, ← integral_indicator_one (isCompact_box ..).measurableSet]
    refine integral_congr_ae ((h.ae_mem (S.mono g) b).mono fun x m => ?_)
    by_cases i : x ∈ box 0 M
    · rw [indicator_of_mem i]
      exact ((origin n).hasLevel.periodic (y := 0) (mem_box_zero.1 i).1 (by simpa using lattice_le_one i.2)).trans origin_zero
    · rw [indicator_of_notMem i]; exact image_eq_zero_of_notMem_tsupport (mt (k x (c.stab_mono l m)) i)
  rw [h.measure_zeroAtom M S (h.ae_mem S b), ← c.fwd.add le g, measureReal_add_apply (isCompact_box ..).measure_ne_top (isCompact_box ..).measure_ne_top]; linarith

theorem time_sub (B : c.Atomic b) (l : a ≤ b) : c.time M b - c.time M a = (c.fwd.green a b).real (box 0 M) := by
  obtain ⟨e, k⟩ := h.exists_time_eq M
  have g := min_le_right e a
  rw [k _ (min_le_left e a) b (g.trans l) B, k _ (min_le_left e a) a g (B.mono l), ← c.fwd.add g l,
    measureReal_add_apply (isCompact_box ..).measure_ne_top (isCompact_box ..).measure_ne_top]; ring

theorem timed : c.Timed M := by
  refine ⟨fun a _ b B l => ?_, fun {s} S => ?_, ?_⟩
  · rw [← sub_pos, h.time_sub M B l.le]; exact ENNReal.toReal_pos (h.box_ne_zero B l (NeZero.ne _)) (isCompact_box ..).measure_ne_top
  · obtain ⟨β, k⟩ := exists_bump (isCompact_box (ι := Fin n) 0 M) isOpen_univ (subset_univ _)
    have key {a b} (B : c.Atomic b) (l : a ≤ b) : dist (c.time M b) (c.time M a) ≤ dist (c.upto b β) (c.upto a β) := by
      rw [Real.dist_eq, Real.dist_eq, h.time_sub M B l, c.upto_sub l]
      exact abs_le_abs_of_nonneg measureReal_nonneg (ENNReal.toReal_le_of_le_ofReal (integral_nonneg k.1) (k.measure_le (c.fwd.integrable ..)))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (S.eventually.mono fun a A => ?_)
      (tendsto_iff_dist_tendsto_zero.1 ((c.continuous_upto β).tendsto s)))
    exact (le_total s a).elim (key A) fun l => by simpa only [dist_comm] using key S l
  · obtain ⟨e, k⟩ := h.exists_time_eq M
    obtain ⟨b, B⟩ := c.exists_atomic
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot e, eventually_le_atBot b] with a l g
    simp [k a l a le_rfl (B.mono g), c.fwd.eq_zero]

theorem anomaly_nonneg (z : d ≠ 0) : 0 ≤ c.anomaly d := by
  obtain ⟨β, k⟩ := exists_bump_at (u := (0 : Fin n → 𝔸)) univ_mem
  obtain ⟨b, B⟩ := c.exists_atomic
  have o : (d : ℚ) ≠ 0 := mod_cast z
  refine le_of_tendsto (c.tendsto_upto_atBot (φ := shrink d β - β) (by simp [shrink_apply o])) ((eventually_le_atBot b).mono fun a l => ?_)
  have := (integral_nonneg k.1).trans (c.upto_sub (h.scale_le (B.mono l) z) β).ge
  rw [map_sub, c.upto_shrink o, k.3 rfl]; linarith

theorem anomaly_eq_zero (v : ¬c.leg ∣ d) : c.anomaly d = 0 := by
  obtain ⟨b, B⟩ := c.exists_atomic
  have o : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => by simp [z] at v
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (c.tendsto_upto_atBot (φ := shrink d (origin n) - origin n) (by simp [shrink_apply o]))
    ((eventually_le_atBot b).mono fun a l => ?_)
  simp [c.upto_shrink o, h.scale_eq v (B.mono l)]

theorem z_eq_zero : c.z = 0 := by rw [z, max_eq_right (neg_nonpos.2 (mod_cast h.anomaly_nonneg two_ne_zero)), zero_div]

end Radii.BeginsSharp

end Grand.Chain
