import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DynamicCatalysis
open Real

/-- A and B are the two forward rates, C and D the two reverse rates.
    The single occupied fraction p is stationary. -/
theorem static_flux (a b c d p : ℝ) (hs : 0 < a+b+c+d)
    (h : a*(1-p)-c*p = b*p-d*(1-p)) :
    b*p-d*(1-p) = (a*b-c*d)/(a+b+c+d) := by
  apply (eq_div_iff hs.ne').2
  linear_combination -(b+d) * h

theorem equilibrium (a b c d p : ℝ) (hs : 0 < a+b+c+d)
    (h : a*(1-p)-c*p = b*p-d*(1-p)) (he : a*b = c*d) :
    b*p-d*(1-p) = 0 := by
  rw [static_flux a b c d p hs h, he, sub_self, zero_div]

/-- A sharp reversible two-state volcano for fixed reverse rates and a*b=k^2. -/
theorem volcano (a b c d k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hk : 0 < k) (hab : a*b = k^2) (h : c*d ≤ k^2) :
    (a*b-c*d)/(a+b+c+d) ≤ (k^2-c*d)/(2*k+c+d) := by
  rw [hab]
  have hsum : 2*k ≤ a+b := by
    nlinarith [sq_nonneg (a-b)]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by positivity) (by linarith)

/-- The geometric mean of the two rates is fixed across the switch.
    Equal time at (a,b) and (b,a) gives the mean generator below. -/
theorem fast_gain (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hab : a*b = k^2) (hne : a ≠ b) :
    k/2 < ((a+b)/2)*((b+a)/2)/((a+b)/2+(b+a)/2) := by
  apply (lt_div_iff₀ (by positivity)).2
  have h : 2*k < a+b := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  nlinarith [mul_pos (show 0 < a+b-2*k by linarith) (show 0 < a+b by positivity)]

/-- Closure of a scalar two-phase relaxation map with survival factors r and s. -/
theorem periodic_state (p q r s : ℝ) (h : r*s < 1) :
    let x := (s*(1-r)*p+(1-s)*q)/(1-r*s)
    s*(r*x+(1-r)*p)+(1-s)*q = x := by
  have ht := div_mul_cancel₀ (s*(1-r)*p+(1-s)*q) (sub_pos.mpr h).ne'
  dsimp
  linear_combination -ht

theorem period_contraction (p q r s x y : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r*s < 1) (hne : x ≠ y) :
    |(s*(r*x+(1-r)*p)+(1-s)*q)-(s*(r*y+(1-r)*p)+(1-s)*q)| < |x-y| := by
  rw [show s*(r*x+(1-r)*p)+(1-s)*q-(s*(r*y+(1-r)*p)+(1-s)*q) =
      r*s*(x-y) by ring, abs_mul, abs_of_nonneg (mul_nonneg hr hs)]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hne)) h

theorem quasistatic {ι : Type} [Fintype ι] (w j : ι → ℝ) (cap : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hj : ∀ i, j i ≤ cap) :
    ∑ i, w i * j i ≤ cap := by
  calc
    _ ≤ ∑ i, w i * cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (hw i)
    _ = cap := by rw [← Finset.sum_mul, hs, one_mul]

theorem jensen_gap (a b t : ℝ) :
    t*a^2+(1-t)*b^2-(t*a+(1-t)*b)^2 = t*(1-t)*(a-b)^2 := by ring

theorem entropy (f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    0 ≤ (f-b)*(log f-log b) := by
  rcases le_total b f with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hb h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log hf h))

/-- Independent of the split between transition state barriers. -/
theorem local_balance (g k β : ℝ) (hk : 0 < k) :
    k*exp (-β*g)/(k*exp ((1-β)*g)) = exp (-g) := by
  rw [mul_div_mul_left _ _ hk.ne', ← exp_sub]
  congr 1
  ring

theorem hop_loop (a b slope offset shift u : ℝ) :
    a + (slope*a+offset-a+u) + (slope*(b-a)+shift)
      - (slope*b+offset+shift-b+u) - b = 0 := by ring

theorem jump_work (c a b : ℝ) :
    c*(a-b)*a+c*(b-a)*b = c*(a-b)^2 := by ring

theorem one_way_penalty (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (ha : b ≤ a) :
    c*(a-b)^2 ≤ c*(a-b)*a := by
  nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr ha)) hb]

theorem power_floor (useful loss c f span r i j t : ℝ)
    (hl : 0 ≤ loss) (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    useful + c*f*span^2 + r*(t*i+(1-t)*j)^2 ≤
    useful + loss + c*f*span^2 + r*(t*i^2+(1-t)*j^2) := by
  have h := mul_nonneg hr (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (i-j)))
  linarith [congrArg (fun x : ℝ => r*x) (jensen_gap i j t)]

theorem efficiency_cutoff (useful base c f span target : ℝ)
    (ht : 0 < target) (hf : 0 < f) (hs : span ≠ 0) (hp : 0 < base+c*f*span^2) :
    target ≤ useful/(base+c*f*span^2) ↔ c ≤ (useful/target-base)/(f*span^2) := by
  rw [le_div_iff₀ hp, le_div_iff₀ (mul_pos hf (sq_pos_of_ne_zero hs)), le_sub_iff_add_le,
      le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- For equal and opposite residues, the squared frequency x peaks at a*b. -/
theorem symmetric_peak (a b x : ℝ) (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) :
    b^2/(b^2+x)-a^2/(a^2+x) ≤ (b-a)/(b+a) := by
  have hb := ha.trans hab
  have h := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (x-a*b))
  field_simp
  nlinarith

theorem peak_attained (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b^2/(b^2+a*b)-a^2/(a^2+a*b) = (b-a)/(b+a) := by
  field_simp
  ring


theorem cubic_mean (x y z t : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < t) (he : x*y*z = t^3) : 3*t ≤ x+y+z := by
  have h : 0 ≤ (x+y+z)^3 - 27*(x*y*z) := by
    have w : 0 ≤ (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)/2 +
        3*(x*(y-z)^2+y*(z-x)^2+z*(x-y)^2) := by positivity
    linarith
  rw [he] at h
  by_contra! hlt
  have k : 0 < (3*t-(x+y+z))*((3*t)^2+3*t*(x+y+z)+(x+y+z)^2) :=
    mul_pos (sub_pos.mpr hlt) (by positivity)
  linarith

/-- Three steady flux equations imply the cycle current times its tree sum. -/
theorem triangle_flux (a b c x y z p q r j : ℝ)
    (hn : p+q+r = 1) (hp : a*p-x*q = j) (hq : b*q-y*r = j) (hr : c*r-z*p = j) :
    j*(a*b+b*c+c*a+(x*y+y*z+z*x)+(x*c+a*y+b*z)) = a*b*c-x*y*z := by
  linear_combination (a*b*c-x*y*z)*hn - (b*c+b*z+y*z)*hp -
    (c*a+c*x+z*x)*hq - (a*b+a*y+x*y)*hr

/-- At fixed forward and backward products the homogeneous triangle is optimal. -/
theorem triangle_volcano (a b c x y z k h j : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hk : 0 < k) (hh : 0 < h) (hj : 0 ≤ j)
    (hf : a*b*c = k^3) (hr : x*y*z = h^3)
    (he : j*(a*b+b*c+c*a+(x*y+y*z+z*x)+(x*c+a*y+b*z)) = a*b*c-x*y*z) :
    j ≤ (k-h)/3 := by
  have f := cubic_mean (a*b) (b*c) (c*a) (k^2) (by positivity) (by positivity)
      (by positivity) (by positivity) (by rw [show a*b*(b*c)*(c*a)=(a*b*c)^2 by ring,hf]; ring)
  have r := cubic_mean (x*y) (y*z) (z*x) (h^2) (by positivity) (by positivity)
      (by positivity) (by positivity) (by rw [show x*y*(y*z)*(z*x)=(x*y*z)^2 by ring,hr]; ring)
  have m := cubic_mean (x*c) (a*y) (b*z) (k*h) (by positivity) (by positivity)
      (by positivity) (by positivity)
      (by rw [show x*c*(a*y)*(b*z)=(a*b*c)*(x*y*z) by ring,hf,hr]; ring)
  have w := mul_le_mul_of_nonneg_left (add_le_add (add_le_add f r) m) hj
  rw [hf, hr] at he
  apply le_of_mul_le_mul_right _ (show 0 < k^2+k*h+h^2 by positivity)
  linarith

/-- At equal dwell time the exact relaxation correction determines the sign
    of the advantage over the best constant reciprocal descriptor. -/
theorem finite_advantage (a b k d t r : ℝ) (hd : 0 < d) (ht : 0 < t) (hr : 0 ≤ r) :
    k/2 < a*b/d + (a-b)^2*(1-r)/(2*t*d^2*(1+r)) ↔
    t*d*(1+r)*(k*d-2*a*b) < (a-b)^2*(1-r) := by
  field_simp
  constructor <;> intro h <;> linarith

/-- F(x)=(C*a*b+P*x)/((a+x)*(b+x)), x is squared frequency.
    Existence of an interior value strictly above both endpoints. -/
theorem two_mode_test (a b C P : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ x : ℝ, 0 < x ∧ 0 < (C*a*b+P*x)/((a+x)*(b+x)) ∧
      C < (C*a*b+P*x)/((a+x)*(b+x))) ↔ 0 < P ∧ C*(a+b) < P := by
  have cond (x : ℝ) (hx : 0 < x) :
      (0 < (C*a*b+P*x)/((a+x)*(b+x)) ∧ C < (C*a*b+P*x)/((a+x)*(b+x))) ↔
      (0 < C*a*b+P*x ∧ C*(a+b+x) < P) := by
    have hd : 0 < (a+x)*(b+x) := by positivity
    rw [lt_div_iff₀ hd, lt_div_iff₀ hd, zero_mul]
    apply and_congr_right
    intro _
    conv_rhs => rw [← mul_lt_mul_iff_left₀ hx]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨h, k⟩ := (cond x hx).mp hg
    rcases le_total C 0 with hc | hc
    · have hp : 0 < P*x := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ a*b by positivity)]
      have hp' := pos_of_mul_pos_left hp hx.le
      exact ⟨hp', lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) hp'⟩
    · have hp : C*(a+b) < P := by linarith [mul_nonneg hc hx.le]
      exact ⟨lt_of_le_of_lt (by positivity) hp, hp⟩
  · rintro ⟨hp, h⟩
    rcases lt_trichotomy C 0 with hc | hc | hc
    · let x := 1-C*a*b/P
      have hx : 0 < x := sub_pos.mpr (lt_of_le_of_lt
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc.le ha.le) hb.le) hp.le) zero_lt_one)
      refine ⟨x, hx, (cond x hx).mpr ⟨?_, ?_⟩⟩
      · dsimp [x]
        linarith [div_mul_cancel₀ (C*a*b) hp.ne']
      · exact lt_trans (mul_neg_of_neg_of_pos hc (by positivity)) hp
    · subst C
      exact ⟨1, zero_lt_one, (cond 1 zero_lt_one).mpr (by constructor <;> linarith)⟩
    · let x := (P-C*(a+b))/(2*C)
      have hx : 0 < x := div_pos (sub_pos.mpr h) (by positivity)
      refine ⟨x, hx, (cond x hx).mpr ⟨by positivity, ?_⟩⟩
      dsimp [x]
      linarith [div_mul_cancel₀ (P-C*(a+b)) (show 2*C ≠ 0 by positivity)]

/-- Occupancy integrals over the high-uptake and high-release halves.
    Here d is a+b and r is the surviving exponential in one half. -/
theorem dwell_integrals (a b d t r : ℝ) (hd : 0 < d) (ht : 0 < t) (hr : 0 ≤ r) :
    let low := a*t/d + ((r*a+b)/(d*(1+r))-a/d)*(1-r)/d
    let high := b*t/d + ((a+r*b)/(d*(1+r))-b/d)*(1-r)/d
    (b*low+a*high)/(2*t) = a*b/d+(a-b)^2*(1-r)/(2*t*d^2*(1+r)) := by
  dsimp
  field_simp
  ring

/-- A dissipative step protocol with two nonzero jumps in each period. -/
theorem strict_switching (base c f a b : ℝ) (hc : 0 < c) (hf : 0 < f) (hne : a ≠ b) :
    base < base + f*(c*(a-b)*a+c*(b-a)*b) := by
  rw [jump_work]
  exact lt_add_of_pos_right _ (mul_pos hf (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))))

/-- Positive cathodic current. After integration the capacitor term vanishes
    on a closed orbit. -/
theorem source_power (anode source u i faradaic r c du : ℝ)
    (ohm : u-source = r*i) (balance : i = faradaic-c*du) :
    (anode-source)*i = (anode-u)*faradaic + r*i^2 - c*(anode-u)*du := by
  linear_combination i*ohm + (anode-u)*balance

end DynamicCatalysis
#print axioms DynamicCatalysis.static_flux
#print axioms DynamicCatalysis.equilibrium
#print axioms DynamicCatalysis.volcano
#print axioms DynamicCatalysis.fast_gain
#print axioms DynamicCatalysis.periodic_state
#print axioms DynamicCatalysis.period_contraction
#print axioms DynamicCatalysis.quasistatic
#print axioms DynamicCatalysis.jensen_gap
#print axioms DynamicCatalysis.entropy
#print axioms DynamicCatalysis.local_balance
#print axioms DynamicCatalysis.hop_loop
#print axioms DynamicCatalysis.jump_work
#print axioms DynamicCatalysis.one_way_penalty
#print axioms DynamicCatalysis.power_floor
#print axioms DynamicCatalysis.efficiency_cutoff
#print axioms DynamicCatalysis.symmetric_peak
#print axioms DynamicCatalysis.peak_attained
#print axioms DynamicCatalysis.cubic_mean
#print axioms DynamicCatalysis.triangle_flux
#print axioms DynamicCatalysis.triangle_volcano
#print axioms DynamicCatalysis.finite_advantage
#print axioms DynamicCatalysis.two_mode_test
#print axioms DynamicCatalysis.dwell_integrals
#print axioms DynamicCatalysis.strict_switching
#print axioms DynamicCatalysis.source_power
