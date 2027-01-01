import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Recursion from two independent valuations

For one prime, u and v are the probabilities of one more layer on either
side. Split pairs of positive depths into equal, left longer and right
longer. The logarithmic weight is common to all three terms.

For the prime sum take u and v to be powers of one half, with exponents
the two real parameters of the prime sum. Divide the kernel by u times v.
The same two branches now carry coefficients u and v. This file proves
the local identity and the spectral obstruction for bounded normalized
perturbations. It assumes no identification of a zeta zero with a mode.
-/

noncomputable section
namespace ValuationTransfer

def Side (u : ℝ) := 0 < u ∧ u ≤ 1/2
def mean (u : ℝ) := u / (1-u)
def K (u v : ℝ) := mean u * mean v

theorem renewal {u : ℝ} (hu : Side u) : mean u = u * (1 + mean u) := by
  have h : 0 < 1-u := by linarith [hu.2]
  unfold mean
  field_simp
  ring

theorem child {u v : ℝ} (hu : Side u) (hv : Side v) : Side (u*v) :=
  ⟨mul_pos hu.1 hv.1, by nlinarith [hu.1,hu.2,hv.2]⟩

theorem split {u v : ℝ} (hu : Side u) (hv : Side v) :
    K u v = mean (u*v) + K u (u*v) + K (u*v) v := by
  have h1 : 0 < 1-u := by linarith [hu.2]
  have h2 : 0 < 1-v := by linarith [hv.2]
  have h3 : 0 < 1-u*v := by linarith [(child hu hv).2]
  unfold K mean
  field_simp
  ring

abbrev Kernel := ℝ → ℝ → ℂ
def transfer (H : Kernel) (u v : ℝ) : ℂ := H u (u*v) + H (u*v) v
def scale (H : Kernel) (u v : ℝ) : ℂ := (u : ℂ) * v * H u v
def L (H : Kernel) (u v : ℝ) : ℂ := u * H u (u*v) + v * H (u*v) v

theorem conjugacy (H : Kernel) : transfer (scale H) = scale (L H) := by
  funext u v
  simp only [transfer,scale,L,Complex.ofReal_mul]
  ring

def Bound (C : ℝ) (H : Kernel) := ∀ u v, Side u → Side v → ‖H u v‖ ≤ C

theorem one_step {H : Kernel} {C : ℝ} (h : Bound C H)
    {u v : ℝ} (hu : Side u) (hv : Side v) :
    ‖L H u v‖ ≤ (u+v)*C := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hu.1, abs_of_pos hv.1, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _ hu (child hu hv)) hu.1.le)
    (mul_le_mul_of_nonneg_left (h _ _ (child hu hv) hv) hv.1.le)

theorem two_steps {H : Kernel} {C : ℝ} (hc : 0 ≤ C) (h : Bound C H) :
    Bound (3/4*C) (L (L H)) := by
  intro u v hu hv
  have huv := child hu hv
  have hq : u*v ≤ 1/4 := by nlinarith [hu.1,hu.2,hv.2]
  unfold L
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hu.1, abs_of_pos hv.1]
  have h₁ := (one_step h hu huv).trans (mul_le_mul_of_nonneg_right
    (show u + u*v ≤ 3/4 by linarith [hu.2]) hc)
  have h₂ := (one_step h huv hv).trans (mul_le_mul_of_nonneg_right
    (show u*v + v ≤ 3/4 by linarith [hv.2]) hc)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hu.1.le)
    (mul_le_mul_of_nonneg_left h₂ hv.1.le)).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (by positivity) (by linarith [hu.2,hv.2])

theorem no_expanding_mode {H : Kernel} {C : ℝ} {z : ℂ} (hc : 0 ≤ C)
    (h : Bound C H) (hz : 1 ≤ ‖z‖)
    (he : ∀ u v, Side u → Side v → L H u v = z * H u v) :
    ∀ u v, Side u → Side v → H u v = 0 := by
  have improve {B : ℝ} (hb : 0 ≤ B) (hB : Bound B H) : Bound (3/4*B) H := by
    intro u v hu hv
    have aux : L (L H) u v = z * (z * H u v) := by
      have huv := child hu hv
      change (u : ℂ) * L H u (u*v) + (v : ℂ) * L H (u*v) v = _
      rw [he _ _ hu huv, he _ _ huv hv, ← he _ _ hu hv]
      unfold L
      ring
    have hh := two_steps hb hB u v hu hv
    rw [aux, norm_mul, norm_mul] at hh
    exact (le_mul_of_one_le_left (norm_nonneg _) hz).trans
      ((le_mul_of_one_le_left (by positivity) hz).trans hh)
  have all : ∀ n : ℕ, Bound ((3/4)^n*C) H := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ', mul_assoc]; exact improve (by positivity) ih
  intro u v hu hv
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).mul_const C
  have hle := ge_of_tendsto lim (Filter.Eventually.of_forall (fun n => all n u v hu hv))
  rw [zero_mul] at hle
  exact norm_le_zero_iff.mp hle

-- On the larger unweighted space the constant perturbation does expand.
theorem constant_mode (u v : ℝ) : transfer (fun _ _ => 1) u v = 2 := by
  norm_num [transfer]

/-- With the zero layer included, the recursion is an affine map. For a
complex parameter c, the logarithmic weight is its fixed point exactly
when c is fixed by the chosen logarithm branch. -/
def weight (logBranch : ℂ → ℂ) (c : ℂ) := logBranch c / (c-1)
def next (c w : ℂ) := 1 + w / c

theorem diagonal_iff (logBranch : ℂ → ℂ) {c : ℂ} (h0 : c ≠ 0) (h1 : c ≠ 1) :
    next c (weight logBranch c) = weight logBranch c ↔ logBranch c = c := by
  have h := sub_ne_zero.mpr h1
  unfold weight next
  constructor
  · intro he
    field_simp at he
    apply mul_right_cancel₀ h
    linear_combination -he
  · intro he
    rw [he]
    field_simp
    ring

/-- At a point where a supplied Koenigs coordinate H linearizes the branch,
translation by the prime weight intertwines the two dynamics. -/
theorem translated_koenigs (logBranch H : ℂ → ℂ) {c z : ℂ} (h0 : c ≠ 0) (h1 : c ≠ 1)
    (hc : logBranch c = c) (hk : H (logBranch z) = H z / c) :
    weight logBranch c + H (logBranch z) = next c (weight logBranch c + H z) := by
  have he := (diagonal_iff logBranch h0 h1).mpr hc
  unfold next at *
  rw [hk, add_div, ← add_assoc, he]

#print axioms diagonal_iff
#print axioms translated_koenigs
#print axioms constant_mode
#print axioms split
#print axioms conjugacy
#print axioms two_steps
#print axioms no_expanding_mode
end ValuationTransfer
