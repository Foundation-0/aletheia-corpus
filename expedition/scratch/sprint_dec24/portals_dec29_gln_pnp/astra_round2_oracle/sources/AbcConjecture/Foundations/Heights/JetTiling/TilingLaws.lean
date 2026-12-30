module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.JetTiling
open HCone JetTheory

section Windows
variable {η x : ℝ}

theorem lo_pos (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem lo_le_hi (hη : 0 < η) (hx : 0 < x) : lo η x ≤ hi η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem wd_nonneg (hη : 0 < η) (hη' : η < 1 / 4) : 0 ≤ wd η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_wd_le (hη : 0 < η) (hη' : η < 1 / 4) : Real.exp (wd η) ≤ 1 + η := by
  rw [wd, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem wd_le_one (hη : 0 < η) (hη' : η < 1 / 4) : wd η ≤ 1 := by
  linarith [Real.add_one_le_exp (wd η), exp_wd_le hη hη']

theorem hi_sub_lo_le (hη : 0 < η) (hη' : η < 1 / 4) (hx : 0 < x) :
    hi η x - lo η x ≤ (1 + η) * lo η x * wd η := by
  have hl := lo_pos hη' hx
  have hw := wd_nonneg hη hη'
  have ratio : hi η x = lo η x * Real.exp (wd η) := by
    rw [wd, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hi, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (wd η) - 1 ≤ Real.exp (wd η) * wd η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-wd η)) (Real.exp_pos (wd η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_wd_le hη hη') hw
  rw [ratio]
  nlinarith
end Windows

theorem tail_of_moment {L : Type*} [RkLat L] (x : Fil L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.law) :
    (A * dist x (x.clip A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.law := by
  rw [mul_pow, Fil.dist_clip_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def spread (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem spread_add (a b : σ × Fin n → ℝ≥0) : spread η Λ (a + b) = spread η Λ a + spread η Λ b :=
  funext fun _ => add_mul _ _ _

theorem spread_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : spread η Λ (t • a) = t • spread η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem lev_spread (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    lev (fun j => spread η Λ a (α, l, j)) m = lev (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [lev, spread, Finset.sum_mul, ite_mul, zero_mul]

theorem coe_lo (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (lo_pos hη (hl l l.2)).le

theorem sum_spread_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ hi η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, spread η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((lo_le_hi hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [spread, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem gram_spread [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (spread η Λ a (α, l, j) * spread η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η =
    ∑ x, ∑ y, (a x : ℝ) * gram σ n (∑ x ∈ Λ, lo η x ^ 2 * wd η) x y * b y := by
  simp only [Fintype.sum_prod_type, gram, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [spread, NNReal.coe_mul, coe_lo hη hl]
  ring

theorem mass_spread (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (spread η Λ a ((), l, j) : ℝ) * (j + 1) * wd η =
      mass n (∑ x ∈ Λ, lo η x * wd η) fun j => a ((), j) := by
  rw [Finset.sum_comm, mass]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [spread, NNReal.coe_mul, coe_lo hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p}

theorem tile_eq [Fintype σ] (𝒥 : JetTheory.Jets W n η Λ) (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    tile 𝒥 E a = 𝒥.comb E (spread η Λ a) := rfl

theorem isZeta (𝒥 : JetTheory.Jets W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ hi η x ≤ l) :
    IsZeta (tile 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * wd η) (∑ x ∈ Λ, lo η x * wd η) l where
  add E a b hE := by rw [tile_eq, spread_add, 𝒥.comb_add E _ _ hE]; rfl
  smul E t a hE := by rw [tile_eq, spread_smul, 𝒥.comb_smul E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (gram_spread hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  equi E a g hE := 𝒥.equi E _ g hE
  shear E a α γ β χ hne hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.shear E (spread η Λ a) α γ β χ 0 hne hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← lev_spread, ← lev_spread] at this
    simpa [tile_eq] using this
  shift_invariant E Z f a hE hZ h := 𝒥.shift_invariant E Z f _ l hE hZ fun x =>
    (sum_spread_le hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE hE' := 𝒥.modulusOfContinuity E E' (spread η Λ a) _ hE hE' (sum_spread_le hη.1 hl a ())
  massF E Z a hE hZ := by
    rw [lab, one_smul]
    exact (𝒥.mass' E Z _ hE hZ).trans (mass_spread hη.2 (fun x hx => (hl x hx).1) a)
  inX E a hE := 𝒥.inX E _ hE
  prod E Z a b y y' hE hZ hy hy' := 𝒥.prod E Z _ _ y y' hE hZ hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (spread η Λ a) 2 hE
    refine (tail_of_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [tile_eq, Nat.doubleFactorial]

end AbcFoundations.Heights.JetTiling
