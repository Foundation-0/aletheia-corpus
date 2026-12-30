import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace PCurvatureTheory.Diag.Gauss
open PowerSeries Finset
variable {K : Type*} [NormedField K] {f g : K⟦X⟧} {r : ℝ} {τ : K} {q : ℕ}

def Decay (r : ℝ) (f : K⟦X⟧) : Prop := ∀ m, ‖coeff m f‖ ≤ r ^ m

def Over (f : K⟦X⟧) : Prop := ∃ r < 1, Decay r f

def value (f : K⟦X⟧) (τ : K) : K := ∑' m, coeff m f * τ ^ m

theorem Decay.nonneg (hf : Decay r f) : 0 ≤ r := by simpa using (norm_nonneg _).trans (hf 1)

theorem Decay.mono (hf : Decay r f) {s : ℝ} (h : r ≤ s) : Decay s f := fun m => (hf m).trans (pow_le_pow_left₀ hf.nonneg h m)

theorem Decay.one (hr : 0 ≤ r) : Decay r (1 : K⟦X⟧) := fun m => by
  rw [coeff_one]; split_ifs with h <;> simp [*]

theorem Over.one : Over (1 : K⟦X⟧) := ⟨0, one_pos, .one le_rfl⟩

theorem Over.expand (hf : Over f) (hq : q ≠ 0) : Over (expand q hq f) := by
  obtain ⟨r, h1, h⟩ := hf
  have h0 := h.nonneg
  refine ⟨r ^ (q : ℝ)⁻¹, Real.rpow_lt_one h0 h1 (by positivity), fun m => ?_⟩
  by_cases hm : q ∣ m
  · obtain ⟨m, rfl⟩ := hm
    rw [coeff_expand_mul, pow_mul, Real.rpow_inv_natCast_pow h0 hq]; exact h m
  · rw [coeff_expand, ite_eq_right hm, norm_zero]; positivity

theorem Over.summable (hf : Over f) (hτ : ‖τ‖ ≤ 1) : Summable fun m => ‖coeff m f * τ ^ m‖ := by
  obtain ⟨r, h1, h⟩ := hf
  refine (summable_geometric_of_lt_one h.nonneg h1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hτ)).trans (h m)

@[simp] theorem value_one : value 1 τ = 1 := by simp [value, coeff_one]

theorem value_expand (hq : q ≠ 0) : value (expand q hq f) τ = value f (τ ^ q) := by
  rw [value, ← (mul_right_injective₀ hq).tsum_eq]
  · simp only [coeff_expand_mul, pow_mul, value]
  · intro m hm
    obtain ⟨c, rfl⟩ : q ∣ m := by by_contra h; simp [coeff_expand, h] at hm
    exact ⟨c, rfl⟩

theorem coeff_mul_expand (f g : K⟦X⟧) (hq : q ≠ 0) (N : ℕ) {d : ℕ} (hd : d < q) :
    coeff (q * N + d) (f * expand q hq g) = ∑' m, coeff (q * m + d) f * coeff N (X ^ m * g) := by
  rw [tsum_eq_sum (s := range (N + 1)) fun m hm => by rw [coeff_X_pow_mul', ite_eq_right (by simpa using hm), mul_zero],
    coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (sum_of_injOn (q * · + d) (fun a _ b _ h => by simpa [hq] using h) (fun m hm => ?_) (fun m hm h => ?_) fun m hm => ?_).symm
  · exact mem_range_succ_iff.2 (Nat.add_le_add_right (Nat.mul_le_mul_left q (mem_range_succ_iff.1 hm)) d)
  · rw [coeff_expand, ite_eq_right, mul_zero]
    rintro ⟨c, hc⟩
    have := mem_range_succ_iff.1 hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (by grind : q * c < q * (N + 1))))
    exact h ⟨k, by simp, by grind⟩
  · rw [coeff_X_pow_mul', ite_eq_left (mem_range_succ_iff.1 hm)]
    simp only [Nat.add_sub_add_right, ← Nat.mul_sub, coeff_expand_mul]

theorem deriv_expand (hq : q ≠ 0) (f : K⟦X⟧) : derivative (expand q hq f) = (q : K⟦X⟧) * X ^ (q - 1) * expand q hq (derivative f) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq), derivative_pow, derivative_X]; ring

def tower (q : ℕ) [NeZero q] (f : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => 1
  | n + 1 => f * expand q (NeZero.ne q) (tower q f n)

@[simp] theorem tower_one [NeZero q] (n : ℕ) : tower q (1 : K⟦X⟧) n = 1 := by induction n <;> simp [tower, *]

theorem tower_mul [NeZero q] (h : f * expand q (NeZero.ne q) g = g) (n : ℕ) : tower q f n * expand (q ^ n) (NeZero.ne _) g = g := by
  induction n with
  | zero => simp [tower]
  | succ n ih => simp only [tower, pow_succ']; rw [expand_mul q (NeZero.ne _) _ (NeZero.ne _), mul_assoc, ← map_mul, ih, h]

variable [IsUltrametricDist K]

theorem Decay.mul (hf : Decay r f) (hg : Decay r g) : Decay r (f * g) := fun m => by
  have := hf.nonneg
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [norm_mul, ← mem_antidiagonal.1 hx, pow_add]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)

theorem Decay.pow (hf : Decay r f) : ∀ n : ℕ, Decay r (f ^ n)
  | 0 => by simpa using Decay.one hf.nonneg
  | n + 1 => by rw [pow_succ]; exact (hf.pow n).mul hf

theorem Decay.subst (hf : Decay 1 f) (hg : Decay r g) (h0 : HasSubst g) : Decay r (subst g f) := fun m => by
  rw [coeff_subst' h0]
  refine finsum_induction (‖·‖ ≤ r ^ m) (by simpa using pow_nonneg hg.nonneg m)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)) fun n => ?_
  simpa using mul_le_mul (hf n) (hg.pow n m) (norm_nonneg _) (by simp)

theorem Over.mul : Over f → Over g → Over (f * g) := fun ⟨r, hr, hf⟩ ⟨s, hs, hg⟩ =>
  ⟨max r s, max_lt hr hs, (hf.mono (le_max_left r s)).mul (hg.mono (le_max_right r s))⟩

theorem Over.pow : Over f → ∀ n : ℕ, Over (f ^ n) := fun ⟨r, hr, hf⟩ n => ⟨r, hr, hf.pow n⟩

theorem Over.tower [NeZero q] (hf : Over f) : ∀ n, Over (tower q f n)
  | 0 => .one
  | n + 1 => hf.mul ((hf.tower n).expand _)

variable [CompleteSpace K]

theorem value_mul (hf : Over f) (hg : Over g) (hτ : ‖τ‖ ≤ 1) : value (f * g) τ = value f τ * value g τ := by
  simp only [value]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable hτ) (hg.summable hτ)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, sum_mul]
  exact sum_congr rfl fun x hx => by rw [← mem_antidiagonal.1 hx]; ring

theorem value_pow (hf : Over f) (hτ : ‖τ‖ ≤ 1) (n : ℕ) : value (f ^ n) τ = value f τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, value_mul (hf.pow n) hf hτ, ih, pow_succ]

theorem Over.progression (hf : Over f) (h0 : constantCoeff f = 1) {ω : K} (hω : IsPrimitiveRoot ω q) (hq : q ≠ 0) {a b : ℕ} (hab : a + b = q) :
    q * ∑' i, coeff (q * i + a) f = ∑ t : Fin q, (value f (ω ^ (t : ℕ)) * (ω ^ (t : ℕ)) ^ b - 0 ^ b) := by
  have h := hasSum_sum (s := univ) fun (t : Fin q) _ => (((hf.summable (τ := ω ^ (t : ℕ))
    (by rw [norm_pow, (hω.isOfFinOrder hq).norm_eq_one, one_pow])).of_norm.hasSum.mul_right ((ω ^ (t : ℕ)) ^ b)).sub (hasSum_ite_eq 0 ((0 : K) ^ b)))
  have key (m : ℕ) : ∑ t : Fin q, (coeff m f * (ω ^ (t : ℕ)) ^ m * (ω ^ (t : ℕ)) ^ b - if m = 0 then 0 ^ b else 0) =
      if q ∣ m + b ∧ m + b ≠ 0 then q * coeff m f else 0 := by
    by_cases hm : m + b = 0
    · simp [(Nat.add_eq_zero_iff.1 hm), h0]
    have e (t : ℕ) : (coeff m f * (ω ^ t) ^ m * (ω ^ t) ^ b - if m = 0 then 0 ^ b else 0) = (ω ^ (m + b)) ^ t * coeff m f := by
      rw [ite_eq_right_iff.2 fun h => zero_pow (by omega)]; ring
    simp only [e, ← sum_mul]
    by_cases h1 : q ∣ m + b
    · rw [ite_eq_left ⟨h1, hm⟩, (hω.pow_eq_one_iff_dvd _).2 h1]; simp
    · rw [← sum_range ((ω ^ (m + b)) ^ ·), geom_sum_eq (mt (hω.pow_eq_one_iff_dvd _).1 h1), pow_right_comm, hω.pow_eq_one]; simp [h1]
  simp only [key] at h
  refine Eq.trans ?_ h.tsum_eq
  have inj : Function.Injective (q * · + a) := fun i j h => by simpa [hq] using h
  rw [← tsum_mul_left, eq_comm, ← inj.tsum_eq]
  · exact tsum_congr fun i => ite_eq_left ⟨⟨i + 1, by grind⟩, by omega⟩
  · intro m hm
    obtain ⟨⟨_ | c, hc⟩, h⟩ := (ite_ne_right_iff.1 hm).1
    · exact (h hc).elim
    · exact ⟨c, by grind⟩

end PCurvatureTheory.Diag.Gauss
