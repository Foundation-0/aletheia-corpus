import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
namespace PCurvatureTheory.Abel.Slice
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {i : σ} {γ : σ →₀ ℕ} {f : MvPowerSeries σ K}

def slice (i : σ) (γ : σ →₀ ℕ) : MvPowerSeries σ K →+ PowerSeries K :=
  .mk' (fun f => .mk fun n => coeff (γ + .single i n) f) fun f g => by ext; simp

@[simp] theorem coeff_slice (n : ℕ) : (slice i γ f).coeff n = coeff (γ + .single i n) f := by simp [slice]

theorem slice_mul (hγ : γ i = 0) (h : ∀ α, coeff α f ≠ 0 → α.erase i ≤ γ → γ ≤ α.erase i) (g : MvPowerSeries σ K) :
    slice i γ (f * g) = slice i γ f * slice i 0 g := by
  classical
  ext n
  rw [coeff_slice, coeff_mul, PowerSeries.coeff_mul]
  refine (sum_of_injOn (fun p : ℕ × ℕ => (γ + .single i p.1, .single i p.2)) (fun p _ q _ e => ?_) (fun p hp => ?_)
    (fun p hp hn => ?_) (by simp)).symm
  · simpa [(Finsupp.single_injective i).eq_iff, Prod.ext_iff] using e
  · simp [← mem_antidiagonal.1 hp, add_assoc]
  contrapose! hn
  have e (j) : p.1 j + p.2 j = γ j + if i = j then n else 0 := by
    simpa [Finsupp.single_apply] using congr($(mem_antidiagonal.1 hp) j)
  have := h _ (left_ne_zero_of_mul hn)
  simp only [Finsupp.le_def, Finsupp.erase_apply] at this
  replace := this fun j => by have := e j; grind
  refine ⟨(p.1 i, p.2 i), by simpa [hγ] using e i, ?_⟩
  ext j <;> have := this j <;> have := e j <;> simp only [Finsupp.add_apply, Finsupp.single_apply] <;> grind

theorem slice_pow (f : MvPowerSeries σ K) : ∀ n : ℕ, slice i 0 (f ^ n) = slice i 0 f ^ n
  | 0 => by classical ext; simp [coeff_one]
  | n + 1 => by rw [pow_succ, slice_mul rfl (by simp), slice_pow f n, pow_succ]

theorem exists_polynomial (i : σ) (γ : σ →₀ ℕ) (p : MvPolynomial σ K) : ∃ q : Polynomial K, q = slice i γ (p : MvPowerSeries σ K) := by
  refine ⟨PowerSeries.trunc (p.degreeOf i + 1) (slice i γ (p : MvPowerSeries σ K)), PowerSeries.ext fun n => ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff, eq_comm, not_imp_comm, coeff_slice]
  intro h
  have := MvPolynomial.monomial_le_degreeOf i (f := p) (MvPolynomial.mem_support_iff.2 h)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

end PCurvatureTheory.Abel.Slice
