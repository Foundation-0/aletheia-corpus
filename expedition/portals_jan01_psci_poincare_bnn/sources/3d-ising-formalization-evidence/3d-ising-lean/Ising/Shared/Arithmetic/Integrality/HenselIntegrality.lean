import Ising.Shared.Foundations.Prelude

/-!
# A Hensel-type integrality lemma for power series
-/

namespace Ising3D

/-- A power series `s` is `A`-integral below `N` if its coefficients of index `< N` lie in the
subring `A`. -/
def IntBelow (A : Subring ℚ) (N : ℕ) (s : PowerSeries ℚ) : Prop :=
  ∀ k < N, PowerSeries.coeff k s ∈ A

/-- A power series with all coefficients in `A` is `A`-integral below every `N`. -/
theorem IntBelow.of_forall {A : Subring ℚ} {s : PowerSeries ℚ}
    (hs : ∀ n, PowerSeries.coeff n s ∈ A) (N : ℕ) : IntBelow A N s :=
  fun k _ ↦ hs k

/-- `A`-integrality below `N` is closed under addition. -/
theorem IntBelow.add {A : Subring ℚ} {N : ℕ} {s t : PowerSeries ℚ} (hs : IntBelow A N s)
    (ht : IntBelow A N t) : IntBelow A N (s + t) := fun k hk ↦ by
  rw [map_add]
  exact A.add_mem (hs k hk) (ht k hk)

/-- `A`-integrality below `N` is closed under multiplication. -/
theorem IntBelow.mul {A : Subring ℚ} {N : ℕ} {s t : PowerSeries ℚ} (hs : IntBelow A N s)
    (ht : IntBelow A N t) : IntBelow A N (s * t) := fun k hk ↦ by
  rw [PowerSeries.coeff_mul]
  refine A.sum_mem fun p hp ↦ A.mul_mem (hs _ ?_) (ht _ ?_) <;>
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    omega

/-- `A`-integrality below `N` is closed under powers. -/
theorem IntBelow.pow {A : Subring ℚ} {N : ℕ} {s : PowerSeries ℚ} (hs : IntBelow A N s)
    (m : ℕ) : IntBelow A N (s ^ m) := by
  induction m with
  | zero =>
    intro k _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hs

/-- If the coefficients of `K` have all coefficients in `A` and `w` is `A`-integral below `N`,
then so is `K(w)`. -/
theorem IntBelow.eval {A : Subring ℚ} {N : ℕ} {w : PowerSeries ℚ}
    {K : Polynomial (PowerSeries ℚ)} (hK : ∀ j n, PowerSeries.coeff n (K.coeff j) ∈ A)
    (hw : IntBelow A N w) : IntBelow A N (K.eval w) := fun k hk ↦ by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  exact A.sum_mem fun j _ ↦ ((IntBelow.of_forall (hK j) N).mul (hw.pow j)) k hk

/-- Let `A` be a subring of `ℚ`. If `e w = g + t w² K(w)` in `ℚ⟦t⟧`, where `e`, `g` and the
coefficients of the polynomial `K` are power series with coefficients in `A`, and the constant
coefficient of `e` is a unit of `A`, then `w` has coefficients in `A`: the `n`-th coefficient of
`w` is determined by the lower ones, dividing only by `e(0)`. -/
theorem coeff_mem_of_hensel (A : Subring ℚ) (w e g : PowerSeries ℚ)
    (K : Polynomial (PowerSeries ℚ)) (he : ∀ n, PowerSeries.coeff n e ∈ A)
    (he0 : PowerSeries.coeff 0 e ≠ 0) (he0' : (PowerSeries.coeff 0 e)⁻¹ ∈ A)
    (hg : ∀ n, PowerSeries.coeff n g ∈ A) (hK : ∀ j n, PowerSeries.coeff n (K.coeff j) ∈ A)
    (h : e * w = g + PowerSeries.X * w ^ 2 * K.eval w) :
    ∀ n, PowerSeries.coeff n w ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hw : IntBelow A n w := ih
    have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp
    have hsum : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 w ∈ A := by
      refine A.sum_mem fun p hp ↦ A.mul_mem (he _) (hw _ ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hne, hp⟩ := hp
      have h1 : p.1 ≠ 0 := by
        intro h0
        exact hne (Prod.ext h0 (by simp only; omega))
      omega
    have hrhs : PowerSeries.coeff n (g + PowerSeries.X * w ^ 2 * K.eval w) ∈ A := by
      rw [map_add, mul_assoc]
      refine A.add_mem (hg n) ?_
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; exact A.zero_mem
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact ((hw.pow 2).mul (IntBelow.eval hK hw)) m (Nat.lt_succ_self m)
    have hlhs : PowerSeries.coeff n (e * w) = PowerSeries.coeff 0 e * PowerSeries.coeff n w +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 w := by
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : PowerSeries.coeff 0 e * PowerSeries.coeff n w ∈ A := by
      have := A.sub_mem hrhs hsum
      rwa [← h, hlhs, add_sub_cancel_right] at this
    rw [← inv_mul_cancel_left₀ he0 (PowerSeries.coeff n w)]
    exact A.mul_mem he0' hmain

end Ising3D
