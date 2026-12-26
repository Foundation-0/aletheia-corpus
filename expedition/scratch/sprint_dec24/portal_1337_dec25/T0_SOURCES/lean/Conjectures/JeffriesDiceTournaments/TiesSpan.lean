import Conjectures.JeffriesDiceTournaments.TiesReduce

/-!
# Jeffries dice ties: span of the support

`span S a = |gcd (z - a)|`; `aperiodic_redLaw`: if the support is all of `S`, `a ∈ S` and `S` has
another point, the reduced law (with `d = span S a`) is `Aperiodic`. `E_filter` shows `E` only
depends on the support.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem E_filter (n : ℕ) : ∀ g : ℤ → ℝ, E S p n g = E (S.filter (fun z => p z ≠ 0)) p n g := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    rw [Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun z _ => by rw [ih]
    · intro z _ h
      by_contra hz
      exact h (by rw [hz]; simp)

/-- The span of the support: the absolute value of the gcd of the differences from `a`. -/
def span (S : Finset ℤ) (a : ℤ) : ℤ := |S.gcd (fun z => z - a)|

theorem span_dvd {a : ℤ} (z : ℤ) (hz : z ∈ S) : span S a ∣ z - a := by
  unfold span
  exact (abs_dvd _ _).mpr (Finset.gcd_dvd (f := fun z => z - a) hz)

theorem span_ne_zero {a : ℤ} (hz : ∃ z ∈ S, z ≠ a) : span S a ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := hz
  intro h
  have h0 : S.gcd (fun z => z - a) = 0 := abs_eq_zero.mp h
  have := Finset.gcd_eq_zero_iff.mp h0 z hz
  exact hne (by omega)

theorem aperiodic_redLaw (hS : ∀ z ∈ S, p z ≠ 0) {a : ℤ} (ha : a ∈ S) (hz : ∃ z ∈ S, z ≠ a) :
    Aperiodic (redSupp S a (span S a)) (redLaw p a (span S a)) := by
  intro e he
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have key : ∀ z ∈ S, e * d ∣ z - a := by
    intro z hz
    have hy : (z - a) / d ∈ redSupp S a d := Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have hy0 : (0:ℤ) ∈ redSupp S a d := Finset.mem_image.mpr ⟨a, ha, by simp⟩
    have h1 : redLaw p a d ((z - a) / d) ≠ 0 := by
      unfold redLaw
      rw [show a + d * ((z - a) / d) = z by have := Int.mul_ediv_cancel' (hdiv z hz); omega]
      exact hS z hz
    have h2 : redLaw p a d 0 ≠ 0 := by unfold redLaw; simpa using hS a ha
    have := he _ hy h1 _ hy0 h2
    obtain ⟨c, hc⟩ := this
    have e1 : z - a = d * ((z - a) / d) := (Int.mul_ediv_cancel' (hdiv z hz)).symm
    refine ⟨c, ?_⟩
    rw [e1]; simp only [sub_zero] at hc; rw [hc]; ring
  have h3 : e * d ∣ S.gcd (fun z => z - a) := Finset.dvd_gcd key
  have h4 : e * d ∣ d := by
    refine h3.trans ?_
    unfold span at hd; rw [hd]
    exact (dvd_abs _ _).mpr dvd_rfl
  obtain ⟨c, hc⟩ := h4
  have : e * c = 1 := by
    have : d * (e * c) = d * 1 := by rw [mul_one]; nth_rewrite 2 [hc]; ring
    exact mul_left_cancel₀ hd0 this
  exact IsUnit.of_mul_eq_one c this

end
end JeffriesDiceTournaments.Ties
