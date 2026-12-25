import Conjectures.JeffriesDiceTournaments.TiesTail

/-!
# Jeffries dice ties: reduction of the law to span one

`redLaw p a d y = p (a + d y)` on `redSupp S a d`; `E_reduce`:
`E S p n g = E (redSupp S a d) (redLaw p a d) n (fun m => g (n a + d m))` when `d ∣ z - a` on `S`.
Plus nonnegativity, support, total mass and mean of the reduced law.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- The reduced law of `Y = (X - a) / d`. -/
noncomputable def redLaw (p : ℤ → ℝ) (a d : ℤ) : ℤ → ℝ := fun y => p (a + d * y)

/-- Support of the reduced law. -/
def redSupp (S : Finset ℤ) (a d : ℤ) : Finset ℤ := S.image (fun z => (z - a) / d)

theorem E_reduce {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) (n : ℕ) :
    ∀ g : ℤ → ℝ, E S p n g = E (redSupp S a d) (redLaw p a d) n (fun m => g (n * a + d * m)) := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
      intro z hz z' hz' h
      have h1 := Int.ediv_mul_cancel (hdiv z hz)
      have h2 := Int.ediv_mul_cancel (hdiv z' hz')
      simp only at h
      rw [h] at h1
      omega
    unfold redSupp
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : a + d * ((z - a) / d) = z := by
      have := Int.mul_ediv_cancel' (hdiv z hz); omega
    unfold redLaw
    rw [hz', ih]
    congr 2
    funext m
    congr 1
    push_cast
    have : d * ((z - a) / d) = z - a := Int.mul_ediv_cancel' (hdiv z hz)
    nlinarith [this]


theorem redLaw_nonneg (hn : ∀ z, 0 ≤ p z) (a d : ℤ) (y : ℤ) : 0 ≤ redLaw p a d y := hn _

theorem redLaw_zero_outside {a d : ℤ} (hd : d ≠ 0)
    (hs : ∀ z ∉ S, p z = 0) (y : ℤ) (hy : y ∉ redSupp S a d) : redLaw p a d y = 0 := by
  unfold redLaw
  apply hs
  intro hz
  apply hy
  unfold redSupp
  refine Finset.mem_image.mpr ⟨a + d * y, hz, ?_⟩
  have : a + d * y - a = d * y := by ring
  rw [this, Int.mul_ediv_cancel_left _ hd]

theorem redLaw_sum {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) :
    ∑ y ∈ redSupp S a d, redLaw p a d y = ∑ z ∈ S, p z := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

theorem redLaw_mean {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) :
    ∑ y ∈ redSupp S a d, (y : ℝ) * redLaw p a d y =
      ∑ z ∈ S, (((z - a) / d : ℤ) : ℝ) * p z := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

end
end JeffriesDiceTournaments.Ties
