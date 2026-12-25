import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Jeffries dice ties: the kernel in the coordinate

Pointwise identities for the substitution `v = w u` with local inverse `s`, along the
path `u = iθ`: `inverse_deriv_mul` (`s'(w u) w'(u) = 1`), `kernel_identity`
(`(K(s v) s'(v)) (w'(u) i) = K(iθ) i`), `hasDerivAt_path`.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- The chain-rule consequence of `s (w u) = u` near `u`: `s'(w u) * w'(u) = 1`. -/
theorem inverse_deriv_mul {w s : ℂ → ℂ} {u w' s' : ℂ} (hw : HasDerivAt w w' u)
    (hs : HasDerivAt s s' (w u)) (hinv : ∀ᶠ x in 𝓝 u, s (w x) = x) : s' * w' = 1 := by
  have h1 : HasDerivAt (s ∘ w) (w' * s') u := hs.scomp u hw
  have h2 : HasDerivAt (fun x : ℂ => x) 1 u := hasDerivAt_id u
  have h3 : HasDerivAt (s ∘ w) 1 u := h2.congr_of_eventuallyEq (by
    filter_upwards [hinv] with x hx using hx)
  rw [mul_comm]; exact h1.unique h3

/-- Pointwise kernel identity along the path `θ ↦ w (i θ)`:
`G(v(θ)) v'(θ) = K(iθ) · i` for `G v = K (s v) * s' v`. -/
theorem kernel_identity {w s : ℂ → ℂ} {K : ℂ → ℂ} {θ : ℝ} {w' s' : ℂ}
    (hw : HasDerivAt w w' (θ * I)) (hs : HasDerivAt s s' (w (θ * I)))
    (hinv : ∀ᶠ x in 𝓝 ((θ:ℂ) * I), s (w x) = x) (hinv0 : s (w (θ * I)) = θ * I) :
    (K (s (w (θ * I))) * s') * (w' * I) = K (θ * I) * I := by
  have := inverse_deriv_mul hw hs hinv
  rw [hinv0]
  linear_combination (K (θ * I) * I) * this

/-- Path derivative of `v(θ) = w (i θ)`. -/
theorem hasDerivAt_path {w : ℂ → ℂ} {w' : ℂ} {θ : ℝ} (hw : HasDerivAt w w' (θ * I)) :
    HasDerivAt (fun t : ℝ => w (t * I)) (w' * I) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  exact (hw.scomp θ h1).congr_deriv (by rw [smul_eq_mul, mul_comm])

end JeffriesDiceTournaments.Ties
