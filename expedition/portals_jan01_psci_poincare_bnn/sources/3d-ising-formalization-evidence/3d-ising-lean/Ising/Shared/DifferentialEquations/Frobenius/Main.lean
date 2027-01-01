import Ising.Shared.DifferentialEquations.Frobenius.Induction
import Ising.Shared.DifferentialEquations.Frobenius.Bridge

/-!
# The local expansion at a regular singular point with rational exponents (stage G)

`hasRationalLocalExpansion_of_regularSingular`: a real-analytic solution `g`, on `(a - ε, a)`,
of a differential equation `Σ_i c_i g^{(i)} = 0` with coefficients in `ℚ[X]` which is regular
singular at `a` with rational indicial roots is, to the left of `a`, a finite sum
`Σ (a - t)^λ log^k(a - t) h_{λ,k}(t)` with rational `λ` and `h_{λ,k}` analytic at `a`.

The proof is the assembly of the bridge to the `θ`-normal form in `s = a - t` (`frob_bridge`),
the induction on the order (`frobRatExp_of_frobThetaOp_eq_zero`) and the change of variable
(`hasRationalLocalExpansion_iff_frobRatExp`).
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **Stage G.** Let `q ≠ 0` be an operator in library format which is regular singular at the
real point `a` (Fuchs' criterion) and whose indicial polynomial at `a` has only rational
roots.  Then every function `g`, analytic on `(a - ε, a)` and annihilated by `q` there, has a
rational local expansion to the left of `a`. -/
theorem hasRationalLocalExpansion_of_regularSingular (q : ℕ →₀ ℚ[X]) (a : ℝ) (hq : q ≠ 0)
    (hreg : AckRegularSingularAt q (a : ℂ))
    (hrat : ∀ ρ ∈ (ackIndicialPoly q (a : ℂ)).roots, ∃ r : ℚ, (r : ℂ) = ρ)
    (g : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (hg : AnalyticOnNhd ℝ g (Set.Ioo (a - ε) a))
    (hode : ∀ t ∈ Set.Ioo (a - ε) a,
      ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval t * iteratedDeriv i g t = 0) :
    HasRationalLocalExpansion g a := by
  obtain ⟨m, R, hF, hop⟩ := frob_bridge q a hq hreg hrat
  rw [hasRationalLocalExpansion_iff_frobRatExp]
  refine frobRatExp_of_frobThetaOp_eq_zero (ackOrd q) m R hF ε (fun s ↦ g (a - s)) hε ?_
    (hop g ε hg hode)
  intro s hs
  have hmem : a - s ∈ Set.Ioo (a - ε) a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub : AnalyticAt ℝ (fun x : ℝ ↦ a - x) s := analyticAt_const.sub analyticAt_id
  exact AnalyticAt.comp_of_eq (hg _ hmem) hsub rfl

end Ising3D
