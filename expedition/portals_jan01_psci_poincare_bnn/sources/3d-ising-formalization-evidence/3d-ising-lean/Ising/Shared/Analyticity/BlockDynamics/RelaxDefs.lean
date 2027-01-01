import Ising.Shared.Analyticity.BlockDynamics.DynProb

/-!
# Stage D of the Ott route: disagreement probabilities (definitions)

For the two local chains `X^{R,±}` on `R ⊆ Λ` started at time `t₀`:

* `ottRelax_rho β Λ R l S T t₀ t u`: the probability `ρ_t(u)` that they disagree at the site `u` at
  time `t` (coin parameter `ottConst_q l`);
* `ottRelax_block Λ l w`: the block `Q_w = B_l(w) ∩ Λ`, and `ottRelax_closure Λ l w`: its closure
  `Q_w ∪ ∂Q_w` in `Λ`;
* `ottRelax_actProb Λ l w`: the probability `q_w = q (1 - q)^{n_w}` that the centre `w` is active
  at a given step, `n_w` being the number of other centres within sup-distance `2 l + 2`.
-/

namespace Ising3D

/-- `ρ_t(u)`: the probability that the local chains `X^{R,+}_{t₀,t}` and `X^{R,-}_{t₀,t}` differ at
the site `u`. -/
noncomputable def ottRelax_rho (β : ℝ) (Λ R : Finset Site) (l S T t₀ t : ℕ) (u : Site) : ℝ :=
  ottProb_prob β (ottConst_q l) Λ l S T fun ω ↦
    ¬(u ∈ ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t ↔
      u ∈ ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t)

/-- The block `Q_w = B_l(w) ∩ Λ` of the centre `w`. -/
def ottRelax_block (Λ : Finset Site) (l : ℕ) (w : Site) : Finset Site :=
  Λ ∩ ottBlock_ball w l

/-- The closure `Q_w ∪ ∂Q_w` of the block of `w` in `Λ`. -/
def ottRelax_closure (Λ : Finset Site) (l : ℕ) (w : Site) : Finset Site :=
  ottRelax_block Λ l w ∪ ottBlock_bdry Λ (ottRelax_block Λ l w)

/-- `q_w = q (1 - q)^{n_w}`: the probability that the centre `w` is active at a given step, where
`n_w + 1` is the number of centres of `Λ` within sup-distance `2 l + 2` of `w` (including `w`). -/
noncomputable def ottRelax_actProb (Λ : Finset Site) (l : ℕ) (w : Site) : ℝ :=
  ottConst_q l *
    (1 - ottConst_q l) ^ ((ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2)).card - 1)

end Ising3D
