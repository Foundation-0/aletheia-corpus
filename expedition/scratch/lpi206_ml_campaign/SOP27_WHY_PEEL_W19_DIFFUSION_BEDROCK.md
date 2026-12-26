# SOP-27 Why-Peel — W19: Why diffusion *feels* mathematically closer to reality than left-to-right generation, and where it breaks

Question (PI): *"Mathematically, diffusion feels closer to the mathematical nature of reality."*
This document peels that sentence to bedrock. No poetry survives without an exact operator or an
explicit obstruction. The exact operator checks quoted here are from
`scripts/verify_diffusion_operators.py` (159 exact `Fraction` checks, 3× byte-identical stdout).

## Peel 0 — the sentence as stated

> "Diffusion is closer to reality because it is noisy and iterative."

Strip the aesthetic. The mathematical content is:

1. a **known forward channel** `x_t = α_t x_0 + σ_t ε` (Gaussian, explicitly invertible in distribution);
2. a **conditional-expectation denoiser** `E[x_0 | x_t]`;
3. a **time-indexed family of marginals** `p_t` obeying Fokker–Planck;
4. a **bidirectional factor graph** over positions for discrete data.

Autoregressive (AR) generation has none of 1–3 but has an exact chain rule. So the comparison is
not "reality vs. artificial". It is "iterative Bayesian inversion of a stochastic process" vs.
"one-pass triangular factorization". Both are exact factorizations of the same `p(x)`.

## Peel 1 — "noise is like nature" → REJECTED as stated

Noise is not evidence of realism. A Gaussian channel is a *modeling choice*, and `σ_t` is a knob.
The exact content is that the Gaussian channel has a closed-form Bayes posterior (Theorem D1).
An AR model can also inject noise at every step (any sampling temperature, any diffusion head) and
a diffusion model can be run fully deterministically through the probability-flow ODE. Noise is
not the discriminator.

## Peel 2 — "iteration can revise, AR cannot" → PARTLY REAL, needs the exact operator

This is the first peel that survives. The exact statement is:

- Diffusion computes a **sequence of conditional expectations** `E[x_0 | x_t]` as `t` falls.
  Each is an `L²` projection onto a shrinking information set, and the whole family is the
  Bayesian smoothing recursion of a Markov semigroup. Time marginalization is exactly a **Schur
  complement** of the joint precision (D4: the `(0,2)` block of the 3-step precision is exactly `0`,
  and the composed two-step kernel equals the direct kernel).
- The **probability-flow ODE** has the same marginals as the reverse SDE (D5: the Gaussian
  covariance solves the Fokker–Planck/Lyapunov equation exactly). So there is a deterministic,
  invertible transport between noise and data.
- AR generation is also invertible in principle (each token map is a location-scale/softmax
  transport), but its conditioning set only **grows**: once a token is committed it is never
  revisited. There is no re-projection onto later constraints.

So "can revise" is real, and its exact name is *successive projection onto a nested family of
conditioning σ-algebras*, not "noise".

## Peel 3 — "diffusion is more parallel, AR is sequential" → BASIS SWAP, not bedrock

This dies under the basis swap:

- **Block diffusion** (BD3LM) interpolates exactly between AR (`block = 1`) and full diffusion
  (`block = T`). The family is continuous; "parallel vs. sequential" is one parameter, not an ontology.
- **SDAR** explicitly combines AR and diffusion (README: "Synergy of Diffusion and AutoRegression").
- **DiffuCoder / Dream / LLaDA** are all bidirectional-attention masked-diffusion transformers whose
  per-token readout is still a softmax over the vocabulary, exactly like AR.

The real asymmetry is **compute**, not parallelism: diffusion spends `T` full-sequence forwards
per generated sequence, AR spends `T` token forwards with a KV cache. Diffusion buys revision with
compute. That is an exact tradeoff, not a metaphysical one.

## Peel 4 — the exact mathematical bridge (what actually survives)

| Claim | Exact content | Status |
|---|---|---|
| Tweedie denoiser = Tikhonov resolvent | `αΣ(α²Σ+σ²I)⁻¹ = α⁻¹(Σ+λI)⁻¹Σ`, `λ = σ²/α²` | **PROVED exact-Q** (D1, 109 checks, 3 SPD priors incl. non-diagonal 4×4) |
| RMSNorm Jacobian = Woodbury resolvent | `ρ⁻¹(I+xxᵀ/(dε))⁻¹ = ρ⁻¹(I−xxᵀ/(dρ²))`, `ρ² = ‖x‖²/d+ε` | **PROVED exact-Q** (D2) |
| Radial annihilation | `ε→0`: `Px = 0`, `P² = P`; exact `ε>0`: `Px = (ε/ρ²)x` | **PROVED exact-Q** (D2) |
| SNR is a coarse-to-fine path | `λ(t)=σ²/α²` strictly increasing; `f_i = s_i/(s_i+λ)` strictly decreasing in `λ`; half-power set `= {s_i ≥ λ}` nested | **PROVED exact-Q** (D3, 11 checks) |
| Time marginalization = Schur complement | 3-step Markov joint precision `(0,2)` block `= 0`; composed kernel `=` direct kernel | **PROVED exact-Q** (D4) |
| Probability-flow ODE conserves marginals | `AC+CAᵀ = 2fC+g²I`; equilibrium stationary | **PROVED exact-Q** (D5) |
| Softmax–Hellinger curvature `= ¼` Fisher | `g_H = ¼ g_F` for all tangent `v`; kernel `span{1}`; linear velocity readout has Hessian `0` | **PROVED exact-Q** (D6, 11 checks) |

The ¼ is not a convention: `H²(p,q) = 1 − Σ√(p_i q_i)` has Hessian `¼ diag(1/p)` on the simplex,
which is exactly `¼` of the Fisher metric. The continuous DiT/SiT velocity readout is linear, so its
Hessian is identically zero. **This is the exact discriminator** between RMSNorm geometry (rank-one
resolvent, radial shrinkage/annihilation) and Softmax–Fisher geometry (rank `d−1`, curvature `¼`):
probe the readout Hessian. Zero ⇒ continuous velocity head. `¼F` ⇒ softmax–Hellinger head.

## Peel 5 — bedrock and the honest obstructions

**Certified bedrock (T4):**

- The Gaussian channel posterior is exactly the Woodbury–Tikhonov resolvent with `λ = σ²/α²`
  playing the role of a continuous regularization path. This is a theorem, not an analogy.
- The Markov time marginal is exactly a Schur complement; the probability-flow ODE preserves
  marginals exactly.
- The softmax–Hellinger curvature factor is exactly `¼`; the linear velocity readout curvature is
  exactly `0`.
- Diffusion and AR are both exact factorizations of `p(x)`; the difference is the factorization
  order, the conditioning set (nested vs. growing), and the compute profile (`T` full forwards vs.
  `T` cached forwards).

**Open boundary (not bedrock, honestly unresolved):**

1. **Non-Gaussian data.** For a multi-modal `p_0`, the true score `∇log p_t` is nonlinear and the
   resolvent holds only locally (score Jacobian / Laplace approximation). Exact witness (D8): the
   quartic potential `V=x⁴/4` gives Laplace slope `−3σ²x² = −3/4` at `x=1, σ=1/2`, while any true
   posterior mean has derivative `Var/σ² > 0`. The approximation is provably invalid away from the mode.
2. **Discrete symbolic data.** There is no continuous score for tokens. Masked diffusion uses
   ratios/ELBO, and parallel unmasking factorizes conditionals across positions. Exact witness (D7):
   the XOR coupling has covariance `1/4`, `χ² = 1`, `TV = 1/2` against the product of marginals.
   This correlation error is precisely why the AR chain rule exists: it is exact by construction.
3. **"Closer to reality" is not a mathematical predicate.** Physics supplies Fokker–Planck and
   reversibility as *model* statements; they do not certify that diffusion has a better inductive
   bias on language or arithmetic. That is an empirical, matched-compute question.

## T1–T4 sieve verdict

- **T1 (definitional restatement?)** The "reality" sentence is aesthetic. Peeled content is real but
  it is a statement about *representation and revision*, not about truth.
- **T2 (basis/metric swap?)** "Parallel vs. sequential" dies: block diffusion interpolates the whole
  family. "Noise" dies: both families can be stochastic or deterministic. Survives only the exact
  resolvent/Schur/Fisher statements.
- **T3 (dual/inversion flip?)** The dual claim ("AR is closer to reality because it is causal and
  irreversible, like thermodynamics") is equally defensible. Both directions survive ⇒ the original
  sentence is not falsifiable as stated. The falsifiable replacement is the matched-compute NLL /
  arithmetic-accuracy comparison in Exp. 2.
- **T4 (certified vs. open).** Certified: the seven exact operator statements in the table.
  Open: global score nonlinearity, discrete bridging, empirical matched-compute quality.

## One-sentence bedrock

Diffusion is not "closer to reality"; it is **closer to a well-posed inverse problem** — a known
Gaussian channel, an exact spectral resolvent, a Markov semigroup whose time marginal is a Schur
complement, and a readout whose curvature is exactly `¼` Fisher. AR is closer to a well-posed
**factorization** problem: exact chain rule, irreversible commit, KV-cache efficiency. Which
inductive bias wins on a given data manifold is an experiment, not a theorem.
