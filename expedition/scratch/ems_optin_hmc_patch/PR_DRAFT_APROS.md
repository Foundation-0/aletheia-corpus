# Staged Local PR Draft (`energy-based-model/ems`, Apache-2.0 — DO NOT OPEN WITHOUT PI SIGN-OFF)

## Title
Add opt-in `detailed_balance=False` flag for time-reversible persistent HMC momentum negation

## Body (`apros` composed technical register — 0 internal IDs, 0 host paths)
In `reasoning/samplers.py` and `planning/ired-eqm/samplers.py` (`HMC.step`), persistent HMC keeps the post-leapfrog proposal momentum when a Metropolis–Hastings proposal is rejected. As noted in the paper appendix (`arXiv:2612.07853`), that search variant was intentionally evaluated for finite-budget optimisation rather than exact stationary sampling.

For downstream users who want the persistent HMC sampler to satisfy detailed balance and converge to the exact Gibbs distribution $\pi(x) \propto \exp(-E(x))$ (Horowitz 1991; Neal 2011), rejecting a proposal requires restoring and negating the pre-leapfrog momentum (`self.p = -p_init`).

This small, backward-compatible patch adds an opt-in config flag `detailed_balance: bool = False` (defaulting to `False` via `getattr(config, "detailed_balance", False)` so existing configs and reported search results remain bit-for-bit unchanged):

- When `detailed_balance=False` (default): behaviour is identical to current `main`.
- When `detailed_balance=True` with `persistent=True`: `p_init` is cloned prior to the leapfrog integration and negated on rejection (`self.p = accept * self.p + (1 - accept) * (-p_init)`), giving exact Hamiltonian conservation on rejection (`dH_rej = 0`) and unbiased stationary variance on 1D quadratic Gibbs sanity checks.
