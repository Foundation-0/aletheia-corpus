TITLE: fix(Wikipedia/ModularityConjecture): use cusp width 1 and minimal-model L-function coefficients

---

<details>
<summary>🤖 AI-assisted PR description draft for human review</summary>

`qExpansion N` uses the wrong width at infinity for `Γ₀(N)`: for `N > 1` its first coefficient is zero, while at `N = 1` the space `S₂(SL₂(ℤ))` is zero. The normalisation condition therefore makes the existing `modularityConjecture E` false for every elliptic curve over `ℚ`. This changes the expansion to `qExpansion 1` and adds a check that it recovers the cusp form.

The raw `E.ap p` also depends on the chosen Weierstrass equation, not just its `ℚ`-isomorphism class. For the discriminant-37 curve, `E.ap 2 = -2` and `E.ap 3 = -3`; after a rational rescaling, both are `0`. The comparison now uses Mathlib's `E.LFunction p`, defined using local minimal models. It remains restricted to primes away from the unspecified modular level; the conductor is not defined here. The existing theorem retains its proof placeholder.

The cusp-width correction was previously proposed by @Deicyde in #5519 and @Diuven in #10567. If this PR supersedes theirs, their authorship is preserved in the commit's `Co-authored-by:` trailers.

Checks passed: `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture FormalConjectures.Wikipedia.SatoTateConjecture`, `lake --wfail test`, the CI build wrapper for `FormalConjecturesForMathlib` and `FormalConjecturesUtil`, 48 Python script tests, 6 Python site tests, `actionlint`, the copyright checker and the configured Lean linters. `git diff --check` also passed.

AI assistance was used to investigate the defects and implement the change; Codex was used for commit preparation and this PR draft. The submitter should identify any other tools used and their roles, and review and understand the change before submission.

</details>
