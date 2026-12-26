## Summary

Two study directories.

1. `studies/post-abc-frontier-atlas/` — a map of what is more reachable after the December 2026 Lean proofs, with nine strategies and three worked items. Start with its `README.md`, then `STRATEGIES.md`.
2. `studies/erdos-373-artin-closures/` — six statements that Formal Conjectures marks open, obtained by composing public Lean proofs written by other people. No new mathematics.

## `studies/erdos-373-artin-closures/`

| Statement (Formal Conjectures name) | Composed from |
|---|---|
| `Erdos373.erdos_373` | upstream abc (`lsernau/abc-lean` at `6b1a33c`) and "abc implies Erdős 373" (`markprizmic1-source/erdos373-abc-lean` at `7645045`, MIT) |
| `artin_primitive_roots.parts.i`, `.parts.ii`, and the two odd-power variants | upstream extended Riemann hypothesis and Hooley's theorem (`ChironTheCentaur/formal-conjectures-proofs` at `4f4dc23`, Apache-2.0) |
| `Catalan.pillais_conjecture` | **already in this repository in a stronger form**: `weighted_pillai_explicit_bound` (`effective-abc-bounds`, now also `abc-improved`) bounds every solution. `PillaiEffective.lean` puts that theorem in the Formal Conjectures form, with the bound `exp(36 · 2^(2^149)) · (a·b·c)^42`. `PillaiClosure.lean` is a second route via upstream `Theorems.pillai`, without a bound. I found the sibling theorem only after the default branch was merged into this branch. |

What this PR adds for them: the compositions; `HooleyHypothesis a` for every `a` from the upstream theorem; a five-line patch porting the Hooley proof from Lean 4.35.0 to 4.36.0; and statement checks against definitions copied from Formal Conjectures at `b160bce`.

Evidence: one local build of all six modules, axioms `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` exits 0 on each module with an unlimited stack (it crashes with the default stack on the three that import upstream). Output and digests are in `BUILD_RECEIPT.txt`.

## `studies/post-abc-frontier-atlas/`

| File | Content | Checked how |
|---|---|---|
| `STRATEGIES.md` | Nine attack plans, each with a first step and a kill test | reading |
| `ATLAS.md` | About 60 targets in four tiers | per-row provenance tags; `recall` rows are from memory |
| `FC_COMPOSITIONS.md` | Open statements in Formal Conjectures reconciled against the release, this repository's merged studies and upstream | read against the sources |
| `CURVES_SHORT_CERTIFICATES.md` | Conditional on the upstream effective Siegel theorem: two-variable Diophantine equations over ℤ are decidable; integer points on curves have polynomial bit-length | written proof; **not machine-checked** |
| `PRIZE_LADDER.md`, `ladder.py`, `CERT.json` | How small an abc constant must be to settle Waring's `g(k)` and Brocard against published search limits | the script checks the arithmetic only (17 exact checks) |
| `lean/MahlerWaring.lean` | The arithmetic condition `3^k mod 2^k + ⌊3^k/2^k⌋ ≤ 2^k` for every `k ≥ 2^(2^113+6)`, from abc in the upstream shape | built and replayed in CI |
| `lean/MahlerWaringBridge.lean` | The same with the hypothesis discharged by `Theorems.abc_explicit` | local build, `lean/BUILD_RECEIPT.txt` |
| `LEDGER.md`, `portals.json` | Sources, toolbox, what is already taken; 16 targets in the `aletheia.frontier_portal.v1` schema | read from sources; schema-valid |

## Limits

- Everything that uses `lsernau/abc-lean` or either conditional proof is exactly as strong as that code. None of it was audited here.
- The upstream-dependent Lean modules were built once, on one machine. CI builds only the Mathlib-only modules (`MahlerWaring`, `Erdos373Conditional`).
- The new CI job compiles the `Erdos373Abc` package, third-party code pinned by commit. I read it for build-time code execution and found none; reviewers may prefer not to compile third-party code in CI, in which case the job can be dropped without affecting the study.
- The comparison with Formal Conjectures is against definitions copied by hand; Formal Conjectures itself (Lean 4.34.1) was not built.
- Neither closure is effective: no bound on `n` for Erdős 373, no rate for the Artin densities.
- Novelty N0. Short searches only. No claim of priority.
- An earlier draft of the atlas listed as new several closures that already existed in the release and in `studies/abc-erdos-closures`. That is corrected in `FC_COMPOSITIONS.md`, which says so.

## Test plan

- [x] `sha256sum -c SHA256SUMS` in both directories
- [x] `ladder.py --check` in three interpreter modes
- [x] `lake build` of every Lean target in both packages, locally
- [x] `leanchecker` on the six modules of `erdos-373-artin-closures`, locally
- [ ] CI: no result on the current head. Most of this repository's workflows were disabled at 23:37 UTC on 19 December and the runs in flight were cancelled. Before that, `conditional-module` passed once on `00b9a43`; `lean-mathlib-only` has never completed
- [ ] A person reads `CURVES_SHORT_CERTIFICATES.md`
- [ ] Someone else reruns the upstream-dependent builds

AI-assisted; no person has reviewed either study.

https://claude.ai/code/session_012tWK9XrZjnq48oGEmYdQAs

---
_Generated by [Claude Code](https://claude.ai/code)_