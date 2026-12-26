# Palomar Submission Sheet: Erdős #311, the rate bound 0.81272134509199892 and the six-form barrier

Copy-paste fields for `submit.palomar-registry.org`. **Not submitted.** Raz submits from the UI.

| Field | Value |
|---|---|
| Repository | `https://github.com/Foundation-0/math0` |
| Branch | `palomar/erdos-311-record` |
| **Commit** | `e9a07b442ea51b2fec3f034358186929c5d9e675` |
| Project directory | `studies/erdos-311-record` |
| Comparator configuration | `studies/erdos-311-record/comparator.json` |
| Formalization metadata | `studies/erdos-311-record/formalization.yaml` |
| Lean toolchain | `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lake-manifest.json`) |
| Existing Palomar ID | none (new submission) |
| Your relationship | I am a responsible author or maintainer |
| Licence | Apache-2.0 |
| Preflight run on this commit | Check `Foundation-0/math0` Actions for branch `palomar/erdos-311-record` (`e9a07b442ea51b2fec3f034358186929c5d9e675`) |

## Title

```text
Erdős Problem 311: the Rate Bound 0.81272134509199892, the Six-Form Barrier, and Rare Small Errors
```

## Abstract / Notes (one paragraph, copy verbatim)

```text
For N >= 1 let delta(N) be the least nonzero value of |1 - sum_{n in A} 1/n| over A ⊆ {1, ..., N}, and c_* = liminf (-log delta(N))/N. Erdős problem 311 asks whether (-log delta(N))/N converges to a constant in (0, 1); it remains open and nothing here decides it. A paper proof (Foundation-0/math0#185) shows c_* < 0.81272134509199892, about 2.164e-5 below the (sqrt(25849) - 73)/108 = 0.8127429817... of the manuscript iis:2612.01445, by following each prime p in (N/3, N] through one label word across an irregular sequence of records and averaging six weighted integer forms in consecutive record errors; a seven-word dual witness shows that this method cannot pass 0.8127213450919989. This Lean 4.33.1 and Mathlib package proves 72 theorems with no sorry and only propext, Classical.choice and Quot.sound, and the comparator audits twelve of them: the finite arithmetic of reciprocal subset sums (the lcm gap, the equivalence of the two usual definitions of delta, weighted prime-saving products, Sawin's three-factor product); the endpoint c < 0.81272134509199892 from limiting counts of legal prime paths at a record ratio in [1.075, 1.077] (Peel.limit_record), with every path minimum and the crossing checked by kernel evaluation of integer polynomial certificates; the dual witness, its strict shortfall for every nonempty list of the six forms, and an infinite label continuation avoiding all six cancellations modulo every prime above 22; and, given the two prime number theorem limits as an explicit hypothesis, upper density at most 4 alpha (0 <= alpha < 1/6) for cutoffs with a nonzero error at most exp(-(1 - alpha) n), whence delta(n) > exp(-9n/10) on a set of lower density at least 3/5. That actual reciprocal subsets supply the path counts (record extraction, the prime number theorem and a shift estimate), the 655-record integer product and the converse -log delta(N) >= (1 - o(1)) N/b(N) are paper proofs with exact-arithmetic checks and are not formalised. Ahraz Arifuddin chose the problem, directed the research and its scope, and is the sole human author and maintainer; the arguments, certificates, oracles and original Lean proofs were produced in OpenAI Codex CLI sessions (gpt-6.3-astra) under his direction, and Claude Opus 5.5 (Claude Code) audited them in two blinded referee passes and built this package. Correctness rests on the Lean kernel, comparator and leanchecker --fresh. No human refereeing yet.
```

## Comparator targets (12, all in `comparator.json`)

| Group | Declarations | Statement | Axioms |
|---|---|---|---|
| Finite arithmetic | `Gap311.gap_lower`, `threshold_iff`, `weighted_spacing`, `three_factor` | lcm gap $1/\mathrm{lcm}(1..N)\le\lvert\mathrm{err}\,A\rvert$; the two definitions of $\delta$ agree; prime-saving products; Sawin's three factors | `propext`, `Classical.choice`, `Quot.sound` |
| Endpoint | `Peel.endpoint`, `Peel.record_bound`, `Peel.limit_record` | $c<0.81272134509199892$ on $q\in[1.075,1.077]$, from a finite profile and from limiting crossing counts | `propext`, `Classical.choice`, `Quot.sound` |
| Dual barrier | `Dual311.valid`, `phases`, `obstruction` | seven-word witness legal with exact moments; strict shortfall at $c=0.8127213450919989$ for every nonempty list of the six forms | `propext` |
| Continuation | `Dual311.extension` | infinite label continuation avoiding all six cancellations mod every $p>22$ | `propext`, `Quot.sound` |
| Density | `Frequent.unsigned_density` | upper density $\le4\alpha$, $0\le\alpha<1/6$, under `Frequent.PrimeLimits` | `propext`, `Classical.choice`, `Quot.sound` |

`permitted_axioms`: `["propext", "Classical.choice", "Quot.sound"]`. The other 60 theorems are supporting lemmas, all audited by `#print axioms` in `scripts/check.sh` (list in `scripts/theorems.txt`). No `sorry`, `admit`, `native_decide` or custom axiom. `Challenge.lean` begins with `Erdos311/Defs.lean` byte for byte, then the twelve statements with `sorry`.

The modules also contain `Frequent.signed_density` (upper density $6\alpha$ for the lcm-threshold variant of #317). It is **not** a comparator target and is not claimed as new: the same estimate is in open PR math0#165, and the README and `formalization.yaml` say so.

## AI provenance (as in `formalization.yaml`, `automation.methods`)

| method | models | framework | role |
|---|---|---|---|
| `agent` | `gpt-6.3-astra` | OpenAI Codex CLI | paper proof arguments, certificates, the two exact oracles and runners, original Lean proofs of all 72 theorems in four Lake projects, under the author's direction |
| `agent` | `claude-opus-5-5` | Claude Code | two blinded referee audits (no critical gaps), packaging of math0#185, this package (shared definitions into `Erdos311/Defs.lean`, Challenge/Solution, kernel parity check, `check.sh`, README, metadata) |

`review.status`: `agent-reviewed`. Sources: the paper proof (type `manuscript`, relationship `formalizes`, math0#185 at `b6c35d7`), plus erdosproblems.com/311 (background), iis:2612.01445 and iis:2612.00594 (background, not independently audited), Sawin's forum post 7308 (`adapts`), and the prime number theorem (folklore, background). The source type was changed from `original-proof` to `manuscript` before the first push: Palomar's `load_formalization_metadata` at pipeline commit `e54accd` rejects `original-proof` with `relationship: formalizes`, the same error that failed the first #1082 commit. The committed file passes that loader locally.

## Reproduction

```bash
git clone --branch palomar/erdos-311-record https://github.com/Foundation-0/math0.git
cd math0/studies/erdos-311-record
git checkout e9a07b442ea51b2fec3f034358186929c5d9e675
scripts/check.sh          # cache get, build, hygiene, Defs identity, 72-theorem axiom audit, kernel parity, leanchecker --fresh, oracles x3 modes, SHA256SUMS
scripts/check.sh --quick  # the same without the leanchecker replay of Mathlib
```

## Verification receipt (local, Lean 4.33.1 + Mathlib, 18 December 2026)

| Check | Result |
|---|---|
| `lake build` | exit 0 (1964 jobs). Only warnings: the 12 intended `sorry`s in `Challenge.lean` |
| Challenge ↔ Solution | PARITY PASS: 12 statements and 88 local dependencies identical (type, universe params, kind, value) |
| `#print axioms` | 72/72 theorems within the standard three; all 423 declarations under `Erdos311.*` likewise |
| `leanchecker --fresh` | Solution exit 0 (197 s), Challenge exit 0 (172 s), Mathlib replayed with them |
| Exact oracles | `verification/record/verify.py`: `oracle_a.py`, `oracle_b.py` PASS, 66/66 controls rejected per mode, plus both finite products; `verification/dual/verify_dual.py`: `by_integer.py`, `by_fraction.py` PASS, 63/63 per mode. Modes `-I -B`, `-I -O -B`, `-I -B -W error` (3/3), 0 bare `assert`, integers and `Fraction` only, 0 `__pycache__` |
| `sha256sum -c SHA256SUMS` | exit 0 (31 files) |
| `aletheia audit-check --safety-scan` | PASS on the clean tree (33 files, 0 leaks, 0 symlinks) |
| Hygiene | 0 internal IDs, 0 host paths, 0 `Co-Authored-By`; #317 appears only as a disclaimer |
| `formalization.yaml` | passes Palomar's `submission_contract.load_formalization_metadata` (pipeline `e54accd`) |

## Before pressing submit

- Confirm the human-role sentence ("chose the problem, directed the research and its scope") is how you want it. It deliberately does not claim line-by-line human review.
- Palomar registers the Lean statements, and `Peel.limit_record` is conditional on `Peel.Counts`, which the paper proof (not Lean) derives from actual reciprocal subsets. The abstract says so; do not shorten it into "Lean proves $c_*<0.8127\ldots$".
- The comparison constant is from an unrefereed manuscript that was not independently audited.
- The branch CI runs `check.sh --quick` (no Mathlib kernel replay) to stay inside a GitHub runner's time budget; `leanchecker --fresh` was run locally and Palomar's own pipeline replays the kernel.
