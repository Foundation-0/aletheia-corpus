# Palomar Submission Sheet: Erdős #1082, arithmetic core of $D(P) > 79n/234$

Copy-paste fields for `submit.palomar-registry.org`. **Not submitted.** Raz submits from the UI.

| Field                        | Value                                                           |
| ---------------------------- | --------------------------------------------------------------- |
| Repository                   | `https://github.com/Foundation-0/math0`                         |
| Branch                       | `palomar/erdos-1082-record`                                     |
| **Commit**                   | `e4c56f94a87f7b69da42b2fc5947c3e2b1f183e4`                      |
| Project directory            | `studies/erdos-1082-distinct-distances`                         |
| Comparator configuration     | `studies/erdos-1082-distinct-distances/comparator.json`         |
| Formalization metadata       | `studies/erdos-1082-distinct-distances/formalization.yaml`      |
| Lean toolchain               | `leanprover/lean4:v4.36.0` (core library only, no dependencies) |
| Existing Palomar ID          | none (new submission)                                           |
| Your relationship            | I am a responsible author or maintainer                         |
| Licence                      | Apache-2.0                                                      |
| Preflight run on this commit | https://github.com/Foundation-0/math0/actions/runs/50310230263  |

## Title

```text
Erdős Problem 1082: Arithmetic Core of the Bound D(P) > 79n/234
```

## Abstract / Notes (one paragraph, copy verbatim)

```text
For n >= 4 points in the plane with no three collinear, a written proof gives D(P) > 79n/234 (about 0.337607 n), improving the n/3 of Ágoston–Bhowmick without depending on any unrefereed preprint: Altman's hull inequality H <= 2k + 1 and the rounding 3k >= n + 1 are proved from scratch. The proof deletes a point farthest from the moving centroid, ties each isosceles base to radial variation through 2p·(x - y) = |x|² - |y|², and forces each deletion to consume a fixed share of a small excess budget. This package formalises the arithmetic layer in Lean 4.36.0 with the core library only: the scalar chain from the cleared inequalities (10)-(12) to the strict test (14) and the row charges (15) over any ordered commutative ring; the six terminal tables (160 entries), reduced in the kernel with no axioms; the prefix induction; and Tail.bound, which proves 79n < 234k from 3k >= n + 1 and the geometric premises Tail.inputs n k. It also certifies that the earlier scalar argument can never pass 36/107 (75 lower tests and a simultaneous witness at (107, 36)) and the tests for the affine refinement toward 106/315. The point-set geometry behind Tail.inputs is written mathematics and is not formalised; Challenge.lean states that premise explicitly. Ahraz Arifuddin chose the problem, directed the research and its scope, and is the sole human author and maintainer; the proofs, tables, oracles and original Lean files were produced in OpenAI Codex CLI sessions (gpt-6.3-astra) under his direction, and Claude Opus 5.5 (Claude Code) reviewed the written proofs adversarially and built this package. Correctness rests on the Lean kernel, comparator and leanchecker --fresh. No human refereeing yet.
```

## Theorem inventory (26, all in `comparator.json`)

| Group | Declarations | Statement | Axioms |
|---|---|---|---|
| Tail closure | `Erdos1082.Tail.bound` | `∀ n k, n+1 ≤ 3*k → inputs n k → 79*n < 234*k` | `propext`, `Classical.choice`, `Quot.sound` |
| Prefix induction | `Erdos1082.Tail.exclude` | `valid d n M xs = true → ¬ feasible d n M` | `propext`, `Quot.sound` |
| Terminal tables | `Erdos1082.Tail.pass1` … `pass6` | `valid d n M rowd = true` for d = 1…6 | none |
| Scalar chain | `Erdos1082.Scalar.weighted`, `reduce`, `monotone`, `shift`, `test`, `charge` | (10)–(12) ⇒ (13) ⇒ (14), charges (15) | `propext`, `Classical.choice`, `Quot.sound` |
| Ceiling 36/107 | `Erdos1082.Ceiling.pass110`, `pass113`, `pass217`, `pass500`, `dual` | lower tests and the (107, 36) witness | none |
| Affine 106/315 | `Erdos1082.Ceiling.affine107`, `affine211`, `affine214`, `affine800` | refined tests | none |
| Earlier projection | `Erdos1082.Projection.weighted`, `endpoint`, `reject` | baseline (2),(4),(5) ⇒ (6), endpoint, rejection | `propext`, `Classical.choice`, `Quot.sound` |

`permitted_axioms`: `["propext", "Classical.choice", "Quot.sound"]`. No `sorry`, `native_decide` or custom axiom. `Challenge.lean` imports nothing, and its 147-line definition block is byte-identical to `Erdos1082/Defs.lean`.

## AI provenance (as in `formalization.yaml`, `automation.methods`)

| method | models | framework | role |
|---|---|---|---|
| `agent` | `gpt-6.3-astra` | OpenAI Codex CLI | written proofs, the six tables, the exact oracles and the original Lean files, under the author's direction (arguments not supplied in finished form) |
| `agent` | `claude-opus-5-5` | Claude Code | blinded adversarial reviews of the earlier and present proofs, packaging of math0#185, this package (module port, Challenge/Solution, check.sh, README, metadata) |

`review.status`: `self-assessed`. Sources: the written proof (type `manuscript`, relationship `formalizes`, math0#185 at `b6c35d7`), plus background entries for erdosproblems.com/1082, Ágoston–Bhowmick arXiv:2611.25148, Bhowmick hal-05864246 (credited, not retrieved, not relied on) and Altman 1972. Palomar's reusable preflight rejected the first commit `c51867b`, because `type: original-proof` with `relationship: formalizes` is reserved. `e4c56f9` fixes that, and the corrected file passes Palomar's `load_formalization_metadata` locally at pipeline commit `e54accd`.

## Reproduction

```bash
git clone --branch palomar/erdos-1082-record https://github.com/Foundation-0/math0.git
cd math0/studies/erdos-1082-distinct-distances
git checkout e4c56f94a87f7b69da42b2fc5947c3e2b1f183e4
scripts/check.sh          # build, hygiene, parity, axioms, leanchecker --fresh, oracles x3 modes
sha256sum -c SHA256SUMS
```

## Verification receipt (local, Lean 4.36.0, 18 December 2026)

| Check | Result |
|---|---|
| `lake build` | exit 0. Only warnings: the 26 intended `sorry`s in `Challenge.lean` |
| Challenge ↔ Solution | 46 constants (26 theorems, 17 definitions, 3 compiler-generated matchers) alpha-equivalent in type, level params and def value. Solution adds only 4 auto-generated equation lemmas |
| Name parity | Challenge.lean = Solution.lean = comparator.json = formalization.yaml (26) |
| `#print axioms` | 15 table theorems none; `Tail.exclude` `propext, Quot.sound`; the rest the standard three |
| `leanchecker --fresh` | Challenge, Solution, Erdos1082: exit 0 |
| Exact oracles | `rational.py`, `integer.py` byte-identical to `expected.log`; 166/166 mutations rejected per oracle; under `-I -B`, `-I -B -O`, `-I -B -W error` (3/3), 0 floats, 0 bare `assert`, 0 `__pycache__` |
| `sha256sum -c SHA256SUMS` | exit 0 (22 files) |
| `aletheia audit-check --safety-scan` | PASS on the clean tree (23 files) |
| Hygiene | 0 internal IDs, 0 host paths, 0 `Co-Authored-By` |
| `formalization.yaml` | valid against schema v0.4 and Palomar's `submission_contract.load_formalization_metadata` |

## Before pressing submit

- Confirm the human-role sentence ("chose the problem, directed the research and its scope") is how you want it. It deliberately does not claim line-by-line human review.
- The headline point-set theorem is **not** what Palomar will register. Palomar registers the Lean statements, and `Tail.bound` is conditional on `Tail.inputs`. The title and abstract say "arithmetic core" for that reason.
