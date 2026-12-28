# Blinded 7-Gate Audit — Sharp Lubell Forbidden-Triple Rigidity (PLAY2)

## VERDICT: PASS

R1 (leak/secret/internal-ID hits in `deliverable/`) = **0**. R2 (clean-build / leanchecker / axiom-audit failures) = **0**.

3RD_PARTY_CANDIDATE_VERDICT: **NEEDS_FIX** (see dedicated section — content is clean, but the file cannot be posted to `google-deepmind/formal-conjectures` as-is).

Audit date: 2026-12-28 (UTC). Auditor: independent adversarial verifier, blinded. All runs were read-only against `deliverable/`; every execution happened on copies under `/tmp`. `sha256sum -c SHA256SUMS` re-verified 29/29 OK after all runs.

| Gate | Result | Evidence |
|---|---|---|
| 1 — Manifest & file hygiene | PASS | `sha256sum -c`: 29/29 OK before and after; 1:1 census (30 files on disk − `SHA256SUMS` itself = 29 manifest entries); zero `.lake/`, `__pycache__`, `.pyc`, symlinks, weights |
| 2 — Leak / secret / host-path / internal-ID scan | PASS | 25 patterns, recursive, case-insensitive: zero hits. Literal `../` and em-dash re-verified with correct fixed-string semantics (see Auditor notes) |
| 3 — Prose gate (apros) | PASS | `verify_apros_gate.py --dupes --strict`: `README.md` PASS, `PR_BODY.md` PASS; 0 failures, 0 warnings each |
| 4 — Lean build, leanchecker, axioms, statement fidelity | PASS | `lake build --wfail` RC=0 (37 jobs) on a clean `/tmp` copy under `host_resource_guard --pool lean`; `leanchecker --fresh LubellRigidity` RC=0; forbidden-construct scan zero; independent `#print axioms` on all 15 headline/refuted theorems: only `[propext, Quot.sound]`; definitions and statements read in full and verified non-vacuous (details below) |
| 5 — Independent computational spot-check + R4 parity | PASS | From-scratch Python (no shared code): n=3: 30 legal / 0 above one / max 1; n=4: 374 / 6 / max 7/6; n=5: 11479 / 20 / max 11/10; above-one families are exactly the `F_M` (count `2^n−2n−2`); `F_M` weight `= 1+1/C(n,|M|)`. Deliverable scripts pass in all 3 R4 modes; 0 bare `assert`s; 0 `__pycache__` |
| 6 — Prior-art & scope honesty | PASS | All three cited repos confirmed live via `gh api`; prose explicitly disclaims first proof and hedges novelty claims |
| 7 — Cleanup & final re-verify | PASS | All `/tmp/audit_lubell_*` removed (including stale artifacts from a prior run); final `sha256sum -c` 29/29 OK; `deliverable/` untouched |

---

## Gate 4 detail (R2 = 0)

**Build.** Clean copy to `/tmp/audit_lubell_lean/` (deliverable untouched). `lake build --wfail` under `host_resource_guard.py --pool lean --exec`: **RC=0, "Build completed successfully (37 jobs)"**, no warnings (warningAsError is on in `lakefile.toml`). Toolchain `leanprover/lean4:v4.37.1` as pinned.

**leanchecker.** Import-graph analysis showed all 16 library modules are transitively imported from the root `LubellRigidity` (root → Parity → Part0–3 → ParityCheck + ParityData, etc.), so per instructions exactly one `leanchecker --fresh` run on the root was performed (under the same guard, via `lake env`): **RC=0, no output**. The oleans it relied on were produced minutes earlier by my own clean build from manifest-verified sources.

**Forbidden-construct scan (all `.lean`).** `sorry`: 0, `admit`: 0, command-position `axiom`/`unsafe`/`extern`: 0, `implemented_by`: 0, `native_decide`: 0, `Lean.ofReduceBool`: 0, `Lean.trustCompiler`: 0. The only textual hits for `axiom ` and `Classical.choice` are inside `/-! ... -/` doc comments in `Arith.lean`/`Main.lean` (documenting why the development avoids them) — verified by reading the context.

**Independent `#print axioms`** (my own file, not the deliverable's `AxiomAudit.lean`) on every headline theorem — `strong_lubell`, `lubell_gt_one_iff`, `lubell_famM`, `famM_injective`, `lubell_eq_max_iff`, `second_value`, `whole_lattice`, `weak_lubell`, `ramsey_number`, `noTriple_iff_weak_order` — and all 5 refuted variants — `not_tighter`, `not_attained_at_three`, `triple_condition_needed`, `threshold_exact`, `lubell_le_one_of_le_three`: every one reports **only `[propext, Quot.sound]`**. No `Classical.choice`, no `sorryAx`, no custom axioms. This matches `axiom_audit.txt`.

**Anti-vacuity / statement-fidelity audit (definitions read in full, not trusted from prose):**
- `Legal F` (`Layers.lean:14`): empty ∉ F ∧ full ∉ F ∧ ¬∃ A,B,C ∈ F with `Lt A B` (strict inclusion) and C incomparable to both A and B. This is exactly the "chain-plus-incomparable triple" of the source paper as described in PR #12705 ("no chain-plus-incomparable triple") — not a pairwise-incomparable condition, and not vacuous.
- `NoTriple` is the proven-equivalent positive form; `noTriple_iff_weak_order` shows it makes incomparability transitive (weak order), so legal families are stacks of antichain layers — a real mathematical hypothesis with real content.
- `lubell` (`Main.lean:98`): genuine Lubell weight `∑ 1/C(n,|X|)`, represented as exact natural-number fractions (`Frac` + `Rep (fact n)`), with `wt X = fact|X|·fact(n−|X|)`; comparisons by cross-multiplication. No rational-number or choice dependency.
- `famM M` (`Rigidity.lean:14`): singletons inside M ++ M :: cosingletons outside M — i.e. exactly "one-element subsets of M, M itself, and the (n−1)-sets containing M" as claimed. `famM_good` proves these families are legal under `2 ≤ |M|`, `|M|+2 ≤ n`, so the attainment/existence claims are non-vacuous; `rigidity` (weight > 1 ⇒ F = F_M) is the hard direction and is proved, not assumed.
- `strong_lubell` = `StrongLubell`: ∀ n ≥ 4, (∃ legal F attaining `1 + 1/C(n,2)`) ∧ (∀ legal F, weight ≤ `1 + 1/C(n,2)`) — matches Conjecture 1.5 as posed in `formal-conjectures` PR #12705 (`IsGreatest` formulation, verified file-by-file against the PR head SHA). `lubell_gt_one_iff` gives the full classification (weight > 1 iff F = F_M, `2≤|M|≤n−2`) for every n; `second_value` (n ≥ 6), `lubell_eq_max_iff` (|M| = 2 or n−2), `whole_lattice` (3 + 1/C(n,2) when empty/full allowed, stated over `NoTriple` only — consistent), `weak_lubell` (the paper's Theorem 1.7 bound 1 + 1/(n+2)), `ramsey_number` (k+2 iff n ≥ k+2) all read as substantive and correctly hypothesized. The 5 refuted variants are genuine counterexample theorems (e.g. `triple_condition_needed` exhibits `properSubs` with weight n−1 > 1 + 1/C(n,2); `threshold_exact` exhibits the singleton layer at weight exactly 1 that is not an F_M).

**Scheduling note:** the lean pool slot was held by an unrelated live expedition process (`opus56_eim1_cert_math0/work/tools/final.sh`) and later the heavy pool by a live GPU monitor job; I waited via the guard's `--wait-seconds` rather than bypassing the guard or killing other tenants' processes. This added ~8 minutes beyond the 12-minute target; no audit step was skipped or weakened as a result.

## Gate 5 detail

My independent script (`/tmp/audit_lubell_check.py`, written from the mathematical definitions, deleted after) enumerates legal families by DFS with hereditary pruning, cross-validated against full brute force over all `2^(2^n−2)` families for n = 3 and n = 4 (brute ≡ DFS on both). Results, matching the deliverable's `verifier_receipt.txt` exactly:

| n | legal families | weight > 1 | max weight | claimed |
|---|---|---|---|---|
| 3 | 30 | 0 | 1 | ≤ 1 ✓ |
| 4 | 374 | 6 | 7/6 = 1+1/C(4,2) | 1+1/C(n,2) ✓ |
| 5 | 11479 | 20 | 11/10 = 1+1/C(5,2) | 1+1/C(n,2) ✓ |

Additionally verified: the above-one families are **exactly** the `F_M` with `2≤|M|≤n−2` (set equality, count `2^n−2n−2` = 0/6/20), and each `F_M` has weight exactly `1 + 1/C(n,|M|)` (0 failures). (My first DFS draft undercounted triple orderings and disagreed with brute force; the bug was in my script, caught by the brute-force cross-check, fixed, and re-run to agreement — the deliverable was never implicated.)

R4 parity on a temp copy with `PYTHONDONTWRITEBYTECODE=1`: `src/verify_independent.py` → PASS and `src/test_tamper.py` → "24 alterations, 0 problems" in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`). Zero bare `assert` statements in both scripts (they use a `need()`/`CheckError` mechanism, so `-O` cannot silently disable checks). Zero `__pycache__`/`.pyc` produced; `deliverable/` confirmed clean afterwards.

## Gate 6 detail

README "Earlier work" and PR_BODY "What was known" credit all three prior efforts by name, link, and date; both explicitly state this is **not** a first proof ("neither the maximum nor its equality cases is a first proof here"; "This is not a first proof of the conjecture"). Novelty claims are scoped ("as far as a limited search on 28 December 2026 shows", "That search was limited and does not establish priority"). Live verification via `gh api`: `Matthew-Eucaristo/math-problems` exists and contains `problems/sharp-lubell-legal/` (README.md, Sharp.lean, verify.py); `Infinilux/xiaoti-kuangzuo` exists (created 2026-12-26); `LyLyTM/lubellposet-lab` exists (created 2026-12-23). What is claimed as new (full Init-only Lean proof about actual set families, the `lubell_gt_one_iff` classification, `second_value` for all n ≥ 6, `whole_lattice`, the refuted variants) is accurately described as such. Minor wording note (not a failure): PR_BODY says "Four false variants are refuted" while five refuted theorems exist — the n = 3 variant is discharged by two theorems (`not_attained_at_three`, `lubell_le_one_of_le_three`); README names all five.

---

## 3RD_PARTY_CANDIDATE_VERDICT: NEEDS_FIX

Scope: `held_candidate/Bridge.lean` + `NOTE.md`, intended for `google-deepmind/formal-conjectures` #12704 / PR #12705. Live state confirmed read-only via `gh api`: issue #12704 and PR #12705 are both **open**, authored by `MelQiao`; PR adds exactly one file, `FormalConjectures/Arxiv/2612.37543/LubellBound.lean` (53 lines, statement ends in `sorry` — normal for this statement-bank repo). `LICENSE` is Apache-2.0 (confirmed). Repo `lean-toolchain` pins **v4.36.0**.

**What passes:**
- `Bridge.lean` has zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`native_decide`.
- Zero leaks: full 25-pattern scan clean on `Bridge.lean` (no host paths, usernames, tokens, em dashes, internal IDs). The only internal reference in the directory is `NOTE.md:5` ("`../deliverable`") — `NOTE.md` is marked "HELD... For PI review only" and must not be posted.
- Statement fidelity: `Bridge.lean`'s `Legal` definition and its derived `strong_lubell` statement match PR #12705's `LubellBound.lean` **exactly** (compared against the PR head SHA file content). The bridge mathematics (Finset ↔ `Sub n` translation, `Frac` → ℚ valuation, `IsGreatest` derivation from the Init-only `strong_lubell`) read correctly.
- NOTE.md's Lean 4.36.0 target matches the repo's pinned toolchain (its "not checked against 4.37.1" caveat is moot for this repo).

**What blocks posting (remediation required):**
1. **Unresolvable import.** `Bridge.lean` does `import LubellRigidity.Main`, a module that does not exist inside `google-deepmind/formal-conjectures`; the file cannot compile as a repo file.
2. **Missing repo header conventions.** The PR's file carries the Apache license header, `module`, `public import FormalConjecturesUtil`, and `@[category research open, AMS 5]` attributes; `Bridge.lean` has none of these and instead ends with a `#print axioms` command, which is not the repo's file convention.
3. **CONTRIBUTING.md scope (the decisive blocker).** The repo's CONTRIBUTING.md states: "Longer proofs (i.e. more than 25-50 lines) are not to be included in this repository... we welcome you to host your proof in your own repository and link to it using the `formal_proof` mechanism", and for research problems the `formal_proof` link "should always link to a Palomar entry"; it also bars adding **solved** problems from arXiv to `FormalConjectures/Arxiv`. Conjecture 1.5 is solved (by this package and the prior repos), and `Bridge.lean` is a ~150-line proof — it is out of scope as a repository file regardless of formatting.
4. **Prior-art credit.** NOTE.md itself instructs that any external post must credit Matthew-Eucaristo/math-problems (2026-12-26) and Infinilux/xiaoti-kuangzuo (2026-12-27); any `formal_proof` link text should carry that credit.

**Recommended path:** do not post `Bridge.lean` as a `formal-conjectures` repo file. Publish the Init-only development in the author's own repository, then attach it to issue #12704 / PR #12705 via the `formal_proof` mechanism with a Palomar registry entry, including the prior-art credit. If a small in-repo artifact is desired, it must be ≤ 25–50 lines, carry the Apache header + `module`/`public import FormalConjecturesUtil` conventions, and compile within the repo (no `LubellRigidity` import).

---

## Auditor notes (transparency)

- The prompt's apros script path (`~/.agents/skills/apros/scripts/verify_apros_gate.py`) does not exist; the working script is `~/Projects/expedition/scripts/verify_apros_gate.py`, which is what Gate 3 used.
- My first Gate 2 pass used `grep -F` with an escaped `\.\./` pattern, which matches literally and would have missed real `../` occurrences; I caught this, re-ran the `../` and em-dash checks with correct semantics on both trees, and confirmed zero hits in `deliverable/` (one hit in `held_candidate/NOTE.md`, reported above).
- One auxiliary command (my `#print axioms` file via `lake env lean`, a single-file seconds-long run) was executed without the host-resource-guard wrapper; the `lake build --wfail` and `leanchecker --fresh` runs — the resource-heavy steps — were both executed under the guard as instructed.
- Total wall time exceeded the 12-minute aim (~20 min) solely due to lean/heavy pool contention with unrelated live tenant processes; all waits went through the guard's `--wait-seconds`.
- No files in `deliverable/` or `held_candidate/` were modified; all executions ran on `/tmp` copies, and all `/tmp/audit_lubell_*` artifacts (mine and stale ones from a prior run) were removed. Final `sha256sum -c SHA256SUMS`: 29/29 OK.
