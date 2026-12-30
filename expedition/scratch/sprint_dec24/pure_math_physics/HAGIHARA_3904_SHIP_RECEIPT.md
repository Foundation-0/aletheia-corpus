# Hagihara Example 3.7 (#3904) Ship Receipt

Date: 2026-12-30. Both parts executed autonomously under the pre-approval in the task brief.

## Part 1 · Foundation-0/math0 PR

- **PR URL:** https://github.com/Foundation-0/math0/pull/511 (state: OPEN)
- **Branch:** `feat/hagihara-example-3-7-sign-changes` (from `origin/main`)
- **HEAD SHA:** `18f708eaf0071fd4e86da2c23cb2a10a7e24385b`
- **Commit message:** `Add Hagihara Example 3.7 sign-change proof study with exact verifiers`
- **Study directory:** `studies/hagihara-example-3-7-sign-changes/`, **20 files**:
  `README.md` (new), `PROOF_REPORT.md`, `PRIOR_ART_CONJECTURES.md`, `verify_conjectures_exact.py`,
  `independent_recheck.py`, `mutate_conjectures_exact.py`, `run_R4.sh`, `R4.json`,
  `build_certificate.py`, `cert/hagihara_certificate.json`, `explore/` (8 scripts), `SHA256SUMS` (19 entries).

### Source resolution (deviation, documented)

The task-named candidate directory `opus51_conjectures_hagihara_3904/` does not exist on this
machine. The actual candidate snapshot is `opus51_solved_conjectures_strike/` in the same sprint
directory; every one of its files matches the audit's expected release hashes
(`conjectures_hagihara_blinded_audit_r1/evidence/patched_manifest.txt`, 18 entries) exactly.
The shipped tree is that snapshot with the hardened files from
`conjectures_hagihara_blinded_audit_r1/patched/` (hashes match the patched manifest), i.e. the
verified `PASS_WITH_FIXES` release with blockers B1 (L5 restricted to finite nonzero points) and
B2 (no global characteristic-root dominance claim) already applied.

### R4 verification (staged tree, scratch copy)

`bash run_R4.sh` on a byte-identical copy: **12/12 runs** (3 scripts x 4 modes: `-I -B`,
`-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C -I -B`),
all rc=0, **0 stderr bytes**, byte-identical stdout per script, `all_rc0_no_stderr_identical: true`.
The regenerated `R4.json` is **byte-identical** to the shipped `R4.json`.

| Script | stdout SHA-256 | Last line |
|---|---|---|
| `verify_conjectures_exact.py` | `08e5377e9291bb51ad33d02ae145a252ad8021a464335b7e5c73cf204d0a1869` | `ACCEPT: all 14 checks passed` |
| `mutate_conjectures_exact.py` | `fbfd4a223e1e376c520bee96d9c43f1f78917fdcad1ee241757a4757bd012b46` | `SUMMARY mutants=346 killed=346 survived=0 crashed=0 baseline=ACCEPT` |
| `independent_recheck.py` | `f52bbee80a813b9e321beca07950ba1f924085f00c9547dce77d3e55107674b8` | `ACCEPT` |

Mutation counts: **346/346 killed, 0 survived, 0 crashed**, baseline ACCEPT, identical in all 4 modes.

### Fresh-clone verification

Cloned `Foundation-0/math0` at branch `feat/hagihara-example-3-7-sign-changes` into
`$HOME/.cache/pr_stage/math0_hagihara_3904_fresh/` (HEAD `18f708ea...`):

- `sha256sum -c SHA256SUMS`: **19/19 OK, exit 0**.
- `bash run_R4.sh`: **EXIT=0**, 12/12 runs rc=0, 0 stderr, byte-identical stdout per script,
  `SUMMARY mutants=346 killed=346 survived=0 crashed=0`; regenerated `R4.json` byte-identical
  to the committed one; `git status` clean afterwards (runner temp dir removed by its trap).
- Leak scan on the fresh tree: **0 hits**. apros gate on its 3 markdown files: **0/0**.

### apros gate (`verify_apros_gate.py --dupes --strict`)

| Artifact | Staged | Live (re-fetched) |
|---|---|---|
| `README.md` | 0 failures, 0 warnings | (in PR diff) |
| `PROOF_REPORT.md` | 0 failures, 0 warnings | (in PR diff) |
| `PRIOR_ART_CONJECTURES.md` | 0 failures, 0 warnings | (in PR diff) |
| PR body (#511) | 0 failures, 0 warnings | 0 failures, 0 warnings (identical modulo GitHub trailing newline) |

Gate script: `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py`.

### Leak hygiene

Full regex scan across **every file** of the study directory (staged and fresh clone):
internal IDs (`OPUS-51/OPUS51/ASTRA-51/ASTRA51/LPI-*/SOP-*/CS-*/EXP-Q*/Track S*`), model/vendor/CLI
names, host paths (`/home/<user>/`, `/Users/`), `BRIEF_*`, `__pycache__`, `.log` files,
em dashes (U+2014), en dashes (U+2013), `@`-mentions: **0 hits**. Legitimate mathematical
attributions (Hagihara, Davis, Pringsheim, Lagrange-Bürmann, Liouville, Cauchy-Hadamard,
Zeilberger) preserved with ASCII hyphens.

### Markdown hygiene edits (deviations, documented)

- `CANDIDATE_REPORT.md` renamed to `PROOF_REPORT.md`. Safe: no shipped script references any
  markdown filename (verified by grep over all `.py`/`run_R4.sh`/`R4.json`).
- Both markdown files received hygiene-only edits: em/en dashes replaced, internal framings
  removed ("lane 06", "session 11", "this run", "the brief"), `#3904` deduplicated to one
  occurrence per document (gate rule A7), and over-long paragraphs split at sentence/item
  boundaries (gate rule A8, limit 420 chars). Reflow verified **text-identical modulo
  whitespace** against pre-edit backups; no mathematical content changed.
- `independent_audit_hagihara.py` (the auditor's script) was **not shipped**: it hardcodes a host
  path (`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/...`), pins a foreign `SHA256SUMS` manifest hash and
  the 18 pre-patch snapshot file hashes, so it cannot coexist with a clean regenerated
  `SHA256SUMS` without altering the audited bytes. The shipped tree carries
  `independent_recheck.py` (blind-written independent verifier) instead.
- Commit uses a single-line message matching repo convention, without an agent co-author
  trailer, to honour the task's zero-vendor-name hygiene in public artifacts.
- No per-study CI workflow was added (not requested in the task); optional follow-up.

## Part 2 · 1337isnot1337/solved-conjectures#3904

- **Pre-check:** issue #3904 was OPEN with **0 comments**; no existing proof of the (beta, alpha)
  gap was posted, so no duplication. Repo conventions checked (README, AGENTS.md, merged PRs):
  the repo gates new results behind a Lean-formalization eligibility policy, and this artifact is
  exact Python, not Lean.
- **Contribution format:** issue comment only. **No fork PR was opened**: a fork PR would not
  match the repo's contribution conventions cleanly (its AGENTS.md requires Lean formalization
  for new original results), and the task conditions a PR on exactly that match.
- **Comment URL:** https://github.com/1337isnot1337/solved-conjectures/issues/3904#issuecomment-8231579370
  (comment id `8231579370`, author `ahrazzle`; issue still OPEN with exactly this 1 comment).
- **Content:** exact statement of Theorem A (both strict signs infinitely often for every real
  t < alpha, closing all of (beta, alpha) with no interval subdivision), the core identity
  `p(t) - 27t^2 g(w,t) = (3tw + 1 + t)^2 (1 + t - 6tw)` with the 3-step chain (Lagrange-Burmann,
  Liouville + Cauchy root bound, real-analytic continuation across z = R, Pringsheim
  contradiction), Theorem B (exact radius R(t) = 1/|lambda_pm(t)| with the restricted finite-
  nonzero-point L5), Theorem C (order-3 polynomial creative-telescoping certificate), the honest
  scope note (does not settle (alpha, 0) positivity or Conjecture 3.3; exact pure-stdlib rational
  arithmetic, not Lean-formalized), and a link to math0 PR #511.
- **apros gate on the live re-fetched comment:** 0 failures, 0 warnings (`--dupes --strict`);
  body identical to the staged file modulo GitHub's trailing newline.
- **Leak scan on the live comment:** 0 hits (same regex set as Part 1).
- **Footer line present verbatim:** `Posted via an automated research workflow on behalf of ahrazzle.`
  (same line ends the math0 PR #511 body).

## Cleanup confirmation

- `$HOME/.cache/pr_stage/math0_hagihara_3904/` — **deleted**.
- `$HOME/.cache/pr_stage/math0_hagihara_3904_fresh/` — **deleted**.
- Scratch R4 copy `$HOME/.cache/pr_stage/r4_work/` and helper scripts — **deleted**.
- No `.log`, `BRIEF_*`, `__pycache__` or backup files remain in any shipped tree; both clones
  verified clean (`git status` empty) before deletion.

## Summary

| Item | Result |
|---|---|
| math0 PR | https://github.com/Foundation-0/math0/pull/511, HEAD `18f708eaf0071fd4e86da2c23cb2a10a7e24385b`, 20 files |
| Staged R4 | 12/12, rc=0, 0 stderr, byte-identical stdout; 346/346 mutants killed |
| Fresh-clone R4 + SHA256SUMS | 12/12 identical; 19/19 hashes OK, exit 0 |
| apros 0/0 | staged README/report/prior-art/PR body; live PR body; live #3904 comment |
| Leaks | 0 across all shipped files, PR body, and live comment |
| #3904 comment | https://github.com/1337isnot1337/solved-conjectures/issues/3904#issuecomment-8231579370 |
| Fork PR on solved-conjectures | none (repo Lean-gated; comment-only per conventions) |
| Staging dirs | both deleted |
