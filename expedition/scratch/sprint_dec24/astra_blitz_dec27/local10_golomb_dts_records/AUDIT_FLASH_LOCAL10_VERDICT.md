# Blinded Pre-PR Adversarial Verification Audit — Twelve Generalized Golomb Ruler Diameter Improvements

**Auditor:** Independent adversarial verifier (blinded)
**Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/deliverable/` (READ-ONLY)
**Audit workspace:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local10_golomb12/` (created, used, destroyed)
**Target PR:** `Foundation-0/math0` → `studies/generalized-golomb-diameter-records/`
**Date:** 27 December 2026

---

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS` on source: **16/16 OK**
- `sha256sum -c SHA256SUMS` on audit copy: **16/16 OK**
- Build artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`): **0 found**
- `/home/` host paths embedded in files: **0 found**
- Secrets (API keys, tokens, private keys, `ghp_`, `AKIA`): **0 found**
- Internal tracking tags (`LPI-`, `SOP-`, `LOCAL10`, `sprint_dec24`, `aletheia`): **0 found**
- Model/vendor/CLI names (claude, anthropic, openai, gpt, mistral, vibe, cursor, copilot, codex, llama, gemini): **0 found**

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- `import Init` only; no `Mathlib` or other imports
- 0 occurrences of `sorry`, `admit`, `axiom` (declaration), `native_decide`, `unsafe`
- `lake build --wfail` in temp copy: **exit 0**, build completed successfully (5 jobs)
- All 26 `#print axioms` outputs: **"does not depend on any axioms"**
- `lake env leanchecker --fresh -v Rulers` (under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`): **exit 0**

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

All four scripts (`enumerate_pairs.py`, `correlate.py`, `comparisons.py`, `negative.py`) run under `-I -B`, `-I -O -B`, `-I -B -W error`:

| Script | Mode 1 | Mode 2 | Mode 3 | Byte-identical? |
|---|---|---|---|---|
| enumerate_pairs | rc=0 | rc=0 | rc=0 | yes |
| correlate | rc=0 | rc=0 | rc=0 | yes |
| comparisons | rc=0 | rc=0 | rc=0 | yes |
| negative | rc=0 | rc=0 | rc=0 | yes |

- Two independent oracles (`enumerate_pairs` index-pair counting vs `correlate` binary autocorrelation) agree: 12 rulers, 3,085 pairs, 1,724 shifts, 1,460 vacancies
- AST audit: **stdlib-only imports, 0 bare `assert`, 0 float literals** across all four scripts
- `negative.py`: all 60 tamper-rejection sub-tests pass (10 damaged files x 2 verifiers x 3 modes)

## Check 4 — Independent Mathematical & Witness Verification: PASS

A from-scratch verifier (zero code reused from the deliverable) checked all 12 rulers in `data/rulers.txt`:

| g | n | Diameter | Marks | Strictly increasing from 0 | Max diff multiplicity <= g | Insertion maximality |
|---:|---:|---:|---:|:---:|:---:|:---:|
| 2 | 20 | 148 | 20 | OK | OK | OK |
| 2 | 21 | 166 | 21 | OK | OK | OK |
| 3 | 19 | 83 | 19 | OK | OK | OK |
| 3 | 20 | 94 | 20 | OK | OK | OK |
| 3 | 21 | 105 | 21 | OK | OK | OK |
| 3 | 22 | 117 | 22 | OK | OK | OK |
| 3 | 23 | 130 | 23 | OK | OK | OK |
| 3 | 24 | 145 | 24 | OK | OK | OK |
| 3 | 25 | 159 | 25 | OK | OK | OK |
| 3 | 26 | 177 | 26 | OK | OK | OK |
| 3 | 27 | 191 | 27 | OK | OK | OK |
| 3 | 28 | 209 | 28 | OK | OK | OK |

For every ruler: exact mark count matches declared n; marks are strictly increasing integers starting at 0; last mark equals declared diameter; every positive-difference multiplicity is <= g; and for every vacant integer z in [0, D], inserting z causes some positive difference to exceed g. Total pair counts match n*(n-1)/2 for each ruler.

**Tamper-rejection:** two deliberately corrupted rulers (duplicate mark; wrong endpoint) were both correctly detected and rejected.

## Check 5 — Claim-to-Theorem & Scope Honesty Audit: PASS

- All 12 diameters in `FINDINGS.md` table match `data/rulers.txt` exactly
- All 12 Lean `bound{g}_{n}` theorem statements match `data/rulers.txt` diameters and the prior-art/modular comparison values
- Theorem names cited in prose (`Thin.Ruler`, `Thin.bound3_20`) exist in `lean/Rulers.lean`
- Arithmetic verified: Saving = 2021 - D, N = D+1, Pairs = n*(n-1)/2 for all 12 rows; totals (276 marks, 3,085 pairs) match FINDINGS claims
- Prior-art bounds attributed to Martos et al. 2021 Tables 6-7 with DOI and page reference
- Scope honesty confirmed: "Global optimality remains open", "improve every corresponding published diameter I located", "subject to the coverage of the search" (FINDINGS); "remain separate from the proof", "Unindexed or unpublished examples could change that comparison", "The outer search is heuristic" (REPORT); "upper bound on each minimum diameter", "Other arrangements might fit in fewer positions" (README)

## Check 6 — External Prose Gate (apros): PASS

```
README.md:   PASS — 0 failure(s), 0 warning(s) — exit 0
FINDINGS.md: PASS — 0 failure(s), 0 warning(s) — exit 0
REPORT.md:   PASS — 0 failure(s), 0 warning(s) — exit 0
```

All run with `--dupes --strict` via `verify_apros_gate.py`.

## Check 7 — Target PR Repo Readiness: PASS

- File count: **16 entries in SHA256SUMS + SHA256SUMS itself = 17 files total** (confirmed)
- Permissions: all files `rw-r--r--`, `verify.sh` `rwxr-xr-x` — clean
- No collision at `studies/generalized-golomb-diameter-records/` in any candidate `math0` repo
  (`repos/math0`, `publish/math0`, `.cache/f0-continuum-mirror/math0`)

---

## Post-Audit Actions

- Source `SHA256SUMS` re-verified after all checks: **16/16 OK, source untouched**
- Audit workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local10_golomb12/` **completely removed**

---

**VERDICT: PASS (7/7)**
