# Independent Blinded Verification Audit — `R(C_4, C_4, C_4, K_4) >= 36`

**Auditor:** independent blinded verification session (Mistral Vibe)
**Source deliverable (read-only, never modified):**
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/deliverable/`
**Test copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local15_ramsey/` (created for testing, deleted after)
**Environment:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2` throughout.

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS` in the source: **13/13 OK** (exit 0).
- `sha256sum -c SHA256SUMS` in the temp copy: **13/13 OK** (exit 0).
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` artifacts in the source deliverable.
- Zero host paths (`/home/`) anywhere in deliverable files.
- Zero secrets, API keys, tokens, internal tracking tags, or vendor/model/CLI names
  (scanned case-insensitively for a broad pattern set; no matches).

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- `lean-toolchain` contains exactly `leanprover/lean4:v4.37.1`.
- `Quadrilateral.lean` has exactly one import: `import Init`. No `Mathlib`.
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` (the only
  "axiom" matches are the three `#print axioms` report commands).
- `lake build --wfail` in the temp copy: **exit 0**, build completed successfully.
- `lake env "$HOME/.local/bin/leanchecker" --fresh -v Quadrilateral`: **exit 0**
  ("replaying Quadrilateral with --fresh").
- `#print axioms` output (from build log):
  - `Quadrilateral.checked` depends on axioms: `[propext, Classical.choice]`
  - `Quadrilateral.counterexample` depends on axioms: `[propext, Classical.choice, Quot.sound]`
  - `Quadrilateral.ramsey_lower_bound` depends on axioms: `[propext, Classical.choice, Quot.sound]`
  - All standard Lean axioms only; no custom or unexpected dependencies.

## Check 3 — Zero-Shared-Code Independent Exhaustive Graph Verification: PASS

A standalone Python script written from scratch for this audit (no code reused
from the deliverable), run under `python3 -I -B`, reading `colouring.txt` directly:

- Matrix is 35x35, fully symmetric, diagonal all `-` (no self-loops), every one of
  the 595 unordered pairs `{u,v}` assigned exactly one of 4 colors.
- Edge counts per color 0/1/2/3: **86 / 86 / 86 / 337** (sum 595) — matches FINDINGS.md.
- Exhaustively tested all **C(35,4) = 52,360** 4-subsets, checking **all 3 cyclic
  orderings** of each:
  - Monochromatic `C_4` in colors 0, 1, 2: **0**
  - Monochromatic `K_4` in color 3: **0**
- Tamper check on edge `{0,1}` (original color 2/blue), flipped to each other color:
  - -> color 0 (red): **3 forbidden C_4 detected**
  - -> color 1 (green): **4 forbidden C_4 detected**
  - -> color 3 (black): **71 forbidden K_4 detected**
  - Matrix restored and re-verified clean after tamper tests.
- The independent checker immediately detects every forbidden configuration introduced.

## Check 4 — Deliverable Oracles 3-Mode Parity: PASS

- `oracle_a.py` and `oracle_b.py` each run under `-I -B`, `-I -O -B`, and
  `-I -B -W error`: **all 6 runs exit 0**.
- All 6 outputs byte-identical; SHA-256 of every output:
  `425c3cba4019e8b9ab5635df09c1eafc1068ea32eb9930134d2aa5acac4df0e5`
  (oracle_a and oracle_b agree with each other in all modes).
- Output: `vertices 35 edges 86 86 86 337` / `four-sets 52360 forbidden cycles 0
  black cliques 0` / `Lean masks match and both edge mutations rejected`.
- Zero bare `assert` statements and zero float literals in both oracles (grep-verified).
- Zero stderr output under `-W error`.

## Check 5 — Novelty & Honest Scope Accounting: PASS

- README.md and FINDINGS.md accurately cite Radziszowski's *Small Ramsey Numbers*
  DS1 **revision 18, §6.3.3(a), p. 64** with published bounds **34..48**, raised by
  this work to **36..48** (web-verified against the current DS1 rev. 18 listing of
  34/48 for this tuple).
- Both files state **the exact value remains open** (optimality not claimed).
- Clear separation between the Lean-proved lower bound and the computational
  extension check: FINDINGS.md states the 36-vertex extension analysis "concerns
  extensions of the given matrix. A colouring on 36 vertices could change the old
  edges"; REPORT.md states "The search, the extension count and the published upper
  bound are outside the proof of the lower bound."
- Prior-work table (Dybizbański–Dzido 2011: 34/50; Lidický–Pfender: 34/48) is
  consistent with the published record.

## Check 6 — External Prose Gate: PASS

`python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict`
on every Markdown file in the deliverable:

| File | Result | Failures | Warnings | Exit |
| --- | --- | --- | --- | --- |
| README.md | PASS | 0 | 0 | 0 |
| REPORT.md | PASS | 0 | 0 | 0 |
| FINDINGS.md | PASS | 0 | 0 | 0 |

## Check 7 — Target PR Repo Readiness (`Foundation-0/math0` @ `studies/ramsey-and-covering-records/`): PASS

- Target repo confirmed: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`,
  remote `https://github.com/Foundation-0/math0.git`.
- `studies/ramsey-and-covering-records/` does **not** yet exist in the target repo;
  no file or directory anywhere in the repo collides with that path (existing
  ramsey/covering material lives under `certs/` and `projects/`, different trees).
- Source deliverable permissions clean: regular files `rw-r--r--`, only
  `verify.sh` executable (`rwxr-xr-x`, intended); zero world-writable, setuid,
  or setgid entries.
- Zero stray files: the 13 files on disk exactly match the 13 SHA256SUMS entries
  (SHA256SUMS itself excepted, as is conventional).

## Post-Audit Hygiene

- `sha256sum -c SHA256SUMS` re-run on the **untouched source** after all testing:
  **13/13 OK** (exit 0) — source deliverable unmodified.
- Temp copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local15_ramsey/` **deleted**
  (confirmed absent); all temporary audit scripts and outputs in `/tmp` removed.

## Summary

| # | Check | Result |
| --- | --- | --- |
| 1 | Integrity & hygiene | PASS |
| 2 | Lean 4.37.1 fresh build + kernel check | PASS |
| 3 | Independent exhaustive graph verification + tamper test | PASS |
| 4 | Oracle 3-mode parity | PASS |
| 5 | Novelty & honest scope accounting | PASS |
| 6 | External prose gate | PASS |
| 7 | Target PR repo readiness | PASS |

The 35-vertex 4-coloring was independently confirmed (from a from-scratch checker
sharing no code with the deliverable) to contain zero monochromatic `C_4` in colors
0–2 across all 52,360 four-subsets under all three cyclic orderings, and zero
monochromatic `K_4` in color 3; the Lean 4.37.1 proof builds warning-free, replays
under `leanchecker --fresh`, and depends only on standard axioms. The claimed record
`R(C_4, C_4, C_4, K_4) >= 36` (raising the published 34..48 interval to 36..48) is
supported, with optimality correctly stated as open.

**VERDICT: PASS (7/7)**
