# Blinded Pre-PR Adversarial Verification Audit — LOCAL11 qLDPC-35

**Auditee deliverable (read-only):** `scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/deliverable/`
**Audit workspace (since removed):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local11_qldpc35/`
**Target PR:** `Foundation-0/math0` @ `studies/qldpc-35-exact-css-improvements/`
**Auditor stance:** independent, adversarial, blinded; zero deliverable code reused in the independent verifier; source never modified.

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **108/108 OK** on the source and **108/108 OK** on the working copy (re-verified on source again after all checks: still 108/108, source untouched).
- 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` artifacts (evaluated on the pristine copy before any build).
- 0 `/home/` host paths, 0 secrets/credential patterns, 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL11`, `sprint_dec24`, `aletheia`, case-insensitive), 0 model/vendor/CLI-assistant names (extended sweep incl. astra/blitz/codex/gemini/etc. also clean).
- File count: 108 listed + `SHA256SUMS` = **109 files** total.

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- Fresh `rm -rf .lake && lake build --wfail` in the temp copy: **exit 0**, zero warnings/errors.
- `import Init` is the only import; 0 `sorry`/`admit`/custom `axiom`/`opaque`/`native_decide`/`unsafe`/Mathlib; 326 theorems.
- All **317** `#print axioms` outputs report only standard axioms: 245 × `[propext, Classical.choice]`, 72 × `[propext, Classical.choice, Quot.sound]`. No other axiom appears anywhere.
- `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Frontier` (root module per `lakefile.toml`): **exit 0**. Host-safety protocol followed (only `--fresh <Module>` invocation, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`).
- Shipped `results/formal.txt` axiom lines are **identical** to my independent fresh build log (317/317 match).

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

- Both independent oracles (`src/exhaust.py`, `src/join.py` — verified zero shared functions/imports) run under `-I -B`, `-I -O -B`, `-I -B -W error`: all 6 runs **RC=0**, 35 lines each.
- All 3 exhaust modes **byte-identical** to each other and to shipped `results/exhaust.jsonl`; all 3 join modes **byte-identical** to each other and to shipped `results/join.jsonl`.
- Cross-oracle agreement: exhaust and join agree on distances, ranks, and total degrees for **all 35 codes**; both agree with the JSON `d` values.
- AST audit of all 11 `src/*.py`: stdlib-only imports, **0** bare `assert`, **0** float literals.

## Check 4 — Independent Exact CSS Matrix, Witness & Distance Spot-Check: PASS

- Wrote a from-scratch verifier (own GF(2) Gaussian elimination, own syndrome/span machinery; zero deliverable code) covering **all 35 codes**:
  - exact dimensions `(n, r_X, r_Z)`, max row weight exactly `w` (≤ w), all indices valid, no duplicate entries;
  - exact commutation `H_X H_Z^T = 0 (mod 2)` over all row pairs;
  - exact GF(2) ranks; `k = n − rank(H_X) − rank(H_Z)` holds for all 35;
  - all **70 witnesses**: exact weight `d`, zero opposite-sector syndrome, and nontrivial (outside own row space);
  - every `results/audit.txt` column (rank_X, rank_Z, col_X, col_Z, max_total_degree, score) reproduced exactly.
- Compiled `src/certify.cpp` (`g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror`) and drove it with **my own input generator reading the shipped JSON directly** on all six headline codes — `[[230,62,11]]`, `[[246,82,8]]`, `[[142,18,13]]`, `[[90,30,7]]`, `[[186,12,13]]`, `[[164,10-13]]`: every run RC=0, every weight limit below `d` excluded, logical found at exactly `d`; output **byte-identical** to the corresponding `results/exact.txt` sections (6/6), and the found logicals match the shipped witnesses.
- Tamper-rejection: flipping 1 bit in `H_X` of `[[230,62,11]]` produced 3 commutation violations (cleanly detected); flipping 1 bit in witness X produced a nonzero syndrome and wrong weight (cleanly detected).
- Every `results/audit.txt` entry reconciled against `FINDINGS.md`: all 35 table rows match on Single/Sum/Others/Gain/score; Gain = k − Sum holds everywhere; all headline fractions (`3751/115`, `64/3`, `1521/71`, `49/3`, `338/31`, `845/82`, …) match exact `Fraction(k·d²/n)` arithmetic.

## Check 5 — Claim-to-Theorem & Scope Honesty: PASS

- Prose cites no theorem identifiers that could be falsified; all referenced artifacts exist. All 35 Lean namespaces `N<n>K<k>D<d>` contain the full theorem set (orthogonal, weights, triX, triZ, ranks, witnessX, witnessZ, bases, nontrivial), and their embedded matrices/witnesses **match the JSON data exactly** (as sets; JSON stores some support lists unsorted — same matrices).
- Dominance honesty: all 35 codes strictly exceed every comparison column (single, sum, all_other) in `audit.txt`.
- Board claims verified against `data/board.csv`: 8,910 entries, 6,356 exact / 2,554 upper-bound labels — matches REPORT exactly; `data/earlier.csv` has the claimed 9 entries; coverage claim of 903 improved budgets is consistent with `results/coverage.csv`.
- Scope boundaries stated cleanly in REPORT "Formal scope": Lean proves algebra/rank/witness facts by kernel computation; distance lower bounds come from the three exhaustive searches (C++ + two Python oracles) and are explicitly **not** formalised in Lean. No overclaim detected.

## Check 6 — External Prose Gate (apros): PASS

- `verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `REPORT.md`: all **exit 0**, each with **0 failures, 0 warnings**.

## Check 7 — Target PR Repo Readiness: PASS

- All three local clones of `Foundation-0/math0` (publish/, repos/, Projects/math0): clean working trees (0 uncommitted changes), permissions `drwxr-xr-x shahid:shahid`.
- No collision at `studies/qldpc-35-exact-css-improvements/` locally in any clone, and **not present on the remote** (GitHub API: 147 entries under `studies/`, none matching; related but distinct `qldpc-*` studies exist under other names).
- Deliverable file count exactly 109 (108 + SHA256SUMS), matching the required inventory.

## Cleanup

- Source `SHA256SUMS` re-verified after all checks: **108/108 OK, untouched**.
- Audit workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local11_qldpc35/` **removed completely**; all background verification processes terminated normally (RC=0).

## Summary

| # | Check | Result |
|--|--|--|
| 1 | Integrity & hygiene | PASS |
| 2 | Lean fresh build + kernel check | PASS |
| 3 | 3-mode Python determinism & AST audit | PASS |
| 4 | Independent CSS matrix/witness/distance verification | PASS |
| 5 | Claim-to-theorem & scope honesty | PASS |
| 6 | External prose gate (apros) | PASS |
| 7 | Target PR repo readiness | PASS |

All 35 exact-certified CSS qLDPC Pareto improvements — headline `[[230,62,11]]` w=8 with `kd²/n = 3751/115` plus 34 more — survived blinded adversarial re-verification: independent from-scratch matrix/rank/witness checks on all 35 codes and 70 witnesses, independent re-execution of both exhaustive Python oracles in three interpreter modes (byte-identical), independent C++ distance proofs on all six headline codes (byte-identical to the shipped log), a clean axiom-free `Init`-only Lean 4.37.1 build with fresh kernel replay, clean tamper-rejection behavior, and honest scope statements throughout.

**VERDICT: PASS (7/7)**
