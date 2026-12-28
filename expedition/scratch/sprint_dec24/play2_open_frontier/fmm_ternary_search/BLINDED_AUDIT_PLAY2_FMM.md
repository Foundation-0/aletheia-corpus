# Blinded 7-Gate Audit — FMM Exact Integrality Rigidity & Ternary Search Study

Auditor: independent pre-PR audit (read-only, CPU-only, zero shared code with `deliverable/src`).
Target: `deliverable/` at `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/`.
All Python run with `PYTHONDONTWRITEBYTECODE=1`; manifest re-verified after every in-place execution.

## VERDICT: FAIL

`R1 = 1` (one public leak hit), `R2 = 0` (zero mathematical/integrity failures).
Per the audit rule (PASS only if R1=0 and R2=0), the deliverable is **not** cleared for PR as-is.
The single blocker is trivially remediable (see Gate 2); every mathematical claim audited independently reproduced exactly.

---

## Gate 1 — Manifest & File Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **85/85 OK**, zero non-OK lines (re-verified again after the Gate 5 test runs: still 85/85 OK, proving the audit was read-only).
- Census 1:1: 85 files on disk (excluding `SHA256SUMS`) = 85 manifest entries.
- 0 `__pycache__` / `.pyc` (before and after all runs), 0 symlinks, 0 model-weight files (`.bin/.safetensors/.gguf/.pt/.pth/.ckpt/.h5`).
- `du -sh deliverable/`: **1.4M**.

## Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan: **FAIL (R1 blocker)**

Case-insensitive recursive sweep over every file for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dash, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1/2/3`, `ASTRA`, `#45`, plus extended tokens (`sprint`, `dec24`, `expedition`, `open_frontier`, `fmm_ternary`):

**Exactly one hit:**

```
results/prose.log:3:PASS ../ASTRA_PLAY2_FMM_REPORT.md
```

This line leaks two internal tracking IDs (`ASTRA`, `PLAY2`) and a relative host path (`../`) pointing outside the deliverable root to an internal report file. Because `results/prose.log` is inside `deliverable/` and covered by `SHA256SUMS`, it would be published as-is → **R1 blocker**.

**Remediation:**
1. Delete line 3 of `deliverable/results/prose.log` (or regenerate the log so it covers only files inside `deliverable/` — the parent `ASTRA_PLAY2_FMM_REPORT.md` is out of scope for the public package).
2. Re-emit the manifest entry: `cd deliverable && sha256sum results/prose.log` and update `SHA256SUMS` accordingly (or regenerate the whole file), then re-run `sha256sum -c SHA256SUMS` and the Gate 2 sweep to confirm 0 hits.

Everything else is clean: no host paths, no usernames, no secrets, no em dashes, no other internal IDs anywhere in the tree.

## Gate 3 — Prose Gate: PASS

`python3 -I -B scripts/verify_apros_gate.py --dupes --strict`:
- `README.md`: PASS, 0 failures, 0 warnings.
- `RESULTS.md`: PASS, 0 failures, 0 warnings.
- `PR_BODY.md`: not present (nothing to check).

## Gate 4 — Independent Mathematical Verification (zero shared code): PASS

A from-scratch verifier (`/tmp/audit_fmm_rigidity.py`, since deleted) was written purely from the mathematical definitions in `README.md`/`RESULTS.md` — no imports or copies from `deliverable/src`. Its own primitives (Bareiss determinant, Gauss-Jordan inverse, xgcd, Edmonds blossom matching, incremental Euclidean lattice reduction) were first validated against brute force (300 random graphs vs exhaustive matching; 200 random lattices vs gcd of maximal minors; 200 random determinants; 50 inverses) — all agreed. Total: **~17,000 individual checks, 0 failures.**

**Brent equations (all 35 schemes):** every scheme in `schemes/` independently satisfies all `(n·m·p)²` exact Brent equations over `Fraction` (mod 2 for F2 ring), derived from `tr(ABC) = Σ_t ⟨u_t,A⟩⟨v_t,B⟩⟨w_t,C⟩`. For `q444.json`: all **4,096** equations exact. File set, SHA-256, shapes, ranks, rings all match `results/verified.jsonl`.

**32-term rigidity theorem (`q444` and `q444b`):**
- Partition verified from primitive-vector scalar products: `|A| = 32` terms with `|scalar| = 1`, `|B| = 16` terms with `|scalar| = 1/4`; matches `rigidity.jsonl` `integral`/`fractional` exactly. Direct outer-product integrality (`x·y·z` over all entry triples) agrees with the scalar classification on all 48 terms. Entry census for `q444.json` confirmed: 64 entries `|x| = 1/2`, 8 entries `|x| = 2` (as claimed in RESULTS.md for that file).
- All **256 edges** recomputed from raw `q444.json`/`q444b.json` entries with exact `Fraction` arithmetic: every recorded six-matrix trace `tr(U_i V_a W_b U_j V_{a'} W_{b'})` (with `a' = i+j−a`, `b' = i+j−b`) is genuinely **non-integer with even denominator** and equals the recorded value string exactly.
- Word structure verified per edge: the six factors are exactly `{U_i, V_i, W_i, U_j, V_j, W_j}`, each once, in cyclic mode order `U,V,W,U,V,W`.
- Gauge invariance proven two ways: (a) **symbolic telescoping** — under `U→P U Q⁻¹, V→Q V R⁻¹, W→R W P⁻¹` every adjacent right/left pair cancels and the outer pair is `P … P⁻¹`, so the trace is invariant under `GL₄(Q)³`; per-term scalars cancel because each term contributes all three of its factors once (product = 1); (b) **3 randomized exact numeric trials per file** (random invertible rational `P,Q,R` + random per-term scalars with product 1): the transformed schemes still satisfy all Brent equations (validating the gauge code itself) and all 256 edge traces are bit-for-bit unchanged.
- Conflict-graph degrees: every `A` vertex degree **8**, every `B` vertex degree **16**; `32·8 = 16·16 = 256`; recorded `left`/`right` arrays match; `max(A-deg) = 8 < 16 = min(B-deg)`. The expansion inequality `16k ≤ 8|N(S)|` was verified **exhaustively over all 65,535 nonempty subsets `S ⊆ B`**, giving `|N(S)| ≥ 2k` and hence `≤ 32 − k` integral terms.
- Unimodularity at equality: for each of the 3 modes and both files, the 16 recorded spanning words (length 1–2 in the cyclic products, all indices in `A`) were rebuilt from scratch; all products are integral and the flattened 16×16 determinant is exactly **±1** (Bareiss integer det, cross-checked with Fraction Gaussian det), matching the recorded `abs_det`.
- `results/equivalence.json` verified term-by-term: all 48 terms × 3 modes of `q444b` equal the recorded gauge transform of `q444` (`g[k]·U = c·U'·g[k+1]`), with per-term ratio products exactly 1 — confirming "the second input represents the same orbit."

**Spot-checks of the other claimed obstructions (all reproduced independently):**

| Claim | Result |
|---|---|
| `q245` (2×4×5, rank 32): mass histogram `{1/8:20, 1/2:4, 1:4, 1/4:4}`, 0 singles, 228 edges, min cover 20 | All 228 edge records (i,j,a,b,kind,value) match my recomputation exactly; recorded cover valid against my edge set; **minimum 20 confirmed** by two independent exact solvers (branch-and-bound with matching lower bound + memoized exact recursion) |
| `q336` (3×3×6, rank 40): 40 forced singles, 0 edges, bound 40 | All 40 single traces recomputed non-integral; **optimality confirmed** (matching bound = 40) |
| `q347` (3×4×7, rank 63): 12 singles, 348 edges, bound 30 | All records match; **optimality confirmed** (singles 12 + matching 18 = 30) |
| `q444`/`q444b`: 320 edges (256 A–B + 64 within B), bound 16 | Full edge sets match; **optimality confirmed** (matching bound = 16, consistent with the proven expansion bound) |
| `z268`, `z268_shear` (2×6×8, rank 74) and `z277`, `z277_shear` (2×7×7, rank 75): full rank + lattice index 1 in every mode | Independently recomputed via my own Euclidean lattice reduction on cyclic products + all ordered pairwise products: `(4,1),(36,1),(64,1)` and `(4,1),(49,1),(49,1)` — exact match with `results/algebra.txt`; all input factor rows verified primitive |
| `columns.jsonl` (2×6×8): rank-one column directions `(1,0),(0,1),(1,−1)`; 13 feasible `Q⁻¹` columns per `P`; 363 unimodular 6-subsets of 1716 | Directions found in `z268_shear` U factors; all 13 recorded columns per `P` satisfy `P·U·c` ternary for all 74 factors, and brute force over `[-3,3]⁶` finds **exactly the same 13** (completeness within box); **363 unimodular subsets independently counted** for all three `P` (det ±1 test); group hist `{0:148, 1:210, 2:5}` sums to 363 with max binary rank 2 < 8 (hist values themselves not re-derived — noted honestly) |
| `compat.json` (2×7×7): 16 rank-one middle matrices, 1093 rows / 271 columns, 5 survivors, span 5 < 7 | Rank-one count recomputed = 16; all 5 recorded survivors satisfy the ternary constraint against all 16 primitive directions; mod-2 span recomputed = 5 < 7; hist sums to 1093; brute force `[-2,2]⁷` finds 877 ≤ 1093 feasible rows (consistent; recorded total includes larger entries) |
| 58 oblique formulas: non-integral single trace each, ≥ 702 products, 181,623 terms total | All 58 records internally consistent: every witness trace non-integral, ranks ≥ 702, mergers empty, total terms = 181,623 exactly. **Limitation (honest):** the upstream `.json.gz` sources are not in the deliverable, so these traces cannot be recomputed from raw factors — this gate confirms record consistency only, which matches the deliverable's own disclosed evidence boundary ("did not reprove these large upstream identities") |

## Gate 5 — Code Security & Python R4 Parity: PASS

- `src/`: **0 bare `assert` statements** in production/library code; **0 hardcoded host paths** (`/home/`, `/Users/`, `/tmp/`) in `src/` or `tests/`.
- All 9 unit tests in `tests/test.py` pass under **all three modes**, run in place with `PYTHONDONTWRITEBYTECODE=1`:
  - `python3 -I -B tests/test.py` → Ran 9 tests, OK (35.4s)
  - `python3 -I -O -B tests/test.py` → Ran 9 tests, OK (34.3s)
  - `python3 -I -B -W error tests/test.py` → Ran 9 tests, OK (36.0s)
- Post-run hygiene: 0 `__pycache__`/`.pyc` left behind; `sha256sum -c SHA256SUMS` still 85/85 OK (tests write only to `tempfile.TemporaryDirectory`; the audit modified nothing).

## Gate 6 — Honest Scope & Prior-Art Honesty: PASS

All four required disclosures are present and unambiguous:
- **(a) No new record:** README.md:3 "The search found no new rank record"; RESULTS.md:5 "No rank record changed… The minimum integer rank of the square remains open."
- **(b) Scope of the rigidity theorem:** RESULTS.md:3 "A search for a 48-product integer formula must therefore change the decomposition"; RESULTS.md:5 "These computations concern particular decompositions"; RESULTS.md:33 "Whether the remaining sum admits sixteen integral products is a separate problem" — i.e., the theorem rules out gauge/rescaling conversion of the published `q444` orbit while explicitly leaving open a different rank-48 decomposition.
- **(c) Lean example:** README.md:42 "It contains no proof and has not been compiled" — `Example.lean` is not claimed as a verified proof.
- **(d) Priority:** README.md:59 "The sample here makes no priority claim" (N0 default respected); NOTICE carries full attributions and license pointers.

## Gate 7 — Final Verdict

**VERDICT: FAIL** — solely due to `R1 = 1`:

| Gate | Result |
|---|---|
| 1 Manifest & hygiene | PASS |
| 2 Leak/secret/ID scan | **FAIL — R1 blocker: `results/prose.log:3`** |
| 3 Prose gate | PASS |
| 4 Independent math verification | PASS (~17,000 checks, 0 failures) |
| 5 Code security & R4 parity | PASS |
| 6 Honest scope | PASS |
| R2 (math/integrity failures) | 0 |

**Remediation (exact):**
1. `deliverable/results/prose.log:3` — remove the line `PASS ../ASTRA_PLAY2_FMM_REPORT.md` (internal IDs `ASTRA`/`PLAY2` + path escaping the deliverable). Regenerate the log covering only in-package files.
2. Update `deliverable/SHA256SUMS` for the changed `results/prose.log` and re-verify `sha256sum -c SHA256SUMS` (85/85 OK) plus a repeat of the Gate 2 sweep (expect 0 hits).

Once that single line is sanitized, this package clears all seven gates: the mathematics — including the full 4,096-equation Brent check, all 256 rigidity traces with formal and numeric gauge-invariance proofs, the exhaustive 2¹⁶-subset expansion argument, the ±1 unimodularity determinants in all three modes, and every spot-checked obstruction — independently reproduces exactly as claimed.
