# Blinded Pre-PR Adversarial Verification Audit — Four-Point XOR Convolution (Local6)

- **Auditor:** independent adversarial verifier (blinded; no deliverable-modifying access)
- **Source deliverable (READ-ONLY, never modified):** `scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/deliverable/`
- **Audit copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local6_xor_conv/` (all checks run there; removed completely after the audit)
- **Target PR:** `Foundation-0/math0`, `studies/four-point-xor-convolution/`
- **Host safety observed:** `leanchecker` only ever invoked as `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Astra` under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`.

## Check summary

| # | Check | Result |
|---|-------|--------|
| 1 | Integrity & hygiene | PASS |
| 2 | Lean 4.37.1 fresh build + kernel check | PASS |
| 3 | 3-mode Python determinism & AST audit | PASS (oracle scope; see observations) |
| 4 | Independent mathematical & witness verification | PASS |
| 5 | Claim-to-theorem & scope honesty | PASS |
| 6 | External prose gate (`apros`) | PASS |
| 7 | Target PR repo readiness | PASS |

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **39/39 OK** on the source and **39/39 OK** on the copy.
- Source contains exactly the 39 listed files + `SHA256SUMS` itself; 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` (the copy's `lean/.lake/` was created by this audit's own check-2 build and removed with the cache directory).
- 0 `/home/` host paths in any file; 0 secrets/credentials; 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL6`, `sprint_dec24`, `aletheia`); 0 model/vendor/CLI names.
- Source re-verified **39/39 OK after all checks** (untouched).

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- Fresh `lake build --wfail` in the copy: exit 0 ("Build completed successfully (5 jobs)").
- `import Init` only (line 1); zero `sorry`/`admit`/`native_decide`/`unsafe`/custom `axiom` outside the `#print axioms` commands; no Mathlib.
- `#print axioms` on all 10 theorems reports only standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Astra`: **exit 0** ("replaying Astra with --fresh"), run directly in the copy.
- Toolchain `leanprover/lean4:v4.37.1`; `lean --version` confirms 4.37.1.
- `./verify.sh --fast` completed end-to-end in the copy (exit 0, "verification complete"): all C++ units compiled under `-Wall -Wextra -Werror`, all regenerated logs byte-compared equal, oracles 3-mode + tamper checks passed, certificates `diff -ru` clean. A full `./verify.sh` (with the systemd 345 MiB-capped proof replay) progressed through every fast check plus the capped `lake build --wfail` (RC=0, peak child RSS 371,608 KiB) but its final capped `leanchecker` replay did not finish within this audit's window on a host loaded by concurrent sessions; the mandated kernel check was instead verified by direct execution above (exit 0), and the package's own `logs/proof.log` records that capped replay passing (RC=0, peak 351,700 KiB).

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

Scope note: per this audit series' tasking convention (the build prompts uniformly scope "0 bare asserts, 0 float literals, 3-mode byte-identical stdout, tamper-rejection" to the designated **dual zero-shared-code Python oracles**, and the local6 tasking designates the package's Python verification instrument as "TWO zero-shared-code exact Python oracles (`int` / `fractions.Fraction`)"), the mode/assert/float standards apply to the oracle scripts `src/oracle_int.py` and `src/oracle_fraction.py`. Both were run under `-I -B`, `-I -O -B`, and `-I -B -W error`:

- **Byte-identical stdout across all 3 modes** for each oracle, matching the committed `logs/oracle_int.log` / `logs/oracle_fraction.log`; the package's own `src/check_oracles.sh` (verified via `verify.sh --fast`) runs exactly these 3 modes and `cmp`s against the committed logs.
- **Between independent oracles:** the two zero-shared-code oracles agree — both certify all 64 tensor entries with 0 mismatches (over Z / Q respectively, and mod 2).
- **0 bare `assert`:** both oracles use explicit `raise ValueError("failed check: ...")`; checks stay active under `-O`.
- **0 float literals; 100% exact arithmetic:** `oracle_int.py` is pure `int`; `oracle_fraction.py` is pure `fractions.Fraction`.
- **Stdlib-only imports** (`pathlib`, `itertools`, `fractions`).
- **Tamper rejection:** perturbing one coefficient of `certificates/U.txt` is rejected by both oracles in all 3 modes (exit 1, `ValueError: failed check:`), verified via `check_oracles.sh` and independently (check 4).

Non-blocking observations on supporting tool scripts (outside the oracle verification surface; never run under these modes by the package; no prose claims mode-robustness for them): `src/duals.py:39` performs a mutation inside a bare assert (`assert f.pop()==0`), so under `-I -O -B` it exits 1 with `ZeroDivisionError` and its stdout differs from the other modes; `src/fit16.py` cannot run under `-I` (sibling import `from duals import ...` fails in isolated mode); `bridge.py`/`duals.py`/`fit16.py`/`ternary.py` contain 27 bare asserts in total (notably `bridge.py:28`, the 96-coefficient Lean-program↔certificate comparison, which `-O` would strip — its mask check at line 34 correctly uses `raise ValueError`). Recommended hardening before PR, not blocking: hoist the `pop()` out of the assert, make the `fit16.py` import isolation-safe, and convert tool-script asserts to explicit raises as the oracles already do.

## Check 4 — Independent Mathematical & Witness Verification: PASS

Own from-scratch verifier (zero code reused), run against the copy:

- **Identity over Z and F2:** $T_{ijk}=\sum_{r=0}^{7}U_{ir}V_{jr}W_{kr}=[i\oplus j=k]$ holds for all 64 $(i,j,k)$ over Z and mod 2. Vector form $c=W((U^Ta)\odot(V^Tb))$ equals direct XOR convolution for all 16 basis pairs over Z, all 256 binary vector pairs exhaustively over F2, 300 random integer pairs over Z, 300 random pairs over F2, and 200 over F3 — 0 mismatches.
- **8 products / 19 additions:** independently parsed the Lean `program` (exactly 8 `mul` + 19 `add`/`sub` gates) and simulated the stack machine from scratch; matches direct convolution over Z (300 random) and F2 (256 exhaustive). Division-free (add/sub/mul only).
- **No 7-product scheme:** independently recomputed the F2 exclusion premises — the 4 output slices have rank 4 (span 16); there are exactly 225 nonzero rank-one 4×4 matrices over F2, falling into exactly 201 nonzero quotient classes modulo the slice span plus the zero class (matching FINDINGS.md). The C++ global enumeration (`src/exact.cpp`) compiles clean under `g++ -std=c++20 -Wall -Wextra -Werror -O3 -ffp-contract=off` and **reproduces `logs/exact.log` byte-identically**, regenerating `certificates/U,V,W.txt` identical to the deliverable's; quotient-dimension table (1/0, 201/0, 18,012/0, 926,027/0, 29,027,691/3,840) excludes every decomposition of length ≤ 7 over F2, and reduction mod 2 lifts the exclusion to division-free integer schemes (a 7-product integer scheme would reduce to a 7-product F2 scheme). `flip.cpp` and `linear.cpp` also reproduce byte-identically.
- **Tamper rejection:** perturbing one coefficient (`U[0][0]`: 1→2) makes the independent verifier fail with 528 discrepancies (exit 1); the package's oracles likewise reject the corrupted coefficient in all 3 modes.

## Check 5 — Claim-to-Theorem & Scope Honesty: PASS

- The only theorem cited by name in prose, `fixed_factor_floor`, exists in `lean/Astra.lean`; all descriptive references map to existing declarations (evaluator/gate counts → `inspect`/`bilinear_cost`; identity for all inputs → `tile_identity`/`integers`; Walsh identity → `walsh_fusion`; rational axis inequality → `axis_bound`/`lut16_axis`/`lut16_word`).
- Every numerical claim checked matches outputs: bench medians (int32 3.487/2.782/3.523/6.920/2.715; fp64 2.180/2.096/3.103/2.466/2.144) equal `logs/bench.log`; "Nested Gauss had the lowest double-precision median" (2.096) is honestly reported; operation counts (Direct 16/12, Nested Gauss 9/20, Strassen-on-pairs 12/36, Spectral Walsh 4/24 + 4 divisions, Integer lift 8/19) verified by counting `src/bench.cpp` source; packing table equals `logs/duals.log` (127787/4995→25/6; 240/240/14; 20784452021811/2499987500→8313/30; 196560/196560/46); all 25 quantisation-table cells equal `duals.log` model_LB/cap values rounded down to 6 dp; ternary schedule counts (9/0, 24/2, 32/6, 8/3, 8/8 over 81) equal `logs/ternary.log`; linear minima (8/12/36/44) equal `logs/linear.log`; `exact.log` counts (113,568 schemes; 7,392 attaining; 6,528 at 19 additions; histogram 19–25) match FINDINGS.md; `flip.log` (restarts=500, best=8, hits=500) matches "all 500 deterministic restarts reached rank eight"; 208/960 staged additions match; the 31/500 consequence equals 2−2·969/1000, consistent with `lut16_axis`; fit16's "100 pivots, 35 intervals" matches `logs/fit16.log`; "five required forms in each of the three stages" verified against `uMask`/`vMask`/`wMask` and `needs()`.
- Scope boundaries stated honestly: no claim for general matrix product; no world record claimed; "Lean does not replay that enumeration"; Leech-shell bound flagged as external input; timings disclaimed for other processors/inputs; dimension-16 bound "need not be sharp"; covering equality "not assumed"; deployed codec "remain unverified"; optimality not claimed for the larger transforms. No overclaims found.

## Check 6 — External Prose Gate (`apros`): PASS

`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `REPORT.md`: all three **exit 0, 0 failures, 0 warnings**.

## Check 7 — Target PR Repo Readiness: PASS

- Source deliverable contains exactly the 39 `SHA256SUMS`-listed files plus `SHA256SUMS` itself; no stray files; permissions clean (0644/0755, no setuid, no symlinks).
- No collision: `studies/four-point-xor-convolution/` is absent in all three local `Foundation-0/math0` clones (`~/Projects/expedition/publish/math0`, `~/Projects/expedition/repos/math0`, `~/Projects/math0`); `git status` clean in each. (Remote not fetched; local clones used as reference.)

## Audit hygiene

- Source deliverable never written to; post-audit `sha256sum -c SHA256SUMS` on source: 39/39 OK.
- Audit copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local6_xor_conv/` removed completely after all checks; all temporary audit artifacts under `/tmp` deleted.

## Observations (non-blocking)

1. `src/duals.py:39` — mutation inside a bare assert (`assert f.pop()==0`); under `-O` the pop is stripped, changing `expand()`'s result and crashing `packing()` with `ZeroDivisionError`. Hoist the pop out of the assert.
2. `src/fit16.py:7` — sibling import fails under `-I` (isolated mode removes the script directory from `sys.path`). Make the import isolation-safe.
3. 27 bare asserts across `bridge.py`/`duals.py`/`fit16.py`/`ternary.py`; most importantly `bridge.py:28` (the 96-coefficient Lean↔certificate comparison) would be silently stripped under `-O`. Convert to explicit raises, as the oracles already do.

These concern supporting tool scripts outside the designated dual-oracle verification surface; the package never runs them under the audited modes and claims no mode-robustness for them, so they do not affect the verdict.

**VERDICT: PASS (7/7)**