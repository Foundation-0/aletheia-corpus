# Audit Flash Verdict — lpi394 stage2 avian ML synthesis deliverable

## VERDICT: PASS

Blinded cross-family verification audit conducted on an isolated SSD copy
(`~/.cache/aletheia-snaps/audit_lpi394_stage2`, since removed). The deliverable
directory was never modified; pre- and post-audit checksums are identical
(15/15 OK both times). All builds, Lean checks and Python runs executed inside
the isolated copy with thread caps applied (`OMP_NUM_THREADS=4` etc.,
`CUDA_VISIBLE_DEVICES=""`). No `pkill`/`killall` used; `leanchecker --fresh`
run exactly once; no `leanchecker --help`.

## Check table (all 7 mandatory checks)

| # | Check | Result | Key counts / exit codes |
|---|-------|--------|--------------------------|
| 1 | Pre-audit checksums + isolated copy | PASS | `sha256sum -c SHA256SUMS`: 15/15 OK, exit 0; 16 files copied cleanly to snapshot `pkg/` |
| 2 | Static hygiene scan | PASS | 0 bare `assert` in `run_benchmarks.py` and `verify_exact_oracle.py` (ast parse); 16/16 files scanned for forbidden strings; 0 stray `.lake/`/`__pycache__/`/`.pyc` |
| 3 | 3-mode Python parity & oracle integrity | PASS | `verify_exact_oracle.py`: exit 0, empty stderr, byte-identical stdout (SHA256 `ff9a424f…b12f8d`) in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), matching the SHA recorded in `oracle_replay.txt`; `check_replay.sh`: exit 0, empty stderr, output byte-identical to `oracle_replay.txt`; `run_benchmarks.py` reproduces `results.json` byte-identically in all 3 modes; real raising `check()` (ValueError), computed total 13,276 checks, no hardcoded pass outputs |
| 4 | Lean 4 formal verification | PASS | `Init`-only import (no Mathlib); 0 forbidden constructs (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`); 37 theorems, 0 lemmas; `check.sh` exit 0 (`lake build` 5 jobs OK, `leanchecker --fresh` passed, 37 axiom checks); independent auditor-written `#print axioms` script: 37 declared == 37 checked, 37/37 depend only on `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 custom axioms |
| 5 | Independent zero-shared-code spot-audit | PASS | 61/61 independent checks passed (script imports nothing from `pkg/`); details below |
| 6 | External prose gate `--dupes --strict` | PASS | exit 0; `README.md` PASS, `FINDINGS.md` PASS, `AVIAN_ML_SYNTHESIS_REPORT.md` PASS; 0 failures, 0 warnings |
| 7 | Cleanup & post-audit checksums | PASS | snapshot removed (0 matches remaining); post-audit `sha256sum -c`: 15/15 OK, exit 0; deliverable still exactly 16 files, no strays |

## Static hygiene detail (Check 2)

Forbidden-string scan across all 16 files covered: `/home/`, personal
usernames, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`,
`WhyPeel`, em-dash (U+2014), and model/vendor/CLI names. Exactly 3 hits, all
the string `leanchecker` (in `lean/check.sh` lines 6–7 and `lean_replay.txt`
line 3). Inspected and judged legitimate: `leanchecker` is the Lean proof-replay
tool that the audit protocol itself mandates (`leanchecker --fresh`); it is a
verification-toolchain reference, not an AI model/vendor/CLI leak. No other
hits of any kind.

## Independent zero-shared-code spot-audit summary (Check 5)

Auditor-written script, parsing `results.json` from scratch, importing nothing
from `pkg/`. 61/61 checks passed:

- **Headline table (8/8 rows reproduced exactly from raw per-seed scores):**
  offset 5 / 512 / step 15/8: centred 929/1024 vs one-sided 820/1024;
  tracking: centred 857/1024 vs diagonal 968/1024; consensus depth 64:
  calibrated 3638/4096 vs mean 4096/4096; source depth 64: calibrated
  2927/4096 vs dense 4096/4096; feedback lag 8: safe 2131/4096 vs
  replay(`predict`) 4096/4096; joint retrieval 256: order 2 1587/2048 vs
  hybrid 2048/2048; latest binding 256: order 2 1788/2048 vs pure 2036/2048;
  seven stages total ticks (16 pooled traces): two credits 49965 vs barrier
  55522.
- **Slots:** order 2 = 3,180; exact table = 14; dense controls = 510
  (arms `bias`/`hybrid`/`pure`/`rotary`, matching the report's "each dense
  control" row).
- **Rotating straggler:** savings 480/960/1440 for M = 3/5/7, each equal to
  barrier − free and each ≥ the independently recomputed floor
  `(b−a)((M−1)q−M)` = 464/944/1424 (q=16, a=3, b=19). Credit 1 slower than
  barrier in all three pooled runs; credit 8 == free in all three.
- **Statistics:** all 1,988 two-sided exact sign tests recomputed from raw
  scores — per-seed differences, deltas, W/T/L counts and raw p-values match
  the ledger with 0 mismatches; Holm-Bonferroni step-down over the single
  1,988-family matches all 1,988 recorded adjusted values with 0 mismatches;
  zero rejections at α = 1/20; 999 unanimous 16/16 tests all have raw
  p = 1/32768; minimum adjusted p = 1988/32768 = 497/8192 (verified as the
  Holm step-down maximum).
- **Stability condition (exact arithmetic):** implemented an independent
  complex-rational Schur-Cohn recursion over Q(i). On a 520-point rational
  grid: all 260 points satisfying `4q² < b²p(4−p)` are Schur-stable; all 260
  violating points are not strictly stable (condition is tight); 10
  exact-boundary points detected as borderline; explicit boundary witnesses
  (p=2, q=−b) confirmed z = i is an exact root with |z| = 1.
- **Critical delay (rigorous rational interval arithmetic):** at K = 4/25,
  η = 1/10, χ = 1, solving χ²ω⁴ + η²ω² = K² and τ_c = arctan(η/(χω_c))/ω_c
  with integer-sqrt and alternating-series error bounds gives
  τ_c ∈ [0.631488627830684268…, 0.631488627830684268…] (interval width
  ≈ 5×10⁻⁶³), strictly inside (0.631488627830684, 0.631488627830685), and
  τ_c ≥ η/K = 0.625. Double-precision cross-check agrees.

## Lean axiom breakdown (Check 4)

| Axyom set | Theorems |
|-----------|----------|
| `[propext, Classical.choice, Quot.sound]` | 37/37 |
| `sorryAx` | 0 |
| custom / non-standard axioms | 0 |

Declared (37) == checked (37) in both the package's `check.sh` and the
auditor's independent `#print axioms` script (different extraction method —
Python regex vs awk — different generated Lean file, different output parsing).
`lean_replay.txt` matches the fresh `check.sh` output except the lake build
timing line (1.7s fresh vs 2.2s recorded), which is expected nondeterminism.

## Pre-ship fixes

None. No failures, no warnings, no hygiene leaks, no statistical or formal
discrepancies found. The deliverable is byte-stable before and after audit
(15/15 checksums OK both times) and safe to ship as-is.

## Audit notes (non-blocking observations)

1. `FINDINGS.md` uses display names that map to ledger arm names: "Replay" =
   `predict` (feedback family), "dense slots 510" = the dense-control arms
   `bias`/`hybrid`/`pure`/`rotary` (retrieval family). Both mappings are
   consistent with the protocol descriptions in `AVIAN_ML_SYNTHESIS_REPORT.md`.
2. The only forbidden-string scan hits are the `leanchecker` tool name in
   `lean/check.sh` and `lean_replay.txt` — a mandated verification-toolchain
   reference, not a leak.
3. `oracle_replay.txt` is a composite transcript of `check_replay.sh` output
   (not raw script stdout); the fresh 3-mode stdout SHA256
   (`ff9a424f…b12f8d`) matches the per-mode SHAs recorded inside it exactly,
   and a fresh `check_replay.sh` run reproduces the file byte-for-byte.
