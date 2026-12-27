# Blinded Independent Verification Audit — Reversible Pebbling Thermo Deliverable

## VERDICT: PASS

All seven mandatory checks passed. The sealed deliverable is byte-identical before and after the audit, all builds and replays ran only inside an isolated snapshot (since removed), and every quantitative claim spot-checked independently reproduced exactly.

## Check Table

| # | Check | Result | Key evidence |
|---|-------|--------|--------------|
| 1 | Pre-audit checksums + isolated copy | PASS | `sha256sum -c SHA256SUMS` = 12/12 OK (exit 0); 0 `.lake/`/`__pycache__`/`.pyc`; copied to SSD snapshot, snapshot re-verified 12/12 OK |
| 2 | Static hygiene scan | PASS | 0 bare `assert` (AST) in both Python files; 0 forbidden leaks (`/home/`, usernames, `V6`–`V13`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, em-dash U+2014, AI model/vendor/CLI names) across all files; only expected Lean-tool reference in `check.sh` |
| 3 | 3-mode Python parity & oracle integrity | PASS | All 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0, empty stderr, byte-identical stdout (md5 `aed81f85…`); generated `receipt.json` byte-identical to sealed (md5 `23f5a6cf…`); 30/30 genuine accepted, 50/50 tampered rejected with predicted tag, 6/6 malformed rejected, 31/31 obstruction tags, 29004 exact checks; checker returns computation-derived fault tags (e.g. `heat(c,volts)==energy`), not hardcoded passes |
| 4 | Lean 4 formal verification + independent axiom audit | PASS | Zero imports (Init-only), 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`/`Mathlib`; `check.sh` exit 0, build with zero warnings, fresh-kernel replay OK; independent `#print axioms` audit: 202 declared == 202 checked, 0 missing, 0 `sorryAx`, 0 custom axioms, all within `{propext, Classical.choice, Quot.sound}` |
| 5 | Independent zero-shared-code spot-audit | PASS | 19/19 independent checks pass (standalone script, zero imports from package) — see summary below |
| 6 | External prose gate (`--dupes --strict`) | PASS | 0 failures, 0 warnings across README.md, FINDINGS.md, REVERSIBLE_PEBBLING_THERMO_REPORT.md (exit 0) |
| 7 | Cleanup + post-audit checksums | PASS | Snapshot directory confirmed removed (`ls`: No such file or directory); post-audit `sha256sum -c` = 12/12 OK (exit 0); 0 stray artifacts in deliverable |

## Spot-Audit Summary (Check 5, independent reimplementation)

All values computed from first principles with exact rationals and an independent BFS over bitmask game states:

- Clean reversible reach `2^(s-1)`: s=3 → **4** (confirmed by BFS farthest-node = 4)
- Dirty reach `2^s - 1 + e*2^(s-2)`: s=3, e=0 → **7**
- Minimum clean erasures `ceil(n/2^(s-2)) - 2`: n=100, s=5 → **11**
- Least reversible moves at n=8, s=4: independent BFS → **25**; Bennett halving schedule length `3^3` → **27**, replayed as legal, ends single pebble on node 8, peak ≤ 4 pebbles — confirming 25 < 27 (Bennett not optimal)
- Stepwise charging `C*V^2/(2N)` at C=2, V=3, N=6 → **3/2**
- Pareto wall `R*Q^2*L^2/T` at R=2, Q=3, L=25, T=100 → **225/2**
- Noisy dual floor `(A/t + B*t)^2 >= 4AB` at A=18, B=1/2: unique optimum `t*=6` (t=5 and t=7 both strictly worse), loss **6**, `4AB=36`, and `2*B*t0*L = 150` at L=25, B=1/2, t0=6
- Ancilla bank exhaustion `floor(1000/6)` → **166**

## Pre-ship fixes

None.
