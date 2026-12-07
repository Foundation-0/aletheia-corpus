# BLIND_AUDIT_Q126_ARM3_GLM53

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q126_ARM3_GLM53.json` (`sha256:547fec7f710dc8df`)

# ARM 3 Blinded Verification Audit — EXP-Q126 / Track S258

Verification method: full read of all six files plus live read-only re-execution (exact-Q oracle, C11 parity/ISA/ASan checks, dataset rebuilds, verdict re-derivation, report re-render). Repo left untouched (no `__pycache__`/`.pyc` created).

## Checklist Results

**1. Exact-Q Tile-Wave Oracle — PASS**
- Strict `Fraction`/`int` only: sole import is `Fraction` (`exact_q_tile_oracle.py:44`); live AST audit = zero float literals, zero `float` names, zero `math` imports; zero bare `assert`s (guards at `exact_q_tile_oracle.py:47-49`), independently enforced by `test_arm3_tile_moe.py:139-153`.
- Non-vacuous proofs: Q1 exhaustive composition grids (455/680/969 compositions, `exact_q_tile_oracle.py:184-270`) with conservation `B_tile·W − Waste == S` checked per composition (`:211-212`), constructive minimizer hitting both lower bounds on 7 hardware shapes (`:272-316`); Q2 verifies ΔW=−1, ΔWaste=−B_tile, exact rational ΔΦ₃ identity across 4 cases incl. R5-overflow worse (`:326-391`); Q3 strict wave-0 monotonicity, boundary step-down, sharp p=3 wall identities, suction mirror, exact reciprocal sweep (`:394-476`). Live oracle re-run reproduces the embedded results in `ARM3_RESULTS.json` **bit-exactly**.

**2. Real C11 AVX2 Tiled MoE Kernel — PASS**
- Genuine tiled SIMD: tile8 (8 YMM FMA accumulators, `tile_moe_kernel.c:450-515`), tile16 (`:517-591`), INT8 `_mm256_madd_epi16` path (`:1135-1193`); shipped `.so` confirmed GCC-16.2.1-compiled with real VEX `vfmadd231ps %ymm` instructions (so `TM_NO_VEC` scalar reference, `:40`, is genuinely un-vectorized).
- d=256, B_tile=8/16, E=8/16 (`run_arm3_tile_moe.py:410-413,449-452`; kernel enforces B_tile∈{8,16} at `tile_moe_kernel.c:260`). Partial straggler tiles exercised (B=29/37, `tile_moe_kernel.c:1370-1376`).
- Parity re-executed live, bit-identical to saved: FP32 max errs 2.98e-7 / 2.38e-7 / 4.77e-7 (all ≤ 4.77e-7, `ARM3_RESULTS.json:4845-4867`); INT8 diff=0 with exact checksums (`:4879,4886`).
- Honest timing: `CLOCK_MONOTONIC_RAW` (`tile_moe_kernel.c:61-67`) bracketing the full core incl. bucketize/pad/scatter (`:798-808,922-944`), warmups, anti-DCE volatile sink (`:50`), 31 trials, thermal-drift-cancelling interleaved round-robin (`run_arm3_tile_moe.py:1616-1694`). ISA −1 sentinel and ASan+UBSan (`rc=0`, empty stderr, `TILE_MOE_SAN_PASS`) both re-verified live.

**3. Matched-Control & 3-Shift Fairness — PASS**
- Param counts identical for all 7 routers: 7344 (M6) / 3944 (synth) — layout fixed (`run_arm3_tile_moe.py:1046-1048`), runtime-enforced (`:1737-1743`).
- Identical seeds {42,137,2026} and identical per-seed batch order for every router (`:55,1449`); confirmed per-seed in results for all 3 regimes.
- Zero leakage: M6 group-disjoint hard guards (`:699-702`), train-only vocab/IDF/cue stats (`:704-753`), corpus SHA pinned and live-verified (`:83,689`); synthetic splits from disjoint RNG streams, meta-hash matches live rebuild; no val/test-based model selection.
- Zero frozen walls / aux loss / bias step for M_inst: state updates gated to B2/B3 only (`:1482-1503`), aux to B1 only (`:1344-1357`); M_inst pressure uses only instantaneous in-microbatch counts (`:1077-1108`).

**4. R5 Falsification Controls — PASS**
- `R5_inverted_tile_pressure` is a real trained router kind through the real router and C11 kernel (`run_arm3_tile_moe.py:1711,1077-1108` invert=True, interleaved silicon timing); `R5_shuffled_labels` = inst router with deterministically shuffled train labels (`:1712,1426-1431`). Both domain-valid.
- All 15 KG_4 checks recomputed from raw results and match: eff-expert drops 4.10/2.02/1.77 ≥ 1.5; shuffled F1 0.186/0.227/0.261 within 0.28/0.32 limits; waves/ns/CV all worse than M_inst.

**5. Programmatic Verdict, Report Fidelity & Law-4 Honesty — PASS**
- `derive_verdict` (`run_arm3_tile_moe.py:1808-1994`) reads only results fields; re-derivation from disk JSON reproduces `ARM3_VERDICT.json` **exactly**, and `render_report` reproduces `ARM3_REPORT.md` **byte-for-byte** (this also resolves the benign mtime skew: `.py`/report at 19:35 vs results/verdict at 19:33 — current code is artifact-consistent). Mutation tests prove zero hardcoded booleans (`test_arm3_tile_moe.py:365-395`).
- Full provenance chain verified live: results/interpose/`.so`/`tile_moe_san` SHA-256 all match.
- KG_3=PARTIAL honestly classified: m6 ΔF1 vs B0 = −0.0528 > 0.025 pre-committed tolerance (`ARM3_VERDICT.json:79-85`), openly displayed (`ARM3_REPORT.md:81,85`); overall PARTIAL via the pre-committed rule (`run_arm3_tile_moe.py:1941-1946`); N0 note honestly flags pending external verification and credits prior art. The gate failing its own tolerance (rather than being loosened) is positive evidence of integrity.

## DEFECTS:
1. **[P2]** `exact_q_tile_oracle.py:35-41` — module docstring claims Q4 proves M_inst_tile_p3 "hits the exact lower bound W == ceil(2B / B_tile) with 0 straggler spills" across scenarios *including* the non-multiple (E=8, B=54, B_tile=8); on that scenario inst W=15 > lower bound 14 (per the oracle's own data and `ARM3_REPORT.md:34`). The precise claim is correctly stated in the function comment (`exact_q_tile_oracle.py:597-600`) and enforced in the pass condition (`:601-617`) — header-summary overclaim only; no impact on gates, proofs, or data.
2. **[P2]** `tile_moe_kernel.c:11-12` — asserted strict compile flags (`-std=c11 -Wall -Wextra -Werror`) are not reproducible from the audited file set (no build script; binaries live outside the repo). Mitigated: SHA-pinned binaries verified live (GCC `.comment`, real AVX2/FMA opcodes, sanitizer pass, parity re-execution).

No P0/P1 defects found.

**OVERALL VERDICT: PASS**
