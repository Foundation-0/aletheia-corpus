# Findings Receipt: OptiFab Hinged Cayley–Rodrigues Atlas (`EXP-SUBQ-LZ3`)

- **PR:** https://github.com/aska-physical/optifab/pull/36 (`feat/hinged-cayley-rodrigues-chart-switch` -> `main`)
- **Commit SHA:** `56a73ee7b73e4aa9589e49d191cf5629669ee4f4` (`studies/hinged-cayley-rodrigues-chart-switch/`, 10 files)
- **Certificate SHA-256:** `b4a3d42884e7a2adfd9c76b0932118d983a396c65a251a7520d1503c1a6db4a2` (`schema=cayley_atlas.v1`)
- **CI Status:** `12/12` checks green (`verify` Python 3.10–3.14 push+PR + `verified bar` push+PR; 0 failing/skipped)
- **Audit Gate:** `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene` **PASS** (10 files, 0 leaks, 0 bare asserts, 0 Lean/safety/host findings); banned-token scan 0 leaks; `apros` applied to `STUDY.md` & PR body

## Independent Audit Defects Caught & Fixed Pre-Ship
1. **Lean tautologies & duplicates removed:** Original draft had 9 syntactic `X = X` tautologies (`cayley_numerator_m*`) and 9 flipped duplicates (`handoff_continuity_row*`). Replaced with non-tautological named-definition proofs of `c_ij = m_ij`, the defining Cayley linear equation `(w I - [v]_x) M(q) = N(q)(w I + [v]_x)`, all 3 hinged charts (`x`/`y`/`z`), and constructive `four_chart_universal_cover` (`0 < a^2 /\ ||u||^2 <= 3`).
2. **Python read-only verifier fix:** Original `verify_cayley_atlas.py` silently overwrote `certificate.json` before validating. Changed default mode to read-only verification (with `--write` for generation), added full Cayley-equation + all-256-step active-chart matrix & exact peak `||u||^2` checks, and added 12 `rehash_set` semantic counterexamples (recomputing `inputs_sha256` + `results` so rejection is purely mathematical).
3. **C11 benchmark & guard fixes:** Replaced hoistable constant-input `clock()` benchmark with un-hoistable C11 `timespec_get` 512,000-step trajectory benchmark with loop-carried data dependency; added missing `qnorm > 0` check on `composition_pairs`, removed unused var, fixed `argc` check, and matched Python stdout byte-for-byte.

## Verified Stats (Exact Multi-Basis Replay)
- **Lean 4 (`lean/CayleyAtlas.lean`, `Init`-only, 0 Mathlib):** `146/146` universally quantified constructive theorems (`45 CayleyZero` + `101 CayleyAtlas`), `146/146 []` zero-axiom `#print axioms` receipts, 0 `sorry`/`axiom`/`admit`/`native_decide`/tautologies; serialized `lake build` RC=0, `leanchecker --fresh CayleyAtlas` RC=0.
- **Python (`python/verify_cayley_atlas.py`, stdlib exact `int`/`Fraction`, 0 bare asserts):** R4 parity PASS (`-I -B`, `-I -O -B`, `-I -B -W error`), read-only hash-immutable, rejects tampered copy.
- **C11 (`src/cayley_atlas_cert.c`, checked `__int128`):** `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` & ASan/UBSan/LSan (`detect_leaks=1`) 0 warnings/leaks, byte-identical to Python; `--bench` `48,666,583 steps/s` (`-O3`).
- **Certificate Checks:** 8 quats (72 ortho, 8 det, 72 Cayley-eq, 4-chart equiv, 8 pigeonhole), 6 comp pairs (54 entries), 16 antipodal exact controls (0 defect) + `binary64` `k=28` loss `1/1`, 256 traj steps (81 chart0, 175 chart1, 256/256 active matrix checks, peak exact `||u||^2 = 193773/65536 < 3`, 2 handoffs, 0 chatter, 0 singular), `96/96` mutants rejected across 8 classes (0 false accepts).
- **End-to-End & Cleanup:** `./check.sh` -> `cayley_atlas_end_to_end=PASS`; `/tmp/work_lz3_optifab` removed after push+PR+CI green.
