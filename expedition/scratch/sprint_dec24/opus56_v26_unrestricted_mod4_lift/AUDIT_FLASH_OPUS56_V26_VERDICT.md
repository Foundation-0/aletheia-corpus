# AUDIT FLASH — VERDICT

**VERDICT: PASS_WITH_PR_COPY_FIXES**

Blinded 7-Gate audit of `deliverable/` (53 files). CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`. All subprocesses capped (`timeout 60/120/180`). No `sleep` loops.

## Gate Summary

| Gate | Name | Result | Detail |
|---|---|---|---|
| 1 | Hygiene, Privacy & apros | **PASS** | 0 failures, 0 warnings. No home paths, secrets, `Co-Authored-By`, model/vendor/CLI names, or internal IDs in any of 53 files. `NOTICE`/`LICENSE.flips`/`LICENSE.paths` contain only license-required attribution URLs (CC-BY DeepMind, GPL-3.0, MIT). |
| 2 | SHA256SUMS Integrity | **PASS** | 53/53 OK. Zero binaries, `.o`, `.lake`, `__pycache__`. Total 336K — no 67MB cert streams in `deliverable/`. |
| 3 | Lean 4.37.1 Fresh Verification & Axiom Audit | **PASS** | 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/Mathlib. `lake-manifest.json` packages `[]`. `lake build --wfail` clean (15 jobs). `leanchecker --fresh` exit 0. All 14 headline theorems: `[propext, Classical.choice, Quot.sound]`. `.lake/` deleted post-check; SHA256SUMS re-verified 53/53. |
| 4 | Python R4 Parity & Zero Bare Asserts | **PASS** | AST scan: 0 bare `assert`s in both `.py` files. `small_cases.py` + `verify_witness.py` (f444 m1, optf444 m1) run under `-I -B`, `-I -O -B`, `-I -B -W error` — identical stdout, exit 0, zero ResourceWarnings. |
| 5 | C++ `-Wall -Wextra -Werror` & CodeQL pre-check | **PASS** | Both files compile clean (also `PW_WORDS=8` variant). `verify_cert.cpp`: all index arithmetic in `size_t`. `lift.cpp`: `w*64` products bounded (max 6399 for 4x4x5, max 511 for scan PW=8) — no overflow possible. Tamper test: flipped bit correctly rejected (exit 1). Full 65535-line cert stream passes, SHA-256 matches. /tmp binaries deleted. |
| 6 | Independent Mathematical Check | **PASS** | `(1,0)³ + (3,2)⊗(1,2)⊗(1,2) ≡ 2W (mod 4)` **confirmed** by independent script. `rk_{F₂}(W) = 3` **confirmed** (not sum of ≤2, is sum of 3). Flattening ranks `(2,2,2)` **confirmed**. Census `190 + 136 − 82 = 244/256` **confirmed**. `even_sum_halves_rank_le` Lean proof read line-by-line — sound (even-halving + odd-row shearing induction). `odd_mul_congr` proof sound. f444 m1 and optf444 m1 witness expansions independently replayed — pass. Boxscan log confirms `0` filter hits for all 4 schemes. Law-4 tags `N0`/`N1`/`N2 provisional` honestly stated. `R+2` caveat honestly labeled OPEN. |
| 7 | PR-Readiness for `Foundation-0/math0` | **PASS_WITH_FIXES** | See below. |

---

## Gate 7: PR-Readiness Checklist for `Foundation-0/math0`

**Target:** `studies/unrestricted-mod4-tensor-lifting/` (PR #99)

### File list (53 files, all verified)

```
data/seeds/{atgl,c3,f444,f445,optf444,optf445,path47}.fac
data/seeds/{LICENSE.flips,LICENSE.paths,NOTICE}
lean/{build.log,lakefile.toml,lake-manifest.json,lean-toolchain,leanchecker_fresh.log,print_axioms.log}
lean/Mod4Lifting/{Axioms,Core,Lift,Matrix,Rank1}.lean
lean/Mod4Lifting.lean
README.md
reproduce.sh
results/{c3_mode3_check.txt,f444_dual_cert_replay.txt,f444_dual_cert_sha256.txt,f444_mode1_witness_check.txt,lean_root_checker.log,small_cases.txt,witness_replays.txt}
results/scans/{boxscan.log,scan_all.log,scan_pass2.log}
results/witnesses/{atgl_mode1,atgl_mode2,c3_mode2,c3_mode3,f444_mode1,f444_mode2,optf444_mode1,optf444_mode2,optf444_mode3,optf445_mode1,path47_mode1,path47_mode3}.txt
SHA256SUMS
src/{lift.cpp,verify_cert.cpp,small_cases.py,verify_witness.py,run_scan.sh,run_scan2.sh,run_witnesses.sh}
```

### Tiny PR-copy fixes recommended (non-blocking)

1. **`lift.cpp` line 113** (`Elim::top`): `return w * 64 + 63 - __builtin_clzll(v[w]);` — `w` is `int`. Bounded by `KW_ ≤ 101` (largest case 4×4×5, NT=6400), max value 6399. **No overflow possible**, but CodeQL `cpp/int-overflow` may flag the `int` multiplication as a query candidate. **Fix:** cast to `size_t` or `int64_t`:
   ```cpp
   return static_cast<int>(static_cast<size_t>(w) * 64u + 63u - __builtin_clzll(v[w]));
   ```

2. **`lift.cpp` line 324** (scan's `top` lambda): same `w * 64` pattern. `w` bounded by `PW−1` (4 or 7). Max value 511. **No overflow possible.** Same fix recommended for CodeQL silence.

3. **`lean-toolchain`**: stays at `leanprover/lean4:v4.37.1` — matches recent `math0` PRs #421–#424. **No change needed.**

4. **`reproduce.sh`**: uses `-Wno-format-nonliteral` for `verify_cert.cpp` (defensive; the warning is not in `-Wall -Wextra`). Compiles clean without it under `-Wall -Wextra -Werror`. **No change needed.**

### CI + CodeQL prediction

With fixes 1–2 applied (or even without them, since no actual overflow exists), PR #99 should ship **100% CI + CodeQL GREEN** on first run. The code is warning-clean under `-Wall -Wextra -Werror`, the Lean package is Init-only with zero sorries and standard axioms, and all Python passes under strict flags.

---

## Auditor's Closing Statement

All 7 gates pass. The deliverable is hygiene-clean, integrity-verified, Lean-certified (fresh kernel replay, standard axioms only), Python-parity-clean, C++-warning-clean, and mathematically independently confirmed. The two recommended PR-copy fixes are cosmetic (int→size_t casts for CodeQL silence) and do not affect correctness. The `R+2` exclusion is honestly labeled OPEN. **Ready to ship.**
