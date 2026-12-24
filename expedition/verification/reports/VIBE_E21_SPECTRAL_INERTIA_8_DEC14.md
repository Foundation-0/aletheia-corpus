# Blinded Adversarial RO Audit Report — `Foundation-0/spectral-inertia#8` (`VIBE-E21`)

- **Target PR:** [`Foundation-0/spectral-inertia#8`](https://github.com/Foundation-0/spectral-inertia/pull/8) (`feat/hollow-involution-mixed-discriminant`, add-only `14` files in `studies/hollow-involution-mixed-discriminant/`)
- **Audited Commit:** `27eb1c7280f512fdbd6ee58aac6e6d7068908c3b` (`state=OPEN`, `mergeable=MERGEABLE`, `mergeStateStatus=CLEAN`, base `main@5483bcc55d7a7264bc3e923153d75f2ccd187078`, `14` added files, `5,512` additions, `0` deletions; `PR_8.diff` `5,596` lines, strictly add-only)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell calls, 100% blinded prompt `7,311 B` verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `71.2s`, `steps=6`, `541,920` input / `318,464` cached / `5,303` output tokens, `56` `read_file` calls reading `15/15` snapshot files completely — all `14/14` PR files + all `5,596` lines of `PR_8.diff`)
- **Snapshot Lifecycle:** Exported exact `27eb1c7280f512fdbd6ee58aac6e6d7068908c3b` PR files (`14/14`) + `PR_8.diff` into `$HOME/.cache/aletheia-snaps/si8_audit/`, ran offline checks on an isolated scratch copy, locked snapshot `chmod -R a-w` before reviewer invocation, then cleaned up (`chmod -R u+w`, `rm -rf`, `rmdir` parent) and verified both snapshot and parent directory deleted post-verdict.
- **Live GitHub CI (`gh pr checks 8 --repo Foundation-0/spectral-inertia`):** **3/3 GREEN** (`0` failing, `0` pending, `0` skipped, `0` cancelled) — `CodeQL`, `CodeQL/Analyze (c-cpp)` (`55s`), `CodeQL/Analyze (python)` (`39s`).

---

## 1. Overall Verdict

- **OVERALL VERDICT:** **`PASS`** (**`0` blockers**, `0` majors, `0` minors, `3` harmless `info` notes).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS`** (`0` blockers; all `14/14` study files and all `5,596` diff lines read completely).
- **Independent Offline Corroboration:** Exact-$\mathbb{Q}$ Python 3-mode R4 parity, `36/36` mutation suites (`16/16` inline + `20/20` single-site source + negative control), strict ISO C11 (`-O3` `--bench 2000` + ASan/UBSan `0` stderr, byte-identical JSON), Stage-1 CPU probes (`stage1_cpu_probes.py --json`), AST/Lean static scans, and hygiene/leak scans all **PASS** with `0` discrepancies and `0` leaks.
- **Note on Lean Build Scope (Host RAM Guard):** Because host `MemAvailable` was `1,239 MiB` during this audit, heavy `lake build` was intentionally NOT re-executed locally; Lean soundness was audited via complete line-by-line inspection of `Basic.lean` (`1,691` lines), `VerifyAxioms.lean` (`153` lines), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `check.sh`'s elaborated-env + `leanchecker --fresh` harness, plus automated static verification of `0` forbidden tokens and exact `152` public / `2` private theorem parity.

---

## 2. Independent Mechanical Reproduction (Offline CPU, `<200 MiB` RAM)

Executed on an isolated writable scratch copy (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `PYTHONDONTWRITEBYTECODE=1`):

- **Sealed Certificate Integrity:** `certificate.json` `SHA-256 = c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370` (matches `README.md:8,17`, `STUDY.md:11,133`, and PR description identically). Note: the study uses direct byte-comparison against `certificate.json` via `cmp -s` + `--verify` rather than a separate `SHA256SUMS` file.
- **3-Mode Isolated Python Parity (R4):** `python/verify_hollow_mixed_disc.py --json` under `-I -B`, `-I -O -B`, and `-I -B -W error` produced byte-identical outputs matching `certificate.json` (`cmp -s` `RC=0` on all pairs), and `--verify certificate.json` returned `EXACT_Q_VERIFY_PASS sha256=c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370`.
- **Adversarial Mutation Suites (`36/36` Killed, `0` Survivors):**
  - `python/verify_hollow_mixed_disc.py --mutate`: `MUTATION_SUITE_PASS 16/16 killed (0 survivors)`.
  - `python/run_mutation_suite.py`: `SINGLE_SITE_SOURCE_MUTANTS_PASS 20/20 killed (0 survivors, negative control PASS)`.
- **Strict ISO C11 Dual-Build Verification (`0` `__int128` extensions):**
  - `cc -std=c11 -Wall -Wextra -Werror -pedantic -O3`: compiled with `0` warnings; `--bench 2000` printed `C11_BENCH_OK iters=2000` and emitted JSON byte-identical to Python and `certificate.json`.
  - `cc -std=c11 -Wall -Wextra -Werror -pedantic -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`: compiled with `0` warnings; executed with `0` bytes on stderr and emitted JSON byte-identical to Python and `certificate.json`.
- **Stage-1 CPU Empirical Probes (`python/stage1_cpu_probes.py --json`, `seed=20261213`):**
  - **Probe 1 (`probe_1_hollow_involution_conditioning`):** `verdict=VERIFIED`, `verdict_HI_2eval_selection=VERIFIED`, `verdict_comp_flip_GHA=VERIFIED`, `verdict_comp_flip_FWHT_dyadic_half=FALSIFIED_DYADIC_SYMMETRY`; `max_frame_involution_residual = max_hollow_residual = 1.9968471320908066e-12` (`<= 2.00e-12`); `max_spectral_reflection_residual = 1.2434497875801753e-14` (`<= 1.25e-14`); all `7/7` regimes match `STUDY.md:83-89` (`GHA r=3..16`: `+61.93%`, `+116.07%`, `+223.04%`, `+272.71%`; `FWHT r=4..16`: `+288.71%`, `+278.56%`, `+157.48%`, with `FWHT` `blk_comp` `0.00%`/`0.00%`/`null` and `HI_2eval` nonsingular rates `100%`/`25%`/`2%` vs `rnd2best` `81%`/`50%`/`30%`).
  - **Probe 2 (`probe_2_mixed_discriminant_bethe_gap`):**
    - Raw uncoupled $\log D_2 - \sum \beta$: `FALSIFIED` (`r_drq=0.1242`, `rho=0.0678`, `r_pool=0.3891`, `r_comm=-0.0147`, commuting null `5.775218...`, `0/100` seeds).
    - Coupled $\log D_2 - M$: `PARTIAL_NONZERO_COMMUTING_NULL_AND_UNSTABLE_SWEEP` (`r_drq=0.4359`, `rho=0.3993`, `r_pool=0.2563`, `r_comm=0.5533`, commuting null `0.685961... <= log 2`, `73/100` all-3 / `100/100` DRQ, `r_drq` med `0.4471`, `r_pool` `[0.1739, 0.3629]`).
    - Congruence duality $\Gamma - M$: `VERIFIED` (`r_drq=0.5344`, `rho=0.6383`, `r_pool=0.4068`, `r_comm=0.6263`, commuting null `4.440892e-15 <= 4.45e-15`, commuting DRQ pinch error `1.768770e-14 <= 1.77e-14`, `100/100` all-3 seeds, `r_drq` `[0.4751, 0.6084]` med `0.5323`, `r_pool` `[0.3321, 0.4770]` med `0.4042`).
  - **100% numeric parity** between live JSON output and `STUDY.md`/`README.md` (including exact rational lifts `164589803/250000000 = 65.835921%`, `11832211/50000000 = 23.664422%`, and Evko lift `53.551779% -> +53.5518%`).
- **Static AST, Lean Token & Hygiene Audit (`14/14` PR files + `PR_8.diff`):**
  - `0` bare `assert` statements across all `3` Python files (`ast.Assert`).
  - `0` forbidden Lean tokens (`sorry`, `admit`, `axiom`, `native_decide`, `Classical`, `unsafe`, `implemented_by`, `extern`, `partial def`, `Mathlib`) after comment stripping.
  - Syntactic Lean theorem parity: exactly `152` public theorems in `Basic.lean` matched 1-to-1 (`missing=[]`, `extra=[]`) against `152` unique `#print axioms` entries in `VerifyAxioms.lean`, plus `2` private helper theorems (`HollowMixedDisc.Witnesses.nat_add_assoc_pure` at `Basic.lean:1580`, `HollowMixedDisc.Witnesses.nat_lt_add_succ` at `Basic.lean:1585`) matching `check.sh:248-251`'s `required_priv`.
  - `0` host paths (`/home/`, `/Users/`), `0` secrets/tokens, `0` internal tracking tags (`N0/N1/N2`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `#45xx`, `aletheia`, `swarm`), `0` AI/model/vendor/CLI names, `0` `WC_PRIV` / White Circle leaks, `0` draft markers (`TODO`/`FIXME`/`TBD`/`[Pending`), `WEIGHTS=0`, `0` `__int128` in C source (the only regex hit is the defensive ban `grep -q "__int128"` in `check.sh:69`), and `0` non-flag US `-ize` spellings in `README.md`/`STUDY.md` (`fsanitize`/`sanitize` are GCC flag tokens).
  - `bash -n check.sh` passed cleanly.

---

## 3. Findings Table (Blinded Reviewer + Verified Line Citations)

| Severity | Source | Location | Finding | Recommended Action |
| :---: | :---: | :--- | :--- | :--- |
| **info** | Blinded | `python/verify_hollow_mixed_disc.py:686,691` | Internal cross-check guards (`require(V_q == Fraction(2, 3) ...)`, `require(D3_18 == 1944 ...)`) check computed values against expected literals, while every serialized JSON field is computed directly from verified exact arithmetic (e.g. `Fraction(D3_18, denom ** 3)`). Zero hardcoded mathematical outputs exist in the emitted certificate. | None required |
| **info** | Blinded | `README.md:17`, `STUDY.md:11` | Under a strict read-only audit, `certificate.json` SHA-256 (`c5b19feb...b599370`) could not be hashed by the external reviewer directly; independently confirmed exact by mechanical `sha256sum` and structurally enforced via `check.sh:57-61`. | None required |
| **info** | Blinded | `check.sh:77-80` | C11 `--bench 2000` prints `C11_BENCH_OK iters=2000` to stderr, which `check.sh` displays without treating as an error (whereas the ASan/UBSan run at `check.sh:91-99` fails closed on any non-empty stderr). Clean and intentional. | None required |

---

## 4. Section-by-Section Audit Summary

### (a) Mathematical Validity, Non-Vacuity & Multi-Oracle Soundness
- **Pure-`Init` Lean `4.36.0` (`Basic.lean` `1–1,691`, `VerifyAxioms.lean` `1–153`, `lake-manifest.json` `"packages": []`):** Uses `prelude` + `Init.*` only (`0` Mathlib). All universal algebraic theorems (`BlockRing.*`, `Mat2.reflection`, `Mat3.reflection`, `paired_hollow_det`, `mixedDisc2_congr`, `mixedDisc3_congr` valid for singular `T`, `permanent2`/`3`, `mixedDisc3_e1`/`e2`/`e3`, `blowup_mixedDisc2_parametric`, and `blowup_ratio_exceeds_quarter_n` $\forall k \ge 1$) are non-vacuously instantiated by concrete ring instances (`intRing`, `sqrt3Ring`, `sqrt5Ring`, `alphaRing`) and concrete witness proofs. `by decide +kernel` executes the trusted Lean kernel `decide`, not `native_decide`. The cleared-denominator blowup inequality $n(64n^3) < 4(16n^4 + 24n^2 + 1)$ reduces algebraically to $96n^2 + 4 > 0$ for all $n = k + 1 \ge 1$.
- **Exact-$\mathbb{Q}$ Python (`verify_hollow_mixed_disc.py` `1–866`):** Pure stdlib (`int`, `fractions.Fraction`, `math.isqrt` only), `0` floats, `0` bare `assert`s, mutually exclusive CLI modes, all certificate fields computed directly.
- **Strict ISO C11 (`hollow_mixed_disc_cert.c` `1–1,118`):** Pure `int64_t` with `0` `__int128` extensions; worst-case intermediate products (bracket squares $\approx 5.0 \times 10^{16}$, `frac_lt` cross-products $\approx 9 \times 10^{16}$) sit safely below $2^{63} - 1 \approx 9.22 \times 10^{18}$, `i64_abs`/`frac_make` guard `INT64_MIN`, `strtol` validates `errno`/`endptr`/range (`L1094–1095`), and `emit_json` checks `ferror`/`fflush` (`L1082`).
- **Verification Harness (`check.sh` `1–330`):** Fail-closed (`set -euo pipefail`), AST bare-assert check, 3-mode Python parity, 36-mutant suites, dual C11 `-O3` + ASan/UBSan (`-fno-sanitize-recover=all`, empty stderr enforced), atomic `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + `flock(LOCK_EX)` lock spanning build/audit/replay, elaborated-environment public + private theorem extraction (`privateToUserName?`), exact set-equality check against `VerifyAxioms.lean`, `leanchecker --fresh`, and `--allow-partial` never prints `ALL CHECKS PASSED.`.

### (b) Cross-Document & Empirical Probe Parity
- All exact rationals, brackets, lifts, and identities match verbatim across `README.md`, `STUDY.md`, `certificate.json`, `verify_hollow_mixed_disc.py`, `hollow_mixed_disc_cert.c`, and `Basic.lean`.
- `stage1_cpu_probes.py` (`1–894`) matches every claim and table entry in `STUDY.md:75–110`, including Gram eigendecomposition baseline matching, exact 64-bit integer `FWHT` partition costs (with explicit overflow guard), deterministic `1e-12` tie-to-$S$ preference, honest `FALSIFIED_DYADIC_SYMMETRY` (`blk_comp` on Sylvester half-splits) and `FWHT` $r \ge 8$ discrete-rank bimodal caveat, exact $n=2$ closed forms for $\beta(X)$, $M(A_1, A_2)$, $\Gamma(A_1, A_2)$ and the integral-representation iff proof of $\Gamma(A) = M(A) \iff [A_1, A_2] = 0$, honest falsification of raw $\log D_2 - \sum \beta$, honest `PARTIAL` status for coupled $\log D_2 - M$, and `100/100`-seed + $4.44 \times 10^{-15}$ commuting-null verification of $\Gamma - M$.

### (c) Mutation Genuineness, Attribution Honesty & Hygiene
- All `16` live-path inline mutants (`verify_hollow_mixed_disc.py:790–805`) and all `20` single-site source mutants (`run_mutation_suite.py:19–40`) inject genuine mathematical corruptions checked against final-line invariant-specific `ValueError: Verification failed:` substrings, backed by `verify_negative_control` (`run_mutation_suite.py:54–79`) confirming that unrelated diagnostics at a real mutation site are rejected even when the traceback quotes the expected string.
- Provenance attribution to [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) (`#1586`, `#1702`, `#1707`) and the 4-item Scope & Trust Boundary (`STUDY.md:143–145`) plus Artifact-by-Artifact Coverage Matrix (`STUDY.md:113–125`) are transparent, exact, and free of overclaiming.
- `PR_8.diff` (`5,596` lines) is strictly add-only (`14` `new file mode` hunks, `0` deletions) with `0` hygiene leaks across all `14` files.
