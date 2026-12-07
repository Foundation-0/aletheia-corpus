# Blinded 2-Arch H4 Audit Report — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-feistel-braid`)

- **Audit ID:** `AUDIT-UZU-FEISTEL-BRAID`
- **Date (UTC):** `2026-12-06T02:48Z`
- **Auditor:** `council-uzu-braid` (`#6969`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<350 MiB` RAM, audit targets untouched read-only)
- **Verdict:** **`HOLD`** (**`P0: 0 | P1: 3 | P2: 16`** — formal Lean `4.36.0` kernel + `leanchecker --fresh`, exact-$\mathbb{Q}$ Python `3x -I` determinism, C11 `ASan+UBSan`, and zero `X_cal`/`X_test` data leakage are all certified sound with `0` `P0` defects; `3` material `P1` defects block immediate `SOP-14` promotion into `Moissanite-Labs/sili-vertical` / `SiliQuant`: `P1-1` unaccounted `diag_d` per-channel rate overhead at `M=16, K=64` in `Arm D1`, `P1-2` `SOP-22b` `"monotonically ... +0.55..+5.15 dB"` contradiction vs `stage1_results.json`, and `P1-3` non-fail-closed `VerifyAxioms.lean` missing automated declaration-coverage & axiom-set enforcement).
- **Host Remediation Insight (`D1(no_diag)`):** A live host ablation running `Arm D1` without `diag_d` (`0` extra per-channel bits) proved `diag_d` is *not* driving `ActGram-EF`'s gains: pure Block-16 Cholesky `ActGram-EF` (`D1(no_diag)`) actually *outperforms* `D1(full)` at `2-bit` (`19.59` vs `18.48 dB`) and `3-bit` (`25.18` vs `24.59 dB`) on heavy-tail MoE and across all `2–4` bits on `EKA-1` (`25.34 / 30.15 / 33.06 dB`), clearing `Arm C` by `+7.15 / +4.70 / +1.76 dB` (heavy-tail) and `+14.90 / +11.76 / +8.48 dB` (`EKA-1`) at exact matched bpw!
- **Audited Targets (`$0.00`, Untouched Read-Only, `PYCACHE=0`):**
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/BF16BitPack.lean` (`1,224` lines, `sha256:bd1bba87602f57e83d00f904640febcf24ea8426a49671aa4245c4d11d68e648`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/VerifyAxioms.lean` (`55` lines, `sha256:807d069217d0815e2e8f8811fe319691da4d5919697805e068633dda24547055`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/stage1_feistel_had163_verify.py` (`1,480` lines, `sha256:d4e872e752cf616a74c4b85384e96e49690f98e09ac6c00b1f51a80605a020e9`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/feistel_trellis_bench.c` (`634` lines, `sha256:9c5904a188690d43db828d177e6fb24c68c49cc0f9fece84b522800b4308b204`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lakefile.toml` (`9` lines, `sha256:2989452568b078d0d02350abb43392ac16862d1fc9fb2ccd6e08e813ab322edf`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lake-manifest.json` (`6` lines, `sha256:dbaa04c15563e615ad803f02ecc0a043b2a17ea502c94c7b86c5806d187e2424`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/lean-toolchain` (`1` line, `sha256:582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/STAGE1_VERDICT.json` (`157` lines, `sha256:245edab65a824dba343159889f445023933caf3a44a1c6ba2e311d3de44138fa`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/STAGE1_REPORT.md` (`106` lines, `sha256:d00b8b5fa7ce0ea180ad4ab7da98e645a3cd5c1fda6cc24a1cbe78de217ec195`)
  - `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/stage1_results.json` (`872` lines, `sha256:f7b60e9dde1e735150e81ca3c9033c6cbbd872e177939d3ed493069ee3b170b0`)
  - Companion receipt verified RO: `$HOME/Projects/expedition/scratch/UZU_FEISTEL_BRAID_RECEIPT.md` (`31` lines, `sha256:1a502639e091aef3cc71152ba13d322ebc34472a1f4f15bc7225012c54e97843`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/uzu_braid_audit/` (`10` files `0444`, dir `0555`; zero `.lake`, zero `.pyc`, zero ELF, zero host paths; blinded prompt `sha256:8d145352...` with zero model/vendor/tier/CLI/host-path tokens), deleted cleanly post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Clean `lake build` (`0` deps)** | Temp-dir `/tmp/uzu_lean_check_*` from snapshot (`leanprover/lean4:v4.36.0`, `"packages": []`) | **`RC=0`**, `7/7` jobs, **`0` errors, `0` warnings** |
| **Lean Kernel Replay (`leanchecker`)** | `lake env leanchecker --fresh BF16BitPack` + `VerifyAxioms` on BOTH clean temp build and study build | **`4/4` `RC=0`** (`LEANCHECKER_BF16_RC=0`, `LEANCHECKER_VA_RC=0`, `STUDY_LC_BF16_RC=0`, `STUDY_LC_VA_RC=0`) |
| **Axiom & Coverage Verification** | `lake env lean VerifyAxioms.lean` + AST/regex census of `BF16BitPack.lean` | **`47/47` public theorems covered (`missing=set()`, `extra=set()`, `0` `lemma`/`example`/`instance`/`axiom`)**: `8` `[]`, `7` `[propext]`, `32` `[propext, Quot.sound]`, **`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`**, `0 B` stderr |
| **Exact-$\mathbb{Q}$ Python (`3x -I`)** | `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `stage1_feistel_had163_verify.py` (outputs to `/tmp`, deleted) | **`3/3` `RC=0`**, `0 B` stderr, `0` bare `assert`s, `VmHWM = 32.29–32.39 MiB`, **`100%` bit-exact `canonical_sha256`**: `c79d032ed81cff40b0e20678ac73747cc7ed3615428706dbec6676504be233c3` (matching `stage1_results.json` & `STAGE1_VERDICT.json`) |
| **C11 `ASan+UBSan` + Clean `-O2`** | `/tmp/uzu_c_check_*`: `-std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, clean `-O2`, and `-pedantic-errors -fsyntax-only`; binaries deleted (`ELF=0`) | **`ASan+UBSan` `RC=0`**, `0 B` compile/run stderr, `max_abs_err=0.000000000000`, `3/3` R5 caught, ratio `1.063852 <= 1.15`; **Clean `-O2` `RC=0`**, `0 B` stderr, `arm_b=1.0073`, `arm_d=1.0015`, ratio `0.994242 <= 1.15`, `lut=0.5517`, `unrot=11.8065`; **`-pedantic-errors` flags `enum` `> INT_MAX` at `:20,23,24` (`P2-3`)**; `TMP_ELF_COUNT=0` |
| **Live Host Probes (Adjudication)** | (1) C `Arm B` `s7..s0` GEMV vs Python `decode_uzu_trellis_row_bf16` parity (`K=64, T=4`); (2) `Arm D1` `diag_d=1` (`D1(no_diag)`) vs `D1(full)` ablation (`5` seeds, `T=4/6/8`) | (1) **`py_dot=-3379.0`, `c_dot=-3379.0`, `diff=0.0`** (disproves Panel A `P1-1`); (2) **`D1(no_diag)`** achieves `19.5891 / 25.1823 / 28.8803 dB` (heavy-tail) & `25.3430 / 30.1469 / 33.0564 dB` (`EKA-1`) at `0` extra `diag_d` bits |
| **`aletheia audit-check`** | Snapshot dir (`--lean-audit --allow-project-import BF16BitPack --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded`), all `10` individual files in study dir, and study dir without `--safety-scan` | **Snapshot dir `10/10`: `PASS` (`0` findings/leaks/notices/bare asserts/pycache)**; **Per-file `10/10`: `PASS`**; Study dir without `--safety-scan`: `PASS` (with `--safety-scan` on study dir, `.lake/build/lib/lean/*.olean` fails closed on binary/size limit -> `P2-15`) |

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `368.9s`, `rc=0`, `25,766 B` / `428L` log `d84a4090...`, `homing=ORBITING p_fail=0.17 score=+0.65` | **`REVISE`** (`P0: 1 \| P1: 4 \| P2: 13`) | **Formal core & OBQ math confirmed sound.** **Downgraded `P0-1` -> `P1-1`** (`diag_d` rate omission at `M=16` is real, but `0` leakage, `D0` survives at `2b/3b`, and live `D1(no_diag)` wins with `0` extra bits); **Disproved `P1-1`** (`diff=0.0`, `s7..s0` is identical to `st[0..7]`, tracked naming as `P2-7`); **Upheld `P1-2` & `P1-4` (`P1-3`)**; **Downgraded `P1-3` -> `P2-14`** (`§3.2` & `§4.2` already disclose `-2.49 dB` null overfit); tracked all `13` `P2`s. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`), `56.4s`, `rc=0`, `4` turns, `16` RO `file_system.read_file` / `0` bash/write, `271,588 B` JSON log `c02b00db...`, `6,174 B` critique `4671b2b8...`, `homing=ORBITING p_fail=0.22 score=+0.56` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 3`) | **Confirmed Lean purity, `47/47` mapping, `X_cal`/`X_test` isolation, and JSON/MD numeric parity.** Upheld all `3` `P2`s (`P2-1`, `P2-2`, `P2-8`). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14` + GCC `16.2` | Clean `lake build` + `4/4 leanchecker --fresh` + `VerifyAxioms` + `3x -I` Python + `ASan+UBSan` + `-O2` + `-pedantic-errors` + live probes + `audit-check` (`SNAP_GONE=1`) | **`HOLD`** (`P0: 0 \| P1: 3 \| P2: 16`) | **3 blocking `P1`s block immediate `SOP-14` promotion; all 3 are cleanly repairable without altering core `Had.16.3 + MiraiS` or `ActGram-EF` science.** |

Full verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_UZU_BRAID_CRITIQUES.md`.

---

## 3. Blocking `P1` Findings (`P0: 0 | P1: 3` — Must Fix Before `SOP-14`)

1. **`P1-1` (Adjudicated from Panel A `P0-1` — Unaccounted `diag_d` Side-Information Rate at `M=16, K=64`):**
   - **Locations:** `stage1_feistel_had163_verify.py:1251-1272, 1302-1303, 1339-1341`; `STAGE1_REPORT.md:15, 47`; `STAGE1_VERDICT.json:58, 60-114`.
   - **Mechanism:** `Arm D1` encodes `w_pre = w * diag_d` and decodes `q_unrot * diag_inv` using `K=64` per-channel scales derived from `X_cal`. At the benchmark's `16x64` (`1,024`-weight) shape, storing `diag_d` costs `+1.0 bpw` (BF16) or `+2.0 bpw` (FP32), which is omitted from `amortized_bpw_k64_with_f32_scale` (`2.6875 / 3.6562 / 4.625 bpw`) and omitted from `STAGE1_REPORT.md:47`, while `STAGE1_VERDICT.json:58` asserts `"at matched bpw"`. At `M=16`, `Arm D1 @ 2b` (`18.48 dB` at `>= 3.69 bpw`) trails `Arm C @ 3b` (`20.48 dB` at `3.50 bpw`). *(Note: `0` data leakage — `diag_d` uses `X_cal` only; `Arm D0` without `diag_d` already passes `KG-3` at `2b/3b`; and at `M >= 1024`, `diag_d` overhead drops to `<= 0.031 bpw`.)*
   - **Live Host Remediation Check (`D1(no_diag)`):** Running `Arm D1` with `diag_d = 1` (`0` extra bits!) yields **`19.5891 / 25.1823 / 28.8803 dB`** (heavy-tail MoE) and **`25.3430 / 30.1469 / 33.0564 dB`** (`EKA-1`), beating `D1(full)` at `2b/3b` and clearing `Arm C` at exact matched bpw across all `2–4` bits.
   - **Required Fix:** Remove `diag_d` from `Arm D1` (`D1(no_diag)`), OR report explicit per-arm `true_bpw` alongside an `M >= 1024` benchmark where `diag_d` overhead is negligible (`<= 0.031 bpw`).

2. **`P1-2` (Upheld Panel A `P1-2` — `SOP-22b` `"Monotonically ... +0.55..+5.15 dB"` Contradicts Table & JSON):**
   - **Locations:** `STAGE1_REPORT.md:85` vs `:78-83`; `STAGE1_VERDICT.json:146`; `stage1_results.json:733-868`.
   - **Mechanism:** `STAGE1_REPORT.md:85` states `"Had.16.3 never hurts (D0 - B grows monotonically from +0.55 to +5.15 dB as sparsity increases)"` and `STAGE1_VERDICT.json:146` states `"Had.16.3 monotonically helps MiraiS vs unrotated MiraiS (+0.55..+5.15 dB)"`. Both contradict `stage1_results.json`: at `p_nnz=1.0`, `D0 - B` is negative (`-0.1213 dB` at `2b`, `-0.0963 dB` at `3b`); and at `3-bit`, `D0 - B` peaks at `p=0.0625` (`+5.1518 dB`) then *falls* to `+4.5850 dB` at `p=0.03125` (`+0.55..+5.15` splices `2b` min with `3b` max).
   - **Required Fix:** Report exact per-bitwidth ranges without false monotonicity: `2-bit` `-0.12 dB` (`p=1.0`) -> `+0.55..+3.02 dB` (`p=0.50..0.03125`), `3-bit` `-0.10 dB` (`p=1.0`) -> `+0.90..+5.15 dB` (`p=0.50..0.0625`, tapering to `+4.59 dB` at `p=0.03125`).

3. **`P1-3` (Upheld Panel A `P1-4` — `VerifyAxioms.lean` Not Fail-Closed & Missing CI Axiom/Coverage Gate):**
   - **Locations:** `VerifyAxioms.lean:3-55`; `STAGE1_VERDICT.json:22-38`.
   - **Mechanism:** `VerifyAxioms.lean:3-5` promises `"Automated axiom audit ... every public theorem must depend on at most [propext, Quot.sound]"`, yet lines `9-55` consist solely of `#print axioms` statements. `lake env lean VerifyAxioms.lean` still exits `RC=0` if a theorem acquires `sorryAx` or `Classical.choice`, or if a theorem is added to `BF16BitPack.lean` without a corresponding `#print axioms` line, and no captured build/`#print axioms` log is checked into the study directory. *(Host verification confirmed `47/47` theorems currently match 1:1 with `8 [] / 7 [propext] / 32 [propext, Quot.sound]`.)*
   - **Required Fix:** Ship a fail-closed Lean/Python gate (checking 100% public theorem coverage and rejecting forbidden axioms, with `R5` negative controls) before `SOP-14` CI integration.

---

## 4. Non-Blocking Tracked `P2` Observations (`P2: 16`) & Disproven Claim

### Disproven Panel Finding
- **Panel A `P1-1` (`feistel_trellis_bench.c:467-470` reverse state pairing) -> `DISPROVEN` (`NOT_A_BUG`):** Panel A misread variable names `s7..s0` at `:458-465` as `st[7]..st[0]`. In fact `:458` assigns `((w0 >> 28u) | (w1 << 4u))` (same as `st[0]` at `:422`) to `s7` and `:465` assigns `w0 & 0xFFFFu` (`st[7]`) to `s0`, so `(s7,s6),(s5,s4),(s3,s2),(s1,s0)` is `(st[0],st[1]),...,(st[6],st[7])`, identical to `:555-563` and Python (`py_dot = -3379.0`, `c_dot = -3379.0`, **`diff = 0.0`**). Naming clarity tracked as `P2-7`.

### Tracked `P2` Items (`16`)
1. **`P2-1` (Panel A `P2-1` + Panel B `P2-1` — `feistel_trellis_bench.c:142-146`):** `clock_gettime(CLOCK_MONOTONIC, &ts)` return value is unchecked in `now_ns()`.
2. **`P2-2` (Panel B `P2-2` — `feistel_trellis_bench.c:375-377, 534-537`):** `exit(2)` on allocation failure skips `free()` of previously allocated buffers.
3. **`P2-3` (Panel A `P2-2` — `feistel_trellis_bench.c:20-28`):** `enum` constants `0xCFCCB83Fu`, `0x85EBCA6Bu`, `0xA5CB9243u` exceed `INT_MAX` (confirmed rejected under `gcc -std=c11 -pedantic-errors`; convert to `static const uint32_t`).
4. **`P2-4` (Panel A `P2-3` — `feistel_trellis_bench.c:565`):** Explicit per-row unrotation timing loop calls `had163_transform_f32` (`H * diag(s)`) instead of `diag(s) * H^T` (`Had.16.3` is asymmetric; same FLOP/memory cost for timing).
5. **`P2-5` (Panel A `P2-4` — `feistel_trellis_bench.c:379-399`):** `run_throughput_bench` fills `codes` with raw LCG bytes and `lut_w` with `state_pair_weights(s, 0u)` without a numeric reference check on the benchmark loop (unlike `run_exact_self_tests` `0.000000` dot check).
6. **`P2-6` (Panel A `P2-5` — `feistel_trellis_bench.c:517-529, 571-575`, `STAGE1_VERDICT.json:125`):** Median-of-5 benchmark omits spread/IQR and reports 6-digit ratio `0.994346` even though Arm D runs strictly more ops than Arm B (host `-O2` gave `0.994242`, `ASan` `1.063852` — sub-1% noise/ILP variance).
7. **`P2-7` (Host — `feistel_trellis_bench.c:458-465, 495-502`):** Reverse naming `s7..s0` for ascending states `st[0..7]` reduces readability.
8. **`P2-8` (Panel A `P2-7` + Panel B `P2-3` — `stage1_feistel_had163_verify.py:11`):** Module docstring states `FP16 | 0x6400 boundary (x <= 1024)` instead of `x <= 1023` (code `:486` and Lean `:779` prove `x <= 1023`, first break at `1024`).
9. **`P2-9` (Panel A `P2-8` — `stage1_feistel_had163_verify.py:835` vs `:884`):** Docstring says `verified fail-closed to <1e-7`, `require` asserts `< 1e-6`.
10. **`P2-10` (Panel A `P2-9` — `stage1_feistel_had163_verify.py:128-129`):** `state_pair_weights` masks `s0, s1` with `MASK16`, narrower than Lean's `BitVec 32` (`statePairFolded_lo`/`_hi`) and C's `uint32_t`.
11. **`P2-11` (Panel A `P2-12` — `stage1_feistel_had163_verify.py:72-82`):** `read_vm_hwm_mib` returns `0.0` on `OSError`, causing `:1438` RAM gate to pass silently if `/proc` is unavailable.
12. **`P2-12` (Panel A `P2-13` — `stage1_feistel_had163_verify.py:1362-1370`):** `sparse_moe_router` sweep redraws `W` per `p_nnz` rather than applying nested masks to one base matrix.
13. **`P2-13` (Panel A `P2-10` — `BF16BitPack.lean:1050`, `STAGE1_REPORT.md:35`):** `Had163_ne_H16` proves entrywise inequality at `(9, 1)` (with `Had163_not_symmetric` vs `H16_symm`, rules out identity/transpose equality, though not full monomial-group equivalence).
14. **`P2-14` (Panel A `P2-6`, `P2-11` & downgraded `P1-3` — `STAGE1_REPORT.md:15, 47, 93`):** Table merges `Arm A/C` (`2.50/3.50/4.50 bpw`) and `Arm B/D0` (`2.69/3.66/4.63 bpw` due to `12/64` initial state) into one rate label; `:93` calls 512 KiB LUT `"L2 resident"` without disclosing host L2/L3 size; `:15` summarizes `+2.30..+8.85 dB` without inline regime qualifier (disclosed in `§3.2`/`§4.2`).
15. **`P2-15` (Host — `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/.lake/`):** Prebuilt `.lake/build/lib/lean/*.olean` files inside the study directory cause `aletheia audit-check --safety-scan` on the directory to fail closed on binary/size limit, while all `10` source files (`per-file` & clean snapshot) and directory `audit-check` without `--safety-scan` pass cleanly.
16. **`P2-16` (Host — `stage1_feistel_had163_verify.py`):** Lacks a `Had.16.3 + ActGram-EF + RTN` (`Arm C1`) control at `4-bit` to separate Cholesky EF contribution from Trellis codebook contribution.

---

## 5. Sign-Off Disposition

**`HOLD` (`P0: 0 | P1: 3 | P2: 16`).** The Lean `4.36.0` mathematical certificate (`47/47`, `leanchecker --fresh RC=0`), Python exact-$\mathbb{Q}$ oracle (`3x -I` `c79d032e`), C11 `ASan+UBSan` reference kernel, and `X_cal`/`X_test` split are **certified sound (`0 P0`)**. To clear `SOP-14` promotion into `Moissanite-Labs/sili-vertical` (`EKA-1`) / `SiliQuant`, resolve the `3` `P1` items: (1) drop `diag_d` from `Arm D1` (using `D1(no_diag)` which wins at true matched bpw across `2–4` bits) or report per-arm `true_bpw` at `M >= 1024`; (2) correct the `SOP-22b` monotonicity claim in `STAGE1_REPORT.md:85` & `STAGE1_VERDICT.json:146`; and (3) add a fail-closed automated axiom+coverage gate for `BF16BitPack.lean` / `VerifyAxioms.lean`.
