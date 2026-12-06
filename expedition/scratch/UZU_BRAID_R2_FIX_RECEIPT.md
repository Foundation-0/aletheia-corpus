# Receipt: R2 Surgical P1 Closure — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-braid-r2-fix`)

- **Date (UTC):** `2026-12-06` | **Policy:** Strict `H4` (`0` Claude, `$0.00` GPU/API spend, `0` PyTorch/NumPy/GPU, peak `VmHWM = 37.12 MiB << 350 MiB`, `0` edits outside study/receipt/audit-log)
- **Disposition:** **`3/3` R1 `P1`s CLOSED + `14/16` `P2`s CLOSED** (`READY_FOR_R2_BLINDED_AUDIT` -> `SOP-14` promotion gate)
- **Target Study Dir:** `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`11` source/data files, `0` `.lake/`, `0` `.pyc`, `0` ELF)

## 1. Exact `3/3` Blocking `P1` Closures (`AUDIT_UZU_FEISTEL_BRAID_DEC05.md` `54e00621`)

1. **`P1-1` (`CLOSED`) — Zero-Extra-Bit `D1_no_diag` Primary Arm & Fail-Closed Per-Arm `effective_bpw` Accounting:**
   - Promoted **`arm_d1_no_diag_braid_had163_actgram_ef_feistel`** (`Had.16.3 + Block-16 Cholesky ActGram-EF + MiraiS Feistel Trellis` with `diag_d = 1`, **`0.0` extra per-channel bits**) as the primary matched-bpw `BRAID` arm, with row-by-row bitstream byte-length parity enforced (`18 / 26 / 33` bytes/row at `K=64`).
   - Added exact rational & float `effective_bpw` reporting + fail-closed parity gate (`compute_arm_effective_bpw` / `verify_effective_bpw_parity`) across **all `6` arms** in both `stage1_results.json` and `STAGE1_VERDICT.json`:
     - `Arm A / C` (`RTN`): **`2.5 / 3.5 / 4.5 bpw`** (`payload + 32/64` FP32 row scale, `0.0` extra `diag_d`).
     - `Arm B / D0 / D1_no_diag` (`Trellis`, primary): **`2.6875 / 3.65625 / 4.625 bpw`** (`0.0` extra `diag_d`; explicit trellis initial-state delta `(16-T)/K = +0.1875 / +0.15625 / +0.125 bpw` at `K=64`, `<= 0.00293 bpw` at `K=4096`).
     - `Arm D1_diag` (explicit ablation): **`3.6875 / 4.65625 / 5.625 bpw`** (`BF16 diag_d`, `+1.0 bpw @ M=16`) or **`4.6875 / 5.65625 / 6.625 bpw`** (`FP32 diag_d`, `+2.0 bpw @ M=16`; `2.703125 / 3.671875 / 4.640625` BF16 and `2.71875 / 3.6875 / 4.65625` FP32 at `M=1024`), flagged `matched_bpw_vs_trellis_arms: false`.
   - **`D1_no_diag` Out-of-Sample Output SQNR (`5` seeds, `X_test`, `0.0` extra `diag_d` bits):**
     - **Heavy-tail MoE (`2b/3b/4b`):** **`19.5891 / 25.1823 / 28.8803 dB`** (`+9.0375 / +13.4790 / +18.7666 dB` vs B; `+7.1508 / +4.7048 / +1.7625 dB` vs C; outperforms `D1_diag` at `2b` `+1.1136 dB` and `3b` `+0.5883 dB`).
     - **`EKA-1` low-rank correlated (`2b/3b/4b`):** **`25.3430 / 30.1469 / 33.0564 dB`** (`+9.4731 / +11.2580 / +17.5455 dB` vs B; `+14.8964 / +11.7555 / +8.4769 dB` vs C; outperforms `D1_diag` across all `2–4b`).
     - **Gaussian null (`CS-08`) honest boundary:** `D0` matches `B` (`+0.038 / -0.071 / -0.154 dB` w); `D1_no_diag` overfits at `N_cal=K=64` (`-2.61 dB` at `2b`), confirming isotropic slabs must fall back to `Arm D0`.
2. **`P1-2` (`CLOSED`) — Exact `STAGE1_REPORT.md` <-> `STAGE1_VERDICT.json` <-> `stage1_results.json` Parity (`--check`):**
   - Removed the false `"monotonically ... +0.55..+5.15 dB"` claim in both `STAGE1_REPORT.md` and `STAGE1_VERDICT.json`, reporting exact per-bitwidth `SOP-22b` ranges: `2-bit` `-0.12 dB` (`p=1.0`) -> `+0.55..+3.02 dB` (`p=0.50..0.03125`); `3-bit` `-0.10 dB` (`p=1.0`) -> `+0.90..+5.15 dB` (`p=0.50..0.0625`, non-monotonically tapering to `+4.585 dB` / `+4.58 dB` 2-dec at `p=0.03125`).
   - Added deterministic report generator (`--render-report`) and fail-closed parity gate (`--check`) asserting byte-for-byte `STAGE1_REPORT.md` equality, 100% numeric parity between `STAGE1_VERDICT.json` and `stage1_results.json`, on-disk artifact SHA-256 verification, absence of forbidden monotonicity prose, and R5 tamper rejection.
3. **`P1-3` (`CLOSED`) — Fail-Closed `VerifyAxioms` `47/47` Theorem Coverage & Axiom-Allowlist Gate:**
   - Programmatically parses `BF16BitPack.lean` (nested block/line comment & string stripper + namespace/section scoping + public `theorem`/`lemma` vs `private` differentiation + forbidden-token scan) and enforces exact 1-to-1 ordered coverage against Pure-`Init` `VerifyAxioms.lean` (`47/47` public theorems, `30` private helpers, `0` omitted, `0` extra).
   - Captured verbatim `axioms.log` (`47` lines, `0 B` stderr, `aletheia audit-check --lean-audit` `axiom_logs_checked=1, findings=0`) and enforced fail-closed `#print axioms` allowlist `<= {propext, Quot.sound}` (`8` `[]`, `7` `[propext]`, `32` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`/custom axioms), plus `--check --run-lean` live isolated `/tmp` `lake build` (`0`w) + `leanchecker --fresh BF16BitPack RC=0` + `leanchecker --fresh VerifyAxioms RC=0` + R5 negative controls (omitted theorem/lemma and forbidden axioms all rejected fail-closed).

## 2. Quick High-Leverage `P2` Closures (`14/16`)
- **C11 (`P2-1..P2-7`):** Checked `clock_gettime` return value; freed partial allocs before `exit(2)`; converted `enum` constants `> INT_MAX` to `static const uint32_t` (now passes `-std=c11 -pedantic-errors` cleanly); implemented exact `had163_transpose_unrot_f32` (`diag(s) * (1/4) Had.16.3^T`) for per-row unrotation + self-test inverse check; added fail-closed benchmark `out_b` vs `out_lut` numeric parity check (`max_abs_err = 0.000016451`); reported trial `[min, max, IQR]` spread; renamed `s7..s0` -> `st0..st7`.
- **Python & Report Hygiene (`P2-8..P2-11`, `P2-13`, `P2-14`, `P2-15`):** Fixed `FP16 | 0x6400` docstring `x <= 1023`; aligned `<1e-6` Cholesky docstring; widened `state_pair_weights` mask to `MASK32`; made `read_vm_hwm_mib` fail-closed with `getrusage` fallback; qualified `Had163_ne_H16` + `Had163_not_symmetric`, per-arm `effective_bpw`, inline `gaussian_null` boundary, and `L2/L3` LUT cache sizing; removed `.lake/` from study directory so full-directory `--safety-scan` passes `11/11`. (`P2-12` nested sparse RNG and `P2-16` 4-bit `Arm C1` intentionally left out of scope to preserve audited baseline RNG streams and avoid scope creep.)

## 3. Verification Matrix (`$0.00`, CPU-Only)
- **Lean `4.36.0` (`--check --run-lean`):** Clean isolated `/tmp` `lake build` (`7/7` jobs, `0` errors, `0` warnings); **`leanchecker --fresh BF16BitPack RC=0`**, **`leanchecker --fresh VerifyAxioms RC=0`**; **`47/47` public theorems covered** (`8 []`, `7 [propext]`, `32 [propext, Quot.sound]`, `0` disallowed); R5 gate negative controls `PASS`.
- **Python `3x -I` Determinism (`stage1_feistel_had163_verify.py`):** `-I -B`, `-I -O -B`, `-I -B -W error` -> **`3/3 RC=0`**, `0 B` stderr, `0` bare asserts, `VmHWM = 37.00–37.12 MiB`, bit-exact **`canonical_sha256 = b90e4018e6b1390acc2139402122bb457342662981f43ca22f746a7dd7e770bd`**; `--check` also verified `RC=0` across `-I -B`, `-I -O -B`, `-I -B -W error`.
- **C11 (`feistel_trellis_bench.c` in `/tmp`, deleted):** `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors -fsanitize=address,undefined -fno-sanitize-recover=all` `RC=0`, `0 B` build/run stderr, `dot_err = 0.000000000000`, `bench_diff = 0.000016451`, `3/3` R5 caught, ASan ratio `1.037174 <= 1.15`; clean `-O2 -pedantic-errors` `RC=0`, `0 B` stderr, `arm_b = 1.1593` (`[1.1425, 1.2106]`, IQR `0.0242`), `arm_d = 1.1596` (`[1.1098, 1.1683]`, IQR `0.0348`), **`ratio = 1.000225 <= 1.15`**, `unrot = 8.6996`, `lut = 0.6488`; **`0` ELF left behind**.
- **Hygiene (`aletheia audit-check`):** `aletheia audit-check --lean-audit --allow-project-import BF16BitPack --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` **`PASS`** on full study dir (`11/11` files, `axiom_logs_checked=1`, `0` findings/notices/leaks/bare asserts/pycache/ELF/skipped).

## 4. Artifact Checksums (`$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/`)
- `BF16BitPack.lean`: `sha256:bd1bba87602f57e83d00f904640febcf24ea8426a49671aa4245c4d11d68e648` *(untouched)*
- `VerifyAxioms.lean`: `sha256:be3beaa490506ec9b122b9999f0985bf48ad998e006dc2333891f0e9a0d0eebe`
- `axioms.log`: `sha256:a4fc584e63c50a628d2a93fc06699d251636e682e1fab6158e42f5978fdfab7c`
- `stage1_feistel_had163_verify.py`: `sha256:0cf4c015f73ed3a9be19a1f97d4754f3ef45c03f89dd5268de816e0ea2ddc82d`
- `feistel_trellis_bench.c`: `sha256:241e913e21843c31c62d574199a4ca17e66988e654bbbe3bd81301028af88f34`
- `stage1_results.json`: `sha256:b2971a76f95caa26dd026e9bdf0dacc7f7938ed18b43375be249e12a66e892f8`
- `STAGE1_VERDICT.json`: `sha256:085136badd1be54e186bce1dc88e62c7b3d935d549dd05bc1cd85f5d0892c59f`
- `STAGE1_REPORT.md`: `sha256:956f418d73f86eb4877f2a042567270ee14ce7462355efbdc515b16a2b95bfce`
