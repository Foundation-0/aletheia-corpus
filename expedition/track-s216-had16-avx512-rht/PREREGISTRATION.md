# Track S216 Preregistration (`EXP-Q99b`, Smith `4.9200`): `Sloane Had.16.3 x D H_16` Anti-Collapse RHT & Exact-16 Split-Scale `AVX-512` / Portable C11 Kernel

- **Track:** `S216`
- **Experiment ID:** `EXP-Q99b` (`Smith = 123/25 = 4.9200`)
- **Status:** `LOCKED_BEFORE_EXECUTION`
- **Execution Regime:** Strictly **CPU-only** (`0` GPU/CUDA, `0` PyTorch/weights, `0` Claude, `0` floats in Python verifier AST, `0` ELF binaries or `__pycache__` retained in tracked directory)
- **Workspace:** `$HOME/Projects/expedition/track-s216-had16-avx512-rht/`
- **Methodology Laws:** Laws 1-5 (`⧅` constructive steelman vs `⧇` scope/timing quarantines), Pure-$\mathbb{Q}$ (`int` / `fractions.Fraction`) exact arithmetic, C11 `-O2 -Wall -Wextra -Werror` + `-fsanitize=address,undefined` (ASan/UBSan `0`-error parity), runtime ISA detection via `__builtin_cpu_supports`, `>= 20` R5 must-fail negative controls, `aletheia mutate` `100.0%` kill rate, `3x -I` bit-identical parity, and `audit-check --safety-scan --include-host-hygiene` `PASS`.

## 1. Scientific Scope & Explicit Quarantines (`⧅` vs `⧇`)

1. **Exact Anti-Collapse Randomized Hadamard Transform (`Sloane Had.16.3 x D H_16` vs Sylvester `H_16` & `H_256`):**
   - **Canonical `16x16` Exactness (`Track S203` / `Foundation-0/math0#55`):** Verify `SLOANE_HAD_16_3_INT` and `SYLVESTER_H16_INT` in exact integer/rational arithmetic (`H^T H = 16 I`, `H H^T = 16 I`, row 0 all `+1`, rows `1..15` zero-sum, `0` drift), plus exact `t = 6` subset `S_0 = (0, 1, 2, 4, 8, 15)` primal+dual minimax LP certificates (`valD(Had.16.3, S_0) = -3/7 < -1/3 = valD(Sylvester, S_0)`).
   - **Adversarial Coherent Outlier & Collapse Prevention (`N = 16` & `N = 256`):**
     - On `N = 16`, Sylvester `H_16` collapses `16/16` Walsh rows (`||H_16 w_k||_inf / ||w_k||_2 = 4`, crest factor `4`), whereas `Sloane Had.16.3` prevents single-coordinate collapse on `7/16` Walsh rows (`k in 9..15`: crest `2` vs `4`, `-50%` peak, mean squared crest `43/4` vs `16`), and 2-stage `Had.16.3 * D_16 * H_16` prevents `H_16 * H_16 = 16 I` identity collapse across all `e_k` (`crest <= 2` vs `4`) and all `16/16` Walsh rows (`crest = 1`).
     - On `N = 256` (`trymirai/uzu` `P242d` anti-collapse), unsigned 2-stage Sylvester `H_256 o (I_16 x H_16)` identically equals `16 * (H_16 x I_16)` (`0` intra-block dispersion), collapsing coordinate spikes `e_k` to `16/256` nonzeros (`crest = 4`) and strided Walsh spikes `w_p x e_q` to `1/256` coordinate (`crest = 16`). Unsigned 1-stage `H_256` collapses global Walsh vectors `w_p x w_q` to `1/256` coordinate (`crest = 16`). Upgrading to `Sloane Had.16.3_256 * D_256 * (I_16 x H_16)` eliminates all `crest = 16` collapses across `e_k`, strided Walsh, and global Walsh traps.
   - **Post-Quantization INT4/INT8 SQNR & Clipping Reduction (`cal/eval` Splits):** Measure exact pure-$\mathbb{Q}$ (`Fraction` + exact integer `milli-dB`) dynamic absmax and `cal`-calibrated static clipping SQNR (`INT4` `[-7, 7]` and `INT8` `[-127, 127]`) and clipping-error fraction across `16-D` and `256-D` heavy-tailed + Walsh-coherent activation blocks (strictly disjoint seeded `cal` and `eval` splits), comparing `None`, `Block-H4`, `Sylvester H_16`, `Had.16.3`, `Had.16.3 * D * H_16`, `Unsigned H_256 o H_16`, and `Had.16.3_256 * D * H_16`.
2. **Exact-16 Split-Scale `AVX-512` / Portable C11 Kernel (`llm.asm` `VPMADDUBSW` `u <= 128` Safety + `Moissanite-Labs/silikernels` Parity):**
   - **Runtime-Dispatched C11 + SIMD Kernel (`s216_had16_avx512_kernel.c`):** Implement portable C11 scalar reference alongside `__builtin_cpu_supports`-dispatched `AVX2` (`8x8` in-register transpose + `VPMADDUBSW`), `AVX-512BW` (`_mm512_maddubs_epi16`), and `AVX-512VNNI` (`_mm512_dpbusd_epi32`) split-scale `[K int8/uint8 | K/16 scale]` `Had.16.3` / `H_16` transform and dot-product kernels. Zero illegal-instruction (`SIGILL`) exposure on CPUs lacking AVX-512.
   - **Exact 3-Way Parity & `u <= 128` Safety Guard:** Prove and enforce `u <= 128` for `VPMADDUBSW` (`2 * 128 * (-128) = -32,768 = INT16_MIN`, `2 * 128 * 127 = 32,512 <= INT16_MAX`, whereas `u = 129, s = -128` yields `-33,024 < INT16_MIN`, drift `+256`), reject `u > 128` on non-VNNI `VPMADDUBSW` paths fail-closed (`ERR_U8_SAT_OVERFLOW`), verify `max_abs_err = 0` across SIMD / C11 scalar / Python integer oracle, verify `SWAR127` domain bounds (`[1..127]`) & `GF(2^61 - 1)` 2-round Freivalds output integrity, and record uncontrolled laptop throughput (`--bench` on `--write` only, quarantined from deterministic `--check`).
3. **Quarantine (`⧇`, Law 5):** Uncontrolled laptop throughput timings (`ns/vec`, `GB/s`) depend on CPU frequency/thermals/cache warmth and are strictly excluded from deterministic `--check` JSON equality (`STAGE1_VERDICT.json`). Simulated activation distributions evaluate exact transform/clipping physics without claiming live LLM perplexity.

## 2. Verification Scope (`gate_verification_scope`) & Execution Modes

- **In-Script Gates (`verify_s216_exact.py --write` / `--check` / `--test`):**
  1. `PREREGISTRATION.md` SHA-256 lock verification & strict JSON schema check (`loads_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & repo hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` banned imports/calls, `0` ELF files, `0` `__pycache__`, `0` CRLF, `0` host leaks).
  3. Pure-$\mathbb{Q}$ anti-collapse `Sloane Had.16.3 x D H_16` vs `Sylvester H_16` & `H_256` orthogonality, minimax `-3/7 < -1/3`, crest-factor traps, and `cal/eval` INT4/INT8 SQNR & clipping reduction.
  4. Live C11 tempdir compilation & execution in two builds (`-O2 -Wall -Wextra -Werror` and `-O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined` ASan/UBSan `0` errors), verifying `max_abs_err = 0` parity against Python exact integer oracle, `u <= 128` guard (`u = 129` caught), `GF(2^61 - 1)` Freivalds parity, and `SWAR127` domain bounds (`--static-c` supported for unit/mutation speed while default `--write`/`--check` runs live C11 + UBSan/ASan!).
  5. `20/20` R5 must-fail negative controls (broken sign bit, non-orthogonal decoy matrix, `u = 129` saturation overflow injection, shuffled rows, broken minimax dual/primal, broken Freivalds/SWAR, AST/JSON/PREREG/report tampers).
  6. Mode-conditional `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` deterministic SHA-256 parity.
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `python3 -I -B verify_s216_exact.py --check` bit-identical `STAGE1_VERDICT.json` & stdout SHA-256 parity (plus `-I -O -B` and `-I -B -W error`).
  2. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_s216_exact.py --test-cmd "python3 -I -B {target} --test" --max-mutants 0` achieving `100.0%` kill rate (`0` survived).
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s216-had16-avx512-rht --safety-scan --include-host-hygiene` returning `PASS` (`0` ELFs, `0` `__pycache__`, `0` leaks, `0` safety findings).

## 3. Kill Gates (`KG-1..KG-4`)

- **`KG-1 (Exact Had.16.3 Orthogonality & Minimax -3/7 < -1/3):`** Both `SLOANE_HAD_16_3_INT` and `SYLVESTER_H16_INT` satisfy exact `H^T H = 16 I` and `H H^T = 16 I` (`0` drift), and exact primal+dual LP certificates prove `valD(Had.16.3, S_0) = -3/7 < -1/3 = valD(Sylvester, S_0)`.
- **`KG-2 (Anti-Collapse Dispersion & INT4/INT8 SQNR/Clipping Gain):`** `Had.16.3` strictly beats `Sylvester H_16` on Walsh traps (`7/16` non-collapsing rows at `crest = 2` vs `4`, mean squared crest `43/4 < 16`), 2-stage `Had.16.3_256 * D * (I_16 x H_16)` prevents `H_256 o (I_16 x H_16) = 16 * (H_16 x I_16)` `crest = 16` collapse, and on disjoint `cal/eval` heavy-tailed + Walsh-coherent activation splits, `Had.16.3` and `Had.16.3_256 * D * H_16` achieve strictly positive INT4/INT8 SQNR and clipping-error reductions vs Sylvester baselines.
- **`KG-3 (C11/AVX-512 Split-Scale Kernel Parity, u<=128 Guard & UBSan/ASan 0-Error):`** Clean compilation with `-Wall -Wextra -Werror` and `-fsanitize=address,undefined` (`0` warnings, `0` errors, `0` ELFs left in tracked directory), exact `max_abs_err = 0` agreement across SIMD (`AVX-512VNNI` / `AVX-512BW` / `AVX2`), C11 scalar, and pure-Python exact oracle (`0` SIGILL), `u <= 128` safety proved & `u = 129` overflow rejected fail-closed, `SWAR127` & `GF(2^61 - 1)` Freivalds 100% verified.
- **`KG-4 (Pure-Q AST, R5 >= 20, Mutate 100%, 3x -I Parity & Audit-Check Hygiene):`** `0` AST float/div/pow/assert/banned imports, `20/20` R5 must-fail controls killed, `--test` passes 100%, `aletheia mutate` achieves `100.0%` (`0` survived), `3x -I --check` bit-identical parity holds, and `audit-check --safety-scan --include-host-hygiene` passes with `0` findings.

## 4. Machine-Readable Locked Configuration

```json
{
  "c11_spec": {
    "freivalds_gf_prime_exp": 61,
    "kernel_source": "s216_had16_avx512_kernel.c",
    "maddubs_safe_u_max_s128": 128,
    "maddubs_unsafe_u_inject": 129,
    "require_asan_ubsan_clean": true,
    "require_zero_elf_in_track": true,
    "split_scale_group_size": 16,
    "swar127_max": 127,
    "swar127_min": 1
  },
  "execution_mode": "cpu_only_pure_q_and_c11_avx512",
  "expected_r5_controls": 20,
  "experiment": "EXP-Q99b",
  "hadamard_spec": {
    "block_order": 16,
    "cal_blocks_16": 64,
    "cal_blocks_256": 32,
    "cal_seed_16": 216101,
    "cal_seed_256": 216201,
    "d_seed_16": 216016,
    "d_seed_256": 216256,
    "eval_blocks_16": 128,
    "eval_blocks_256": 64,
    "eval_seed_16": 216102,
    "eval_seed_256": 216202,
    "grid_denom": 16,
    "had16_3_s0_vald_q": "-3/7",
    "higher_order": 256,
    "s0_cols": [
      0,
      1,
      2,
      4,
      8,
      15
    ],
    "sylvester_s0_vald_q": "-1/3"
  },
  "kill_gates": {
    "kg1_had16_orth_and_minimax_exact_q": "Sloane Had.16.3 & Sylvester H_16 exact H^T H=16I and primal+dual valD -3/7 < -1/3",
    "kg2_anticollapse_and_sqnr_clipping_gain": "Had.16.3 & Had.16.3_256*D*H_16 prevent Sylvester collapse and beat Sylvester on cal/eval INT4/INT8 SQNR & clipping",
    "kg3_c11_avx512_parity_u128_ubsan_zero_elf": "C11 -Werror & ASan/UBSan 0-error, max_abs_err=0 SIMD/scalar/Python parity, u<=128 guard, Freivalds+SWAR127, 0 ELFs",
    "kg4_pure_q_ast_r5_mutate_parity_audit": "0 AST float/div/pow/assert, 20/20 R5 killed, 100% aletheia mutate, 3x -I bit-identical parity, audit-check PASS"
  },
  "oracle_class": "exact",
  "r5_controls": [
    "r5_decoy_non_orthogonal_had16",
    "r5_shuffled_row_had16_3_breaks_s0_dual",
    "r5_broken_sign_bit_had16_3",
    "r5_sylvester_mislabelled_as_had16_3_minimax",
    "r5_s0_primal_weights_off_simplex",
    "r5_s0_dual_l1_exceeds_one",
    "r5_unsigned_256_collapse_denied",
    "r5_broken_diagonal_d_zero_entry",
    "r5_u129_maddubs_overflow_bypass",
    "r5_u128_false_rejection",
    "r5_simd_vs_scalar_1ulp_drift",
    "r5_split_scale_corrupt_scale_exponent",
    "r5_transpose_8x8_stride_mismatch",
    "r5_freivalds_gf61_fault_missed",
    "r5_swar127_zero_or_128_accepted",
    "r5_cal_eval_seed_leak_identical",
    "r5_bool_as_int_trap",
    "r5_ast_float_div_pow_assert_bypass",
    "r5_prereg_sha_mismatch",
    "r5_scope_or_report_parity_tamper"
  ],
  "schema": "aletheia.prereg.w26.s216_had16_avx512_rht.v1",
  "smith_priority_q": "123/25",
  "title": "Track S216 (EXP-Q99b): Sloane Had.16.3 x D H_16 Anti-Collapse RHT & Exact-16 Split-Scale AVX-512/C11 Kernel",
  "track": "S216"
}
```
