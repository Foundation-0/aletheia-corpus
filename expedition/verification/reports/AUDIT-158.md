# AUDIT-158: Independent Clean-Room Verification of Track S58 (`track-s58-aletheion-live-llm-engine/`)

- **Auditor:** `peer-weaver` (independent non-author; zero shared code; CPU-only read-only audit; zero GPU execution; zero GitHub writes)
- **Date (UTC):** `2026-11-24`
- **Target:** `track-s58-aletheion-live-llm-engine/` (`12` files; `0o600` cert `9b6c720c783cac8aaa3793e80ee5df87710c07bfc859f702cdabf428d3727620`; `0o600` `mlos_zone_b_receipt.json` `21cdc5582e591b0fc5935a39c51ad32fea7b97ca76d6513d0f99fe97db3854c2`)
- **Verdict:** **`PARTIAL/FRAGILE`** — All live real-weight `Qwen2.5-0.5B` measurements, Ring-0 `mlos` Zone-B provenance, pure-$\mathbb{Z}/\mathbb{Q}$ exact algebra/ratios, CPU-recompiled `16/16` zero-spill `sm_86` CUDA & `AVX-512` ISA receipts, honest NVML/`N0` disclosures, 4-mode parity + `umask 077`, `82/82` v2.1 ZBF, `149/149` mutate, `109/109` `BoolOp`, and `audit-check` are **`100.0%` VERIFIED** with zero changes needed to any benchmark, receipt, source kernel, oracle, or `0o600` certificate; however, adversarial fuzzing live-reproduced **`4` verifier hardening defects (`S58-VER-01..04`: `3` HIGH, `1` MED)** inside `aletheion_live_llm_audit.py` ONLY, closable via a ~40-line R2 polish keeping all core artifacts and cert `9b6c720c...` bit-identical untouched.

---

## 1. Hygiene, Manifest & Static Provenance (`100.0%` PASS)

- **Isolation:** Audited inside private `0o700` snapshots (`pw-audit158-*`, deleted on exit); source tree strictly untouched (`SRC_UNTOUCHED=True`, `SRC_PYC=0`, `ELF=0`, `WEIGHTS=0`).
- **Manifest Integrity:** All `12/12` files verified on disk; all `11/11` rows in `ALETHEION_LIVE_LLM_ENGINE_REPORT.md` §5 match exact line count, byte size, POSIX mode (`0o600` on `aletheion_live_llm_certificate.json` and `mlos_zone_b_receipt.json`, `0o644` on the remaining `10` files), and SHA-256 digest (`MISMATCHES=[]`).
- **Certificate Digests (`aletheion_live_llm_certificate.json`, `8,999` B, `0o600`):**
  - `file_sha256` / `--standalone --json`: `9b6c720c783cac8aaa3793e80ee5df87710c07bfc859f702cdabf428d3727620`
  - `payload_sha256`: `376ce86f49977ad2660ac0a66617ec577ca29252010aee33c0c4cf4ae72fad68`
  - `certificate_sha256`: `4c9d097f837341e5a6e083587c305fb30668dbccee3daa886bb4dc8f9f11fff9`
- **AST & Hygiene Scan (`oracle`, `audit`, `test_r5`):** `0` bare `assert`s, `0` AST float literals, `0` `float()` calls, `0` `.isdigit()`, `0` CRLF, `0` absolute home-path leaks.
- **Ring-0 `mlos` Receipt (`mlos_zone_b_receipt.json`, `21cdc558...`, inner `receipt_sha256 = 208e14b2...`):** `determinism_zone="B"`, `clean_hardware_run=true`, `exit_code=0`, `anomalies=[]`, `graphics_processes=[]`, `compute_processes=[]`, `linux_kmd_baseline_vram_mib=2` (start/end `P8`, `thermal_throttled=false`, `slowdown_active=false`).

---

## 2. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & CPU-Only ISA Verification (`100.0%` PASS)

- **Exact Algebraic & Code Invariants (`0` Mismatches):**
  - `24` layers $\times$ `7` projections = `168` aligned (`M%32==0, K%128==0`) matrices = `357,826,560` weights (`11,182,080` 32-wt groups, `22,364,160` 16-wt subblocks), `cold_18b_bytes = 201,277,440` B, `bf16_linear_bytes = 715,653,120` B, `bpw = 9/2`, `compression = 32/9`, `tied_embed_bf16_bytes = 272,269,312` B (`122` preserved BF16 non-block tensors).
  - Exhaustive `65,536`-vector `[16,11,4]` Extended Hamming check: `2,048` codewords, $d_{\min}=4$, exact weight enumerator `{0:1, 4:140, 6:448, 8:870, 10:448, 12:140, 16:1}`, `0` CUDA/AVX-512 bitmask mismatches, `15/15` SWAR `u4 -> s8` exact matches.
- **Empirical & Pareto Rational Cross-Checks (`25/25` raw values + `11/11` exact ratios, `0` Mismatches):**
  - Backbone 24L: `speedup_b1_vs_a = 571367/76921` (`7.4280x`), `speedup_b1_vs_c1 = 571367/60794` (`9.3984x`), `energy_a_over_b1 = 143386366/23323745` (`6.1477x`), `energy_c1_pkg_over_b1 = 127795499/23323745` (`5.4792x`).
  - Full E2E (`+151,936`-vocab `BF16` `lm_head`): `speedup_b1_vs_a = 100145/17894` (`5.5966x`), `speedup_b1_vs_c1 = 400580/31697` (`12.6378x`), `energy_a_over_b1 = 51170755/10426237` (`4.9079x`), `energy_c1_pkg_over_b1 = 239315939/31278711` (`7.6511x`).
  - Prefill `B=32`: `8383469/9473749` (`0.8849x`); Arm D cold-to-hot: `65.896 + 25.8844 = 91.7804 ms` (`13.824 Gw/s`), TTFT speedup `2392169/880389` (`2.7172x`), 128-tok decode speedup `156055/34512` (`4.5218x`), `105/128` (`82.03125%`) teacher-forced parity, `16/16` GPU-vs-CPU parity, `0` live syndrome errors.
  - Honest scope disclosures verified in both empirical JSON, oracle `anchor.cs13_citations`, and report §3–§4: `N0-GA104M-NVML-ENERGY-COUNTER` (`>16x` idle counter drift rejected in favor of `100 Hz` trapezoidal `nvmlDeviceGetPowerUsage` + `intel-rapl`), `N0-IMMA-PREFILL-BELOW-CUBLAS` (`0.885x`), `N0-FREE-RUNNING-GREEDY-DIVERGENCE` (free-running divergence after token 4 + `272.27 MB` tied `lm_head > 201.28 MB` linear payload).
- **Independent CPU-Only Compilation & ISA Verification (Scratch Objects Deleted, `0` GPU Execution):**
  - `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -c qwen25_sm86_a16_engine.cu`: `RC=0`, **`16/16` kernels, `0` nonzero stack/spill frames** (`nonzero_spills=[]`), matching `sm86_engine_sass_inspection.json` (`16` kernels, `0` stack/spill/`LDL`/`STL`).
  - `gcc -O3 -march=native -mavx512f -mavx512bw -mavx512vl -mavx512vbmi -mavx512vpopcntdq -mavx512vnni -fopenmp -Wall -Wextra -c qwen25_avx512_a16_engine.c`: `RC=0`, `0` warnings; `objdump -d` confirms `vpermb=8`, `vpopcntq=10`, `vpdpbusd=4` (`294` `%zmm` in `.o`; `385` in full `.so`).

---

## 3. Official R1–R5 Gate Receipts (`100.0%` PASS on Shipped Suite)

| Gate | Result | Exact Receipt |
|---|---|---|
| **4-Mode `-I` Parity + `umask 077`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`) | **PASS** | `--standalone --json` `9b6c720c...` ×4, `--check` `197d051d...` ×4, `--verify-receipts` `fed1d41a...` ×4, `test_r5` `6/6 OK` ×4, `UMASK_077_RC=0` |
| **4-Surface v2.1 `zone_b_fuzzer`** (`aletheia-v21-upgrades`) | **PASS** | **`82/82`** (`25/25` CLI + `19/19` FR1 + `19/19` FR0 + `19/19` SEC, `bypasses=0`, `crashes=0`) |
| **Live `aletheia mutate --guards require_ok --max-mutants 0 --workers 4`** (`aletheia-fast-mutate`) | **PASS** | `oracle.py` **`2/2`** + `audit.py` **`147/147`** = **`149/149` (`100.0%`, `survived=0`, `null_mutant=passed`, `truncated=False`)** |
| **Whole-File Exhaustive AST `BoolOp`** (`OP_SWAP + SUBCOND_DEL`) | **PASS** | `oracle.py` **`19/19`** + `audit.py` **`90/90`** = **`109/109` (`100.0%`, `survivors=[]`)** |
| **`aletheia audit-check --strict-ancestors --safety-scan --scripts`** (`v2.1` & `fast-mutate`) | **PASS ×2** | `12` files, `4` `.py`, `5` `.json`, `2/2` R4 passed, `0` safety findings, `0` leaks, `0` CRLF, `0` bare `assert`s |
| **Runtime Float/Subclass & Standard I/O Probes** | **PASS** | `SEC_DIRECT` float/subclass sweep `flt_acc=0, sub_acc=0, raw_exc=0`; hardlinks/scratch FIFO/surrogate path/`allow_nan`/stale-vs-symlink `$PWD` all cleanly handled |

---

## 4. Live-Reproduced Verifier Defects (`S58-VER-01..04`, `aletheion_live_llm_audit.py` ONLY)

All `4` findings below were live-reproduced inside the isolated `0o700` snapshot against `aletheion_live_llm_audit.py` (`7edf60b6...`). None affect the underlying scientific data, `aletheion_live_llm_oracle.py`, or `aletheion_live_llm_certificate.json` (`9b6c720c...`):

1. **`S58-VER-01` [HIGH] — `secondary_audit_payload` / `FR0` Unpinned Headline Claims, Inverted-Pareto Acceptance, `174` Re-Signed Leaf Bypasses & `15/19` Extra-Key Bypasses (`aletheion_live_llm_audit.py:418-596`):**
   - *Live Exploit A (Inverted Pareto Dominance Accepted):* Forging `decode_backbone_24layers_q` to `arm_b1_sm86_tok_s_q="1"`, `arm_a_bf16_tok_s_q="1000"`, `arm_c1_avx512_8t_tok_s_q="1000"`, `arm_b1_sm86_combined_mj_q="9999"`, `arm_a_bf16_combined_mj_q="1"`, `arm_c1_avx512_cpu_pkg_mj_q="1"` with consistent fake ratios `"1/1000"`, `"1/9999"` and `b1_pareto_dominates_a_and_c1=True`, then re-signing, returns **`{'valid': True, 'full_replay': False, ...}`** because `L538` and `L556` check only `is True` without verifying the actual inequality (`b1 > a and b1 > c1 and b1_mj < a_mj and b1_mj < c1_mj`) or pinning headline values.
   - *Live Exploit B (`174` Re-Signed Leaf Bypasses & `15/19` Dict Extra-Key Bypasses):* Exhaustive single-leaf tamper sweep over all `194` leaves and `19` dicts in `payload` produced **`174` bypasses on BOTH `SEC_DIRECT` and `FR0`** (including `bool`-in-`int` on unchecked ints like `num_hidden_layers=True`, `hidden_size=True`, `linux_kmd_baseline_vram_mib=-999` since `L516` checks only `> 4`, `teacher_forced_128_top1_matches=0`, `cold_disk_read_ms`, `gpu_h2d_plus_soa_transcode_ms`, `total_cold_to_hot_vram_ms`, `arm_b2_*`/`arm_c2_*`, and `cs13_citations[*].claim`) and **`15/19` extra-key dict bypasses** (only root `payload`, `shape_counts`, `weight_enumerator`, and `pinned_sha256` reject extra keys).
   - *Fix:* Enforce exact key sets on all `19` dicts, recompute exact Pareto dominance inequalities on both backbone and E2E, enforce `0 <= linux_kmd_baseline_vram_mib <= 4`, and check all `194` leaves against exact oracle invariants (or exact canonical tree comparison alongside independent semantic recomputation) so `0/194` re-signed leaf tampers and `0/19` extra keys pass `FR0` or `SEC_DIRECT`.
2. **`S58-VER-02` [HIGH] — `18` Live `ZeroDivisionError` Raw Crashes in `secondary_audit_payload` & `FR0` (`aletheion_live_llm_audit.py:530-572`):**
   - *Live Reproducer:* Setting any of the `9` denominator rational strings (`bb.arm_a_bf16_tok_s_q`, `bb.arm_c1_avx512_8t_tok_s_q`, `bb.arm_b1_sm86_combined_mj_q`, `e2e.arm_a_bf16_tok_s_q`, `e2e.arm_c1_avx512_8t_tok_s_q`, `e2e.arm_b1_sm86_combined_mj_q`, `pref.arm_a3_bf16_tok_s_q`, `armd.ttft_a16_sm86_ms_q`, `armd.gen_128_bf16_decode_tok_s_q`) to `"0"` crashes both `secondary_audit_payload` and `verify_certificate_object(..., full_replay=False)` with unhandled **`ZeroDivisionError: Fraction(1, 0)`** (`18` total raw crashes).
   - *Fix:* Require `> 0` (`AuditError("NONPOSITIVE_VALUE", ...)`) on every divisor rational before division.
3. **`S58-VER-03` [HIGH] — CLI Flag Trap `--write --json` Creates Literal `--json` (`rc=0`) + Raw `TypeError` on `main(123)` (`aletheion_live_llm_audit.py:731-765`):**
   - *Live Reproducers:* `audit.main(["--write", "--json"])` exited **`rc=0` and wrote a `0o600` file literally named `--json`** in CWD; `audit.main(123)` raised raw unhandled **`TypeError: 'int' object is not iterable`** at `L732` (outside `try:`); `audit.main(["--check", 123])` returned generic `UNEXPECTED_ERROR` instead of typed `INVALID_CLI_ARGS`.
   - *Fix:* Validate `argv` inside `try:` (exact list/tuple of strict `str`) and reject empty or `-`-prefixed path arguments on `--write`/`--check`/`--verify-receipts` with `AuditError("INVALID_CLI_ARGS", ...)`.
4. **`S58-VER-04` [MED] — Unhandled `PermissionError` in `write_regular_bytes_atomic_0600` & `_open_parent_dir_fd` (`aletheion_live_llm_audit.py:316-317, 373-409`):**
   - *Live Reproducers:* Calling `write_regular_bytes_atomic_0600(ro_dir / "cert.json", b"{}\n")` or `write_regular_bytes_atomic_0600(ro_dir / "sub" / "cert.json", b"{}\n")` on a `0o500` directory raised raw unhandled **`PermissionError`** at `L383` and `L316` instead of typed `AuditError("ATOMIC_WRITE_ERROR", ...)` (also recommend bounded `EEXIST` retry loop on `tmp_name`).

- **Non-Blocking Pre-Staging Note (`S58-NOTE-01` [LOW]):** `test_aletheion_live_llm_r5.py` contains a comment referencing the null device path on `L5` and `L496` (no actual write occurs; tests use scratch `os.mkfifo` cleanly) and internal `Track S58` phrasing in docstrings — tidy both during R2 / `siliquant` PR staging.
