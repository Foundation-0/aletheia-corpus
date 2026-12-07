# Independent Clean-Room Audit Report: `AUDIT-149` (`Track S49` — RTX 3080 `sm_86` `110W` AC CUDA/PyTorch Tomography of Portal 53, Portal 59 & `Moissanite-Labs/siliquant#77`)

- **Audit ID:** `AUDIT-149`
- **Target:** `track-s49-rtx3080-siliquant-a16-cuda-tomography/` (`9` frozen files; cert `rtx3080_siliquant_a16_certificate.json`, `0o600`, SHA-256 `3a3ed2ac2a6bcb59bd215ffe0abc48f5651adffc19c80d620ceb32d7c0dac789`, `certificate_sha256=0b91ee737cef72ea27de41d11d722c07d3930c8d07cf42c942ca4d1266ac6f84`)
- **Auditor:** `gravity-probe` (zero shared code with target; isolated `0o700` snap verified and deleted; `0` source writes, `SRC_PYC=0`, `9/9` source SHA-256 bit-identical untouched; `0` GitHub pushes)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **Core Pure-$\mathbb{Z}/\mathbb{Q}$ Mathematics & Live RTX 3080 `sm_86` Silicon Results:** **`100.0%` VERIFIED** (independent theta-series DP ball counts, exact `f64`/`INT8` bounds, live `nvcc -O3 -arch=sm_86 -Xptxas -v` `0 B` spills across `24/24` kernels, live `mlos gpu-lease` CUDA parity & throughput reproduction, `mlos_zone_b_receipt.json` SHA-256 & clean hardware state, `100%` empirical token match).
  - **Zone-B Verifier & Report Defects (`4` live-reproduced findings `S49-VER-01..04`):** `2` HIGH + `1` MED Zone-B verifier/CLI gaps in `rtx3080_siliquant_a16_audit.py` / `oracle.py` + `1` LOW prose arithmetic typo on report L49 (~30-line R2 fix clears cleanly with zero change to `rtx3080_siliquant_a16_certificate.json` or any silicon measurement!).

---

## 1. Frozen 9-File Manifest & Source Integrity (`9/9` Verified Untouched)

| File | Lines | Bytes | Mode | SHA-256 | Report Manifest Match |
|---|---:|---:|---:|---|---|
| `RTX3080_SILIQUANT_A16_REPORT.md` | `158` | `21724` | `0o644` | `5ea626484ca0368979b56c713b61f71c6cbe280fb2f6ae016371f33ee512e9f5` | self |
| `mlos_zone_b_receipt.json` | `91` | `2627` | `0o600` | `d79ccc851ba80e33fb1b0db21c7eb8998eb1a3563d28e6304be8e1e307f68738` | EXACT |
| `rtx3080_siliquant_a16_audit.py` | `711` | `28767` | `0o644` | `e84d0b98699e228691b52ea890f1ab98fddc4d7a8b1f2646c40df4fadb95eb6a` | EXACT |
| `rtx3080_siliquant_a16_benchmark.py` | `916` | `41051` | `0o644` | `f2a688c7a36313e6400c77239870531030e5303ea6b3c41a2af76eeaf0d3b276` | EXACT |
| `rtx3080_siliquant_a16_certificate.json` | `1` | `4136` | `0o600` | `3a3ed2ac2a6bcb59bd215ffe0abc48f5651adffc19c80d620ceb32d7c0dac789` | EXACT |
| `rtx3080_siliquant_a16_empirical_results.json` | `914` | `28722` | `0o644` | `62fff8638cae3158fa3394a4c8be24b8827c7251be5c6ebb1d481bc8acbb13dd` | EXACT |
| `rtx3080_siliquant_a16_kernels.cu` | `2074` | `91268` | `0o644` | `0bd8df2e79f64ea2bed48c83ee11b6b597b816d458228a0f2420e2b3092f593d` | EXACT |
| `rtx3080_siliquant_a16_oracle.py` | `630` | `27362` | `0o644` | `c5a9383a56d970f99f1b2352d2f30ce2aaa779910937dc6f982e07dd7d2cf4de` | EXACT |
| `test_rtx3080_siliquant_a16_r5.py` | `905` | `43929` | `0o644` | `57136d947756af6e524d56f094fac9a42ad91286493bee0f4a87a098fa137468` | EXACT |

---

## 2. What Passed `100.0%` (Zero-Shared-Code Math, Live RTX 3080 Silicon, Parity, Mutation & Static Gates)

1. **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Algebra & Theta-Series DP (`100%` Match):**
   - Independently enumerated `[16,11,4]` extended Hamming code (`2,048` codewords, $d_{\min} = 4$, all-even weights `{0:1, 4:140, 6:448, 8:870, 10:448, 12:140, 16:1}`, kissing number `2,272`) and `[8,4,4]` (`16` codewords, $d_{\min} = 4$, kissing number `240`).
   - Independently built the $A_{16}$ lattice theta series $\Theta_{A_{16}}(q) = \sum_w A_w \theta_{\text{odd}}(q)^w \theta_{\text{even}}(q)^{16-w}$ up to degree `5213`, confirming `0` odd-degree terms (even-norm theorem), `[q^4] = 2272`, and exact polynomial-power ball counts:
     - `18B` `hampack` ($A_{16}^2$, `bound=1207`): exact count **`85249697968064323459110312223931592722113`** (`136` bits, limbs `0x7752db132dcdc6c1`, `0x86be9b4e7b2dc8f8`, `0x00000000000000fa`), $\max|v| = 34$, $\max\|v\|_1 \le 196$, `f64` margin `4194304/100303` (`41.82×`), DP table `30,615,552 B` (`7.30×` L2).
     - `72B` `hammingindex` ($A_{16}^8$, `bound=5213`): exact `560`-bit count matching all `9/9` hex limbs (`0x4f304e07b16d5101..0x0000fa0bf675059d`), $\max|v| = 72$ (`> 64`, `<= 127` INT8), $\max\|v\|_1 \le \lfloor\sqrt{128 \cdot 5212}\rfloor = 816$, `f64` margin `1048576/104397` (`10.04×`), compressed DP table `24,380,664 B` (`5.81×` L2).
   - Verified `Block-H2` (`78 <= 127`) vs `WHT_4/8/16` (`156/312/624`), exact `4.5000 bpw` (`9/2`) byte counts (`9,437,184 B` & `33,030,144 B`), and exact RTX 3080 GDDR6 peak (`48008/125 = 384.064 GB/s`, `768128/1125 = 682.7804 Gwt/s`).
2. **Live RTX 3080 `sm_86` Compilation & Live Hardware Parity Check (`mlos gpu-lease --mode train`):**
   - `nvcc -O3 -arch=sm_86 -Xptxas -v`: **`24/24` compiled kernels**, `15–78` registers, **`0 B` stack frame, `0 B` spill stores, `0 B` spill loads**.
   - Live binary re-execution under `mlos gpu-lease --mode train` reproduced `0` syndrome errors, `0` bit mismatches, and `rel_l2 < 1.9e-7` across all direct and enumerative arms:
     - `4096×4096`: `7/7` direct arms clean (`A16_axis_preencoded_dp4a = 575.71 Gwt/s`, `rel_l2 = 5.33e-8`); `hampack_18B = 4.215 Gwt/s` (`rel_l2 = 1.57e-7`); `hammingindex_72B = 0.558 Gwt/s` (`rel_l2 = 1.81e-7`).
     - `4096×14336`: `7/7` direct arms clean (`A16_axis_preencoded_dp4a = 610.82 Gwt/s`, `rel_l2 = 7.20e-8`); `hampack_18B = 3.692 Gwt/s` (`rel_l2 = 1.20e-7`); `hammingindex_72B = 0.496 Gwt/s` (`rel_l2 = 1.77e-7`).
   - `mlos_zone_b_receipt.json` (`0o600`): independently recomputed `receipt_sha256 = de1a1b18b65497c629cfa6116eb0be70d4fcdf399e8c2cb2d157b005c051102d` (EXACT match), `clean_hardware_run=true`, `anomalies=[]`, `determinism_zone="B"`, `exit_code=0`.
   - `FROZEN_SAMPLED_TOKENS` cross-checked against `rtx3080_siliquant_a16_empirical_results.json`: **`0` mismatches (`100%` match)**; `measured_live_model_weights: false` honesty tag verified.
3. **4-Mode Parity, Live Mutation, AST `BoolOp`, CLI Fuzzer & Static Hygiene:**
   - 4-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`): `--standalone --json` `3a3ed2ac...` ×4, `--check` `OK` ×4, `--verify-receipts .` `13/13 OK` ×4, `test_rtx3080_siliquant_a16_r5.py` **`7/7 OK` ×4**.
   - Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd`: `oracle.py` **`2/2`** + `audit.py` **`65/65`** = **`67/67` (`100.0%`, `survived=0`, `truncated=False`)**.
   - Whole-file AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`): `oracle.py` **`92/92` (`18` nodes)** + `audit.py` **`147/147` (`26` nodes)** = **`239/239` (`100.0%`, `surv=[]`)**.
   - `S19c` CLI surface: **`23/23 PASS` (`bypasses=0, crashes=0`)**.
   - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts rtx3080_siliquant_a16_audit.py test_rtx3080_siliquant_a16_r5.py`: **`PASS`** (`9` files, `2/2` R4, `0` safety findings, `0` bare `assert`s, `0` CRLF, `0` leaks, `PYC=0`).

---

## 3. `4` Live-Reproduced Defects Requiring Crisp R2 FF (`S49-VER-01..04`)

1. **`S49-VER-01` [HIGH — `bool`-in-`int` & Hollow Ratio Bypasses on `secondary_audit_payload` / `full_replay=False` (`rtx3080_siliquant_a16_audit.py:489-588`)]:**
   - `a16_weight_enumerator` checks `we != expected_we` (`L491`) without verifying `_is_plain_int(v)` on values: re-signing with `"0": True, "16": True` is **ACCEPTED (`valid=True`, `certificate_sha256=511d6482...`)** under `verify_certificate_payload(..., full_replay=False)` and `secondary_audit_payload` (`True == 1` in Python).
   - Ratio checks at `L534-537` and `L565-587` only enforce loose inequalities (`<= 40`, `<= 10`, `<= 1000`, `<= 1`): re-signing with forged `hampack_18b_f64_margin=[41,1]`, `hammingindex_72b_f64_margin=[11,1]`, and `preenc_over_hammingindex_72b_gemv_speedup=[999999,1]` (`999,999×`) is **ACCEPTED (`valid=True`, `certificate_sha256=fb5e8fa8...`)** under `full_replay=False` (note: `full_replay=True` rejects both via `REPLAY_MISMATCH`).
   - *Fix:* Enforce `_is_plain_int` on every `int` leaf (including `a16_weight_enumerator` values) and check exact expected fractions / cross-recomputed ratios inside `secondary_audit_payload` (or iterative exact-type structural pin).
2. **`S49-VER-02` [HIGH — Zone-B API / CLI Raw Crashes & Unguarded `NaN` Write (`audit.py:223-265,317,387-410,446,661`, `oracle.py:471,571`)]:**
   - **`S19c` `FR1`/`FR0`/`SEC` FAIL (`17/18`, `crashes=1` on `ZB09_non_dict_root`):** `secondary_audit_payload` (`L449`) does not check `if type(payload) is not dict:` before `payload.keys()`, raising raw `AttributeError` on `[]`, `"str"`, `123`, `True`.
   - **CLI `--check` NUL/Surrogate Raw Crashes:** Passing `"a\x00b"` or `"bad\ud800.json"` raises uncaught `ValueError` / `UnicodeEncodeError` in `main()`.
   - **CLI `--verify-receipts` Raw Traceback (`rc=1`):** Running `--verify-receipts` on a directory with empty `{}` JSON receipts crashes with uncaught `KeyError: 'bare_metal_sm86_cuda'` instead of fail-closed `AuditError` (`rc=2`).
   - **Depth-2000 Nested Dict Bypass in `parse_strict_certificate_bytes`:** `parse_strict_certificate_bytes(('{"a":'*2000 + '0' + '}'*2000 + '\n').encode())` succeeds without error because `_validate_json_tree` is not invoked inside `parse_strict_certificate_bytes` (note: `verify_certificate_file` catches it afterward via `secondary_audit_payload`).
   - **`write_certificate_atomic` Writes Invalid `{"x":NaN}`:** `oracle.canonical_json_bytes` omits `allow_nan=False` and `_validate_json_tree`, so `write_certificate_atomic(p, {"x": float("nan")})` writes non-JSON `{"x":NaN}` to disk!
   - *Fix:* Guard `type(payload) is not dict` at entry of `secondary_audit_payload`, enforce NUL/UTF-8 surrogate validation in `_validate_path_arg`, catch `(KeyError, TypeError, AttributeError, ValueError)` in `verify_live_receipts` / `verify_receipts_directory`, call iterative `_validate_json_tree` inside `parse_strict_certificate_bytes` and `write_certificate_atomic`, and pass `allow_nan=False` in `oracle.canonical_json_bytes`.
3. **`S49-VER-03` [MED — Missing Logical `$PWD` Symlink Guard & Temp Hardlink/Retry Hardening (`audit.py:223-232,334-354`)]:**
   - Running `--check cert.json` from `real_dir` with `PWD=<sym_dir>` returns `rc=0` (`valid=True`); add `_walk_dir_nofollow` check on absolute `os.environ["PWD"]` for relative paths (plus `try/except OSError` around root/cwd `os.open`, `fstat(fd).st_nlink == 1` before `os.replace`, bounded `EEXIST` retry, and `try/except OSError` on temp `os.unlink`).
4. **`S49-VER-04` [LOW — Report Prose Arithmetic Typo on `f64` $L_\infty$ Integers (`RTX3080_SILIQUANT_A16_REPORT.md:49`)]:**
   - Report L49 writes `W_max = 64: 9,002,798,718,124,032` and `W_max = 65: 9,143,467,448,094,720`; exact values are `128 * 64 * 65504 * 2^24 = 9,002,801,208,229,888` (`<= 2^53 = 9,007,199,254,740,992`) and `128 * 65 * 65504 * 2^24 = 9,143,469,977,108,480` (`> 2^53`). `oracle.py` computes the exact true integers; only the prose table at L49 needs the two numbers corrected.
