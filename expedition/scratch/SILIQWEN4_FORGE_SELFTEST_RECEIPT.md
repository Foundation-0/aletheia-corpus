# SiliQwen-4 BANKAI (`.slqw v4`) Engineering & `$0` Pre-Flight Self-Test Receipt

- **Date (UTC):** `2026-12-04`
- **Repository & Local Branch:** `$HOME/Projects/siliqwen` on branch `feat/siliqwen4-bankai-8gb` (branched off `siliqwen-v2 @ f12b2e1`)
- **Local Commit SHA:** `71b4ad73fcae08e03318ac5a26d9f5e9643a76e0` (**`0` remote pushes**, working tree clean)
- **Primary Flagship SKU (Locked):** **`B2` Pro** (`D4/4D4 + H64` `2.125 bpw`, `184/256` hot GPU + `72/256` pinned RAM, `6.8623 GiB` GPU weights, `7.6729 GiB` @ `64K` VRAM, `12.5646 GiB` RAM); `B1` Pure (`1.5625 bpw` 100%-GPU) & `B2-Max` (`4.125 bpw` hybrid) cleanly supported alongside.
- **Guardrails Honored:** `WEIGHTS=0` locally, `0` Brev/cloud spin-up (`$0.00` spend), CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`), zero Claude anywhere (`H4`), zero bare `assert`s, zero symlinks, zero `__pycache__`, zero CRLF, all 9 pinned SiliQwen-2.0 hashes untouched.

---

## 1. Delivered Files & SHA-256 Manifest

| File (`$HOME/Projects/siliqwen/...`) | Role | SHA-256 |
| :--- | :--- | :--- |
| `siliqwen/__init__.py` | Lazy pure-stdlib exports for SiliQwen-4 (0 top-level `torch`) | `781b38aee04b815adeccf5ac5e0cb02654922db73bf5ed0d73ed4da885e518b4` |
| `siliqwen/siliqwen4_codecs.py` | Symlink-proof I/O (`O_DIRECTORY\|O_NOFOLLOW`, `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC`, `O_CREAT\|O_EXCL\|O_NOFOLLOW`, pre/post `fstat`), strict JSON, `SafeTensorsPreReader`, exact pure-`int`/`Fraction` 8 GiB budget verifier, `D4/4D4*+H64` (`1.5625 bpw`), `D4/4D4+H64` (`2.125 bpw`), `E8+H64` (`4.125 bpw`), `MXFP8`, `.slqw v4` 256B container + `CRC-32`/`SHA-256`/`Murmur3-fmix32` IRIS verifier | `c7e09f97eb00c389c250308c62d7e07eca5c3a885329d7162c0cb84da8c0644c` |
| `siliqwen/siliqwen4_runtime.py` | Faithful `Qwen4-35B-A3B` topology (`3:1` GDN+QSA, `4`-stream `GatedResidual`, `256E` top-8 MoE + shared expert, `L1` CPU-PLE, `NVFP4` KV + `FP8` Indexer + `FP32` GDN state), `Hyst2MoECache256` (`Monna 2^8=256`, `ClassLRU CRF=128`, `WRouterLookahead`, Kirchhoff verifier), `DetReduce-Core Fix A` (`--deterministic-fix-a`), modular `SiliLoop` (`--enable-sililoop`, `SlicedLoRALinear` `alpha_0=0` + `Depth-Jerk M_3` + Read-Only `Shadow-GDN`), pluggable `QSAIndexerBackend` (`fp8`/`d4_h64`/`e8_h64`, Fix A `0`-ULP Top-K, `D3` query-jerk scan cache), hardened `NvmlEnergyMonitorV4` | `cb4f48954fe0273a0124be09927d75cd95f9d7196226f03b49cd3d89587e57bb` |
| `siliqwen/siliqwen4_quant_packer.py` | `T2` Gauge-Respecting `PostTrain-KN` (`G_diag` + offline `GL(d)^H` SPD-whitened `H_d` PLE fold), streaming HF shard packer (keeps `38.15 GiB` PLE on host RAM -> `65.26 GiB` VRAM peak on Brev `95 GiB` `sm_120`), modular `PLEOptConfig` (`sharded` / `token_major_zipf`, `e8_ple_offline` / `d4_4d4_h64` / `d4_4d4star_h64`), atomic `.slqw v4` + `SHA256SUMS` + `STAGE1_VERDICT.json`, `--cpu-selftest` & `--torch-selftest` CLIs | `1ab6a184adbd312391012e8bbdc63b2b530813145f3af5d24d33d71067b421a3` |
| `siliqwen/eval_siliqwen4_gates.py` | Fail-closed teacher-vs-quant kill-gate driver (`B2` `<=0.04` NLL / `<=0.06` KL, `B1` `<=0.08`/`<=0.12`, `B2-Max` `<=0.015`/`<=0.02`), `3x` `DetReduce` `0`-ULP check, `8 GiB` budget guard, closed-keyset `hf_release_receipt.v1` staging manifest & strict re-derivation verifier | `fb5ff7a027eb9136277373eec76567add53b9624b0cd3ec66d87a0d1548ea1fe` |
| `scripts/run_brev_siliqwen4_build.sh` | 1-pass turnkey Brev `sm_120` cloud build script (default `--dry-run` `$0`, `--sku B2`, mandatory local Stage-0 pre-flight, `trap` fail-safe teardown, pulls strictly into `$HOME/hf-releases/SiliQwen-4-8GB/`) | `230a8df6167c52246e70c18325f46ceeeee0ddba662b00238bc02a03c8b37fbd` |
| `tests/test_siliqwen4_cpu.py` | Pure-stdlib `3x -I` unit tests (`SafeTensorsPreReader` direct + HF `blobs/*` + escape reject, `Monna-256`, `NvmlEnergyMonitorV4` fallback, zero `torch` import, zero bare `assert`s) | `c9ea58cb710e00fc27909a8e31c8c54eb07843d2c164737d978a4e932a37e6dd` |
| `tests/test_siliqwen4_torch.py` | `$0` CPU mock PyTorch end-to-end tests (`PostTrain-KN` -> pack -> verify -> reload `strict=True` -> prompt -> cache -> SiliLoop -> QSA indexer -> gates) | `040d9d9105f745f825643459deef5d2cbdcfa666debf0b38a20b82bab61c5813` |

---

## 2. Verification Summary (`$0` Local CPU + Mock PyTorch — `20/20` Unit Tests + `3x -I` Bit-Exact)

### 2.1 `3x -I` Bit-Exact Pure-CPU Self-Tests (`-I -B`, `-I -O -B`, `-I -B -W error`)
- **`siliqwen4_quant_packer.py --cpu-selftest`:** bit-exact across all 3 invocations (`torch_imported: false`, `overall_pass: true`):
  - SHA-256: `fa94d41f4487e27721e53da357c9705c63830c50c527203d047ba8bb8b32a2c8`
  - Exact `D4` spherical-design proof: `[D4 : 4D4*] = 64` (`1.500 bpw`), `[D4 : 4D4] = 256` (`2.000 bpw`), Shell-1 (`24` roots) & Shell-2 (`24` vectors) exact `D^3 = 0`, 5-design isotropy `E[u_i^4] = 1/8`, `E[u_i^2 u_j^2] = 1/24`, `|W(F4)| = 1,152`.
  - Pure-Python codec SQNR (`0.0` lattice round-trip error): `D4/4D4*+H64` = `6.5921 dB`, `D4/4D4+H64` = `10.0388 dB`, `E8+H64` = `20.3090 dB`.
  - Pure-Python `PostTrain-KN` invariance: `kn_max_abs_err = 1e-15`.
  - `9/9` R5 fail-closed tamper controls PASS (`SLQW4_TENSOR_CRC_MISMATCH`, `SLQW4_BAD_VERSION`, `OPEN_REGULAR_FAILED` symlink, `SLQW4_TRUNCATED_HDR`, `JSON_DUP_KEY`, `JSON_BAD_CONSTANT`, `JSON_NEG_ZERO`, `JSON_FLOAT_UNDERFLOW`, `CR_FORBIDDEN`).
- **`eval_siliqwen4_gates.py --cpu-selftest`:** bit-exact across all 3 invocations (`overall_pass: true`):
  - SHA-256: `cc4c00421107b14809337e4d571cf8c3fbfd163d88f18150fd3e9894a9e193f0`
  - `8/8` R5 kill-gate threshold trip tests + `STAGING_HOST_PATH_LEAK` guard PASS.
- **Unittest Suites (`20/20` PASS, `0` regressions on SiliQwen-1.0 / 2.0):**
  - `tests/test_siliqwen_cpu.py`: `6/6 OK`
  - `tests/test_siliqwen_v2_cpu.py`: `4/4 OK` (all 9 pinned v2 hashes verified intact, `0` internal ID leaks)
  - `tests/test_siliqwen4_cpu.py`: `4/4 OK`
  - `tests/test_siliqwen_torch.py`: `4/4 OK`
  - `tests/test_siliqwen4_torch.py`: `2/2 OK`

### 2.2 Exact Full-Scale `Qwen/Qwen4-35B-A3B` 8 GiB VRAM & 31 GiB Host RAM Budgets
Verified to the exact byte against `qwen4_8gb_budget_verified.json`:

| SKU | Routed Codec & Residency | GPU Weights (`B` / `GiB`) | VRAM @ `64K` (`GiB`) | Host RAM (`GiB`) | Fits `8 GiB` @ `64K` & `31 GiB` RAM? |
| :--- | :--- | ---: | ---: | ---: | :---: |
| **`B2` Pro *(PRIMARY)*** | `D4/4D4+H64` `2.125 bpw` (`184/256` GPU + `72` RAM) | `7,368,336,012` (`6.8623`) | **`7.6729`** | `12.5646` (`7.7962` w/ `PLE-Opt D4`) | **PASS** |
| **`B1` Pure** | `D4/4D4*+H64` `1.5625 bpw` (`256/256` GPU) | `7,509,893,772` (`6.9941`) | **`7.8047`** | `10.3234` | **PASS** |
| **`B2-Max`** | `E8+H64` `4.125 bpw` (`96/256` GPU + `160` RAM) | `7,446,979,212` (`6.9355`) | **`7.7461`** | `19.9914` | **PASS** |

### 2.3 `$0` CPU Mock PyTorch End-to-End Self-Test (`4L 3:1 GDN+QSA`, `4`-stream HC, `16E` top-2 MoE, `L1` CPU-PLE, `strict=True`)
- **`T2` `PostTrain-KN` Pre-Quant Forward Invariance:** `Δf_0 = 2.494e-18` (`< 1e-12`, `5,280` `G_diag` + `1,024` `GL(16)^4` SPD-whitened PLE DOFs; `eval_siliqwen4_gates --mock-eval`: `3.524e-18`).
- **Pack -> `--verify` -> Reload (`strict=True`) -> Dequant -> Autoregressive Prompt Results:**

| Mock Arm | SKU | PLE Layout / Codec | Routed SQNR (`dB`) | PLE SQNR (`dB`) | Max Lattice RT Err | Mock `ΔNLL` / `KL` | Prefill-vs-Cache Err | Kirchhoff Violations |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `b2_pro` *(PRIMARY)* | `B2` | `sharded` / `e8_ple_offline` | `9.2881` | `21.5057` | `0.0` | `+6.0e-6` / `0.0` | `0.0` | `0` |
| `b1_pure` | `B1` | `sharded` / `e8_ple_offline` | `6.7164` | `21.5057` | `0.0` | `+6.0e-6` / `0.0` | `0.0` | `0` |
| `b2_max` | `B2-Max` | `sharded` / `e8_ple_offline` | `21.4261` | `21.5057` | `0.0` | `+6.0e-6` / `0.0` | `0.0` | `0` |
| `b2_ple_opt` | `B2` | `token_major_zipf` / `d4_4d4_h64` | `9.2881` | `9.3463` | `0.0` | `+5.4e-5` / `0.0` | `0.0` | `0` |

- **Modular Hook & Determinism Checks (All PASS):**
  - `DetReduce-Core Fix A`: `3x` repeated greedy decode byte-identical (`0` ULP) across `B2`, `B1`, `B2-Max`, plus PyTorch tensor permutation exact equality (`torch.equal == True`).
  - `SiliLoop` (`--enable-sililoop`): `passes_executed = 2`, Read-Only `Shadow-GDN` committed exact QSA KV length `6` (`0` extra KV leak), atomic 2-phase `update_slices_atomic` rejected `NaN` cleanly without mutating live weights.
  - Pluggable `QSAIndexerBackend`: verified `key_mode="d4_h64"` + `DetReduce Fix A` `0`-ULP Top-K + `D3` query-jerk adaptive scan cache (`scan_refreshes = 4`, `scan_cache_hits = 2`, bit-exact repeated decode).
  - `NvmlEnergyMonitorV4`: verified CPU-only fallback (`nvml_available = False`, `telemetry_complete = False`, `nvml_avg_power_w = None`, verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*).
  - `scripts/run_brev_siliqwen4_build.sh --dry-run`: **PASS** (`$0.00` spend, zero cloud instances created).

### 2.4 `aletheia audit-check` Hygiene Proof
- Per-file `audit-check --safety-scan --include-host-hygiene` on all `8/8` new/modified files: **PASS**.
- Repo-wide `audit-check $HOME/Projects/siliqwen --safety-scan --include-host-hygiene` (`42` files, `25` `.py`, `2` `.json`): **PASS** (`crlf=0, pycache=0, leak=0, syntax_error=0, bare_assert=0, unseeded_rng=0, json_error=0, safety_findings=0, path_findings=0, symlink=0`).

---

## 3. Exact 1-Command Brev `sm_120` Launch Plan (ZERO Spin-Up Executed Yet!)

When PI approves live cloud spend (`~$4.80–$7.20`, hard cap `< $10.00`, `1x g7e.4xlarge`, `95 GiB sm_120`, `128 GiB` RAM, automatic `EXIT` teardown):

```bash
# Primary Flagship B2 Pro (default) — add --enable-sililoop / --ple-layout token_major_zipf / --qsa-indexer-mode d4_h64 per sibling probe verdicts:
bash "$HOME/Projects/siliqwen/scripts/run_brev_siliqwen4_build.sh" \
  --sku B2 \
  --execute-cloud \
  --confirm-spend-under-10usd
```

To build all three SKUs (`B2`, `B1`, `B2-Max`) in one pass and stage verified `.slqw v4` bundles + `SHA256SUMS` + `STAGE1_VERDICT.json` into `$HOME/hf-releases/SiliQwen-4-8GB/`:

```bash
bash "$HOME/Projects/siliqwen/scripts/run_brev_siliqwen4_build.sh" \
  --sku ALL \
  --execute-cloud \
  --confirm-spend-under-10usd
```
