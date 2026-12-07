# Cross-Architecture External Delta Audit Report — `AUDIT-SILIKERNELS-H19D-DELTA` (`Moissanite-Labs/silikernels @ 85ddd23f`)

- **Audit ID / Queue Item:** `AUDIT-SILIKERNELS-H19D-DELTA` (`#3807`, `#3829`)
- **Repository / Commit:** `Moissanite-Labs/silikernels` (`isPrivate == false`), branch `feat/h19d-smem-canary-and-1kib-folded-fwht` @ `85ddd23f81b8b5025bcfe76bc7f13b8d7b88ac0b` (`+1` DCO commit off `958bc04deeaeeae5cd26eb33e4fd9f8443e8b31f`, `9 files`)
- **Timestamp (UTC):** `2026-11-26T14:17:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet`) on `p1` (`verify_smem_canary_folded_fwht.py`), `p3` (`smem_canary_folded_fwht_results.json` + `bench.cu`), and `p4` (`smem_canary_folded_fwht_sm86.cu` + `.mk`) -> **`NEEDS-FIX`**
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) on `p1` (`verify_smem_canary_folded_fwht.py` + CI YAML) and `p4` (`smem_canary_folded_fwht_sm86.cu` + `.mk`) -> **`NEEDS-FIX`**
  3. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p2` (`test_smem_canary_folded_fwht_r5.py` + `README_SMEM_CANARY_FOLDED_FWHT.md` + `ptxas` receipt) -> **`NEEDS-FIX`**
  4. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_silikernels_h19d_delta`):**
     - Verified `HEAD == 85ddd23f81b8b5025bcfe76bc7f13b8d7b88ac0b` (`PARENT == 958bc04deeaeeae5cd26eb33e4fd9f8443e8b31f`) and all `9/9` SHA-256 digests (`#3829`), `3× -I` parity (`verify/verify_smem_canary_folded_fwht.py --check`: `f742e9231eadd22ea6c949cb1f1f4440be6a90e96765ce428b135c0987a357be`), `test_smem_canary_folded_fwht_r5.py` (`5/5 OK` `0.606s`), `aletheia mutate` (`141/141 = 100.0%` KILLED, `0` survived), `2/2` `git merge-tree --write-tree` (`RC=0`), and `0` `W10-OBS` / `H19` tags across all `cuda/`, `verify/`, `receipts/`, and `README_SMEM_CANARY_FOLDED_FWHT.md` files (excluding `.github/workflows/verify-smem-canary-folded-fwht.yml` CI grep regex).
     - **Reproduced Live:** Confirmed `load_strict_canonical_json` now blocks duplicate JSON keys (`DUPLICATE_JSON_KEY`), non-canonical whitespace (`RAW_JSON_NOT_CANONICAL`), and CRLF (`RAW_JSON_NOT_CANONICAL`), and `verify_pure_q_ast` now blocks `pow()`, `from math`, `import math as m`, `2 ** (0 - 1)`, `Fraction('1/2')`, `complex(1, 2)`, and literal `getattr(__builtins__, 'float')`. **However**, confirmed live that: (a) `.cu:173-179, 444-450` still executes raw 32-bit `atom.release.sys.global.add.u32` on packed `(ded << 16) | sec`, allowing multi-CTA SEC->DED carry and DED bit-31 wrap-to-zero, (b) `has_forbidden_energy_claim` returns `False` on `'j/tok'`, `'1 j/ tok'`, `'tokens_per_joule'`, `'x_nvml_y'`, `'wa\u0000tt'`, `'45.0% of stock power'`, `'energy per token'`, `'power-savings'`, and `'W 45.2'`, (c) `verify_pure_q_ast` passes `'x = (1).__truediv__(2)'`, `"import sys; m = sys.modules['math']"`, `"from fractions import Fraction as F; x = F('1.5')"`, `"import fractions; x = fractions.Fraction('1.5')"`, and `"k = 'float'; x = getattr(__builtins__, k)(1)"`, and (d) `bench.cu:108, 287-288` uses NaN-blind `>` and `std::fmax`.

---

## 1. Overall Verdict: **NEEDS-FIX** — All 5 H1/H2/H3/M1/M2 areas improved dramatically (`141/141` mutate, canonical JSON/dup-key/exact-pin hardening, OBS cleanup), but cross-CTA bitfield atomic carry/wrap in `.cu`, AST/energy regex bypasses, NaN-blind bench comparisons, and storm/seed pin holes remain

### Actionable Findings Requiring Repair

1. **HIGH (`H1` — Multi-CTA Packed-Lane Carry / Wrap in `.cu:173-179, 377-383, 444-450`):**
   - `pack_sec_ded_fail_closed` saturates per CTA into `(ded_sat << 16) | sec_sat`, then `silisense_ber_canary_add_sys` performs raw 32-bit `atom.release.sys.global.add.u32` on that packed word across CTAs / warps / launches (`holosphere_smem_canary_folded_fwht_sm86.cu:173-179`). Multiple dirty CTAs (or dirty warps on the unfolded baseline `:377-383`) summing `sec > 65535` carry from bits `0..15` into `ded` (`16..31`), and summing `ded` past `0xFFFF` (e.g., two CTAs with `0x8000`) wraps bit 31 out to zero (`ded == 0`). Separate `sec` and `ded` into distinct 32-bit words (or use a 64-bit counter / atomic `max`/CAS-saturate) and add a multi-CTA addition overflow test.

2. **HIGH / MEDIUM (`H2` — Fail-Open CI Grep & AST Holes):**
   - **CI grep fail-open (`.github/workflows/verify-smem-canary-folded-fwht.yml:37`):** `if grep -rnE ...` treats GNU `grep` exit code `2` (missing/renamed file) as `False`; assert files exist first, fail unless `grep` exits `1` (no match), make internal-tag matching case-insensitive, and scan `.cu`/`.md` for forbidden telemetry terms (`RAPL`/`NVML`/`nvidia-smi`/`tok/J`/`watt`/`joule`).
   - **Live-reproduced AST escapes (`verify/verify_smem_canary_folded_fwht.py:260-291`):** `verify_pure_q_ast` currently lets `'x = (1).__truediv__(2)'`, `"import sys; m = sys.modules['math']"`, `"from fractions import Fraction as F; x = F('1.5')"`, `"import fractions; x = fractions.Fraction('1.5')"`, and `"k = 'float'; x = getattr(__builtins__, k)(1)"` pass without raising `SmemCanaryVerifyError`. Block `__truediv__`/`__rtruediv__`/`__floordiv__`/`__float__`/`__pow__`, `sys`, module-qualified & aliased `Fraction(...)`, relative `ImportFrom` (`module is None`), and catch `SyntaxError` as `SmemCanaryVerifyError`.

3. **MEDIUM (`M1` — Live-Reproduced Energy Regex Gaps & Unpinned `w_hi`/Storm/Seed/Quant Fields):**
   - **Live-reproduced energy bypasses (`verify/verify_smem_canary_folded_fwht.py:162-193`):** `has_forbidden_energy_claim` returns `False` on `'j/tok'`, `'1 j/ tok'`, `'tokens_per_joule'`, `'x_nvml_y'`, `'wa\u0000tt'`, `'45.0% of stock power'`, `'energy per token'`, `'power-savings'`, and `'W 45.2'`. Normalize `[_\-]` and strip `Cc`/`Cs`/`Co` characters inside string values too, include bare `j` alongside `mj`/`uj`, remove the `(?!/\s)` gap, and match `"energy per token"` / `power` unit compositions cleanly.
   - **Verifier coverage holes (`verify/verify_smem_canary_folded_fwht.py:700-825`, `.mk:22-42`):**
     - `smem_sys_atomics == 0` forces `expected_red = Fraction(0, 1)` (`:700`) and `g3_calc` only checks `smem_sys_atomics <= 1` (`:803`), allowing `smem_sys_atomics == 0` at `rate_pct in {1, 10, 100}`; require `smem_sys_atomics == 1` when fault injection > 0.
     - Pin `sec16_packed_u32` and `ded120_packed_u32`, `hardware.sm == 86`, `hardware.nvcc_version == ptx.nvcc_version`, matching per-arm `seed` lists against `utf8_bpb_study.seeds` (currently `zip` at `:772-774` is positional), `eval_tokens`, and `train_wall_s_q`.
     - Add `--require-verdict CONFIRMED` (so `PARTIAL`/`FALSIFIED` receipts fail CI instead of exiting `0` with `PASS`), invoke `check-smem-canary-zero-spill` / overflow probe in CI/verify, and note/address `arm2b` and `arm4` reporting `fp16_quant_bpb_diff_q = ["0/1", "0/1", "0/1"]` (vs non-zero on `arm3`) plus `verdict: "CONFIRMED"` tension against `scope_note` calling `arm3` vs `arm2b` a `"practical statistical tie"` (`2/3` seeds).

4. **MEDIUM / LOW (`M2` — NaN-Blind Parity & Residual UB/Guard Notes):**
   - `holosphere_smem_canary_folded_fwht_bench.cu:108, 287-288`: `if (err > max_err)` (`:108`) and `std::fmax` (`:287-288`) discard NaN, and output buffers from `cudaMalloc` aren't poisoned before launch; add `std::isfinite` checks and non-finite NaN-safe comparison, plus `cudaGetLastError()` and `cudaDevAttrHostNativeAtomicSupported` guard diagnostics (`host_native_atomic_supported: false` on receipt). Also consider replacing `union alignas(16) SmemKvFwhtOverlay` (`holosphere_smem_canary_folded_fwht_sm86.cu:242-247`, barrier-ordered today) with typed `__shared__` byte storage + `memcpy` to avoid inactive union-member UB, and pass `--Werror all-warnings` to `nvcc` (currently `-Werror` is `-Xcompiler`-only).

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify/verify_smem_canary_folded_fwht.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`f742e9231eadd22ea6c949cb1f1f4440be6a90e96765ce428b135c0987a357be`) |
| `python3 -I -B verify/test_smem_canary_folded_fwht_r5.py` | **`5 / 5 OK`** (`0.606s`) |
| `aletheia mutate ...` (prior clean run on identical `@ 85ddd23f` tree) | **`141 / 141 = 100.0%` KILLED** (`0` survived) |
| Internal-tag leak scan across `cuda/`, `verify/`, `receipts/`, `README_SMEM_CANARY_FOLDED_FWHT.md` | **`0` matches** (`W10-OBS`, `H19[a-d]`, `Track S*`, `EXP-Q*`, `PREREG-*` outside `.github/workflows` denylist) |
| Live `git merge-tree --write-tree` (`2` branches vs `85ddd23f`) | **`2 / 2 RC=0`** |

- **Reviewed File SHA-256s (`85ddd23f81b8b5025bcfe76bc7f13b8d7b88ac0b`):**
  - `.github/workflows/verify-smem-canary-folded-fwht.yml`: `e44e932ec80aabd3576941930529df5de86fc401dfb4f191e83c561c8a51c71f`
  - `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md`: `b375cb18031c1789dcbf1418b64136839d355a79669de0829ec448098c3fc36f`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht.mk`: `22682716e6af4d5455fceb4e1fd5a88e9ece5a41ab65ab7f70b1d729c3ef81c1`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu`: `75d44070ca9fcc1e50e15e79789eaaf1831258999b66a33000fdddce19d1bd45`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu`: `1df85987589704ac34b05d17552732534be4ae0389a1854ca1e7d1422f785ff8`
  - `receipts/smem_canary_folded_fwht_ptxas_receipt.json`: `3f35d5f5f06299d22905aa6dfd001046c62df8542e7ff40d9f7e6050a414e378`
  - `receipts/smem_canary_folded_fwht_results.json`: `99926d9bfea9fffb93c8e2a45ecee97d0b496e78d71241140db5a26d69cc652e`
  - `verify/test_smem_canary_folded_fwht_r5.py`: `fa89ed66fa16ec4ffd3a9dd41e85cd294d93530e86eff711a4a4e230c5742717`
  - `verify/verify_smem_canary_folded_fwht.py`: `c2a2442f12de74a1e4aa0572be90db25a9b53bfba7c1d0f15f04734082683765`
