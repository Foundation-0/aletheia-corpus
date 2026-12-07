# R2 Closure Receipt — `ahrazzle/soko` `Packed24` (`3^5 = 243`) & Flow-Cut / Conservation Transfer

- **Date (UTC):** `2026-12-05`
- **Worker & Board Ref:** `soko-pack-r2-fix` (`#6795`, closing `AUDIT-SOKO-PACKED24-R1` from `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PACKED24_R1_DEC05.md`)
- **Budget & Hygiene:** `$0.00` CPU-only, **`ELF=0`**, **`PYCACHE=0`**, **`CRLF=0`**, **`DOT_LAKE=0`**
- **Staged Directory:** `$HOME/Projects/expedition/scratch/soko_packed24_transfer/` (`9` pure UTF-8 text files)
- **Closures Completed:** **`1/1 P0 | 5/5 P1 | 9/9 P2`** (all blocking, material, and hygiene items closed with live verification)

---

## 1. Staged File Manifest & SHA-256 Digests

| File | Lines | SHA-256 | Role |
| :--- | ---: | :--- | :--- |
| `lean4/lean-toolchain` | `1` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | Stock `leanprover/lean4:v4.36.0` pin |
| `lean4/lakefile.toml` | `12` | `f01694313440de4a98b343f3e79e871c3a479c15adef1e35ebead143fdc31cc6` | `SokoPacked24Specs` (`0` external deps) |
| `lean4/lake-manifest.json` | `6` | `99cea347b19d447010f97512cc72799a9837f7b86ed4e15c1abf14cb59ac1d25` | `"packages": []` |
| `lean4/Packed24Ternary.lean` | `1,438` | `d8d587eb2aa89adb3c6e14f92a28364edbde333464ba7e0a796583b51c846008` | Family A (`96/96` theorems, `T_A1..T_A12`, literal `[]` axioms) |
| `lean4/FlowCutConservation.lean` | `2,141` | `4aae819cd3de830a179f2caeba840e443ba775f5abd8a4742b5b2bfa6c4b1aa6` | Family B (`104/104` theorems, `T_B1..T_B7` + `T_B4b`, literal `[]` axioms) |
| `lean4/VerifyAxioms.lean` | `206` | `541246a6ab2e065aa157f67175e68bd50c086b143e98240d57e2c6e975957788` | Exhaustive `#print axioms` covering all `200/200` theorems |
| `verify_packed24_ternary.py` | `1,326` | `cca3a3dd93a06ae38d07bfacbfd1978d68b3209bbaa1f1e02cfb7c71ecfe029e` | Exact-`Q`/int verifier + concrete Sokoban BFS + golden parity + `9` `R5` controls |
| `verify_lean_axioms.py` | `439` | `dcbe0002f6a19d98c73f1fa094036572f5e4908f8715117d071d2270a8879cc6` | Fail-closed `[]`-only Lean axiom verifier + `2` `R5` controls |
| `packed24_lut.c` | `1,711` | `d9d808ba88c2ef7b405cd68d9fb2eb6fba64cb6c419b02d37c53fdebdd04fc93` | C11 scalar 243-LUT + matched 2-bit LUT + AVX2 + fair aligned bench + golden parity |

---

## 2. Finding-by-Finding Closure Matrix (`1 P0 | 5 P1 | 9 P2`)

| ID | Audit Defect | Concrete R2 Closure & Evidence |
| :--- | :--- | :--- |
| **`P0-1`** | Unfalsifiable 1D descending-int conservation loop (`verify_packed24_ternary.py:733-748`) | Replaced with full concrete 2D Sokoban 4x5 `roomIII14Geom` BFS (`generate_legal_sokoban_moves`, `verify_bedrock_transition_conservation`): explores all `48` reachable board configurations (`98` walks, `7` conserving pushes, `1` strictly consuming drain push `12 -> 17` dropping `Phi: 9 -> 8`), verifies exact total box conservation (`9 == 9`), `collar <= 9 - kIn`, and unreachability of the concrete 10-box deficit board (`Phi = 10`). Added **`R5_09_CONSERVATION_ILLEGAL_TELEPORT`** catching BOTH illegal box-creation (`9 -> 10`) AND illegal exterior->collar teleport (`Phi: 8 -> 9` at constant total boxes) with `ERR_CONSERVATION_BREACH`. |
| **`P1-1`** | Rigged `cols=4160` benchmark (`%160==0` vs `%128==64`) + asymmetric scalar 2-bit baseline (`packed24_lut.c`) | Removed `cols=4160` completely. Benchmarked fair mutually-aligned `lcm(160,128)=640` widths (`5120`, `6400`) and real LLM widths (`4096`, `11008`) in BOTH L3-resident (`4096` rows) and DRAM-streaming (`32768`/`16384` rows, `> 24 MiB` L3) regimes. Added matched 4-trit L1-tiled 256-entry scalar 2-bit LUT (`gemv_twobit_lut_tiled_i8`) and reported exact `-20.000%` (`4:5`) weight-byte reduction alongside honest single-core AVX2 & matched-LUT scalar ratios (Section 5). |
| **`P1-2`** | `T_A11` only proved functional `unpack5` wrapper without concrete 243-LUT, tail-padded slice GEMV, overflow bounds, or C reciprocal bridge (`Packed24Ternary.lean`) | Upgraded `T_A11_lut_gemv_exact_equivalence` to prove exact equivalence of concrete precomputed 243-entry `actDotLut243` & `weightDecodeLut243` tables indexed via `listGetD` (`lut243Lookup`, fail-closed `UInt8` `lut243LookupByte?`), arbitrary-length (`N % 5 != 0` inclusive) zero-padded slice GEMV (`packList5`, `lut243DotPacked`), exact `int16_t` (`<= 640`) & `int32_t` (`<= 2147483520` for `N <= 16777215`) non-overflow bounds, and closed-form Euclidean proof `T_A12_reciprocal_mulhi16_exact` of C's `21846/7282/2428/810 >> 16` multipliers across all `243` codes — **`96/96` theorems literal `[]` axioms**. |
| **`P1-3`** | `BedrockConserved` never defined in Lean; `T_B4` was purely abstract (`FlowCutConservation.lean`) | Retained general parametric `T_B4` AND added concrete 2D Sokoban formalization (`BedrockZone`, `BedrockGeometry`, `BedrockConservedState`, `BedrockStep`, `roomIII14Geom`) proving exact total-box conservation, dead-end exterior pocket monotonicity (`bedrockStep_phi_nonincreasing`), exact zone partition (`bedrock_collar_partition_exact`), and `T_B4b_bedrock_conserved_concrete_grid` instantiating `T_B4` with concrete `M = 9` legal drain push (`9 -> 8`) and unreachable 10-box deficit board — **`104/104` theorems literal `[]` axioms**. |
| **`P1-4`** | `#print axioms` exited `RC=0` even when `propext` was present (`VerifyAxioms.lean`) | Kept `VerifyAxioms.lean` strictly `--lean-audit`-clean (`200/200` `#print axioms` entries, zero `#guard_msgs`/`elab`/`run_cmd`) and added fail-closed `verify_lean_axioms.py` verifying 100% theorem coverage, `lake build` (`0` warnings), literal `does not depend on any axioms` on `200/200` theorems (exiting `RC=2` on ANY `depends on axioms:` including `propext`/`Quot.sound`/`Classical.choice`), `leanchecker --fresh`, plus `2/2` live R5 controls (`R5_AX_01_PROPEXT_INJECTION`, `R5_AX_02_OMITTED_THEOREM`). |
| **`P1-5`** | Unasserted PQ min-cut/separation counts, literal Lawler `orig_cost=0`, unasserted C counters/ratio, zero C↔Python parity | Asserted `min_cuts_enumerated >= 15` (`20`) and `strict_pq_expansions >= 1` (`5`); evaluated Lawler `orig_cost = 0` & `[1000, 2000, 10, 1000]` via `shared_pred_cut_cost` & `directed_cut_capacity`; tracked real counters (`243`, `243`, `13`, `15`, `7`, `6`) and asserted exact `5 * p24_bytes == 4 * twobit_bytes` on `640`-aligned widths in C; implemented bit-for-bit C11↔Python `--dump-golden` & FIPS-180-4 SHA-256 parity across `7` edge shapes + `13` sentinels (`c0afe5277ce2400fda190b880c0ead644ae035a1be954e8ac07bf24b6f6ab616`). |
| **`P2-1..9`** | Comment `173` vs `227`; AST import/attr/f-string hardening; `aligned_p24_bytes > 0` + `act_lut` R5 + C `0`-dim & 2-bit R5; AVX2 per-row `v_row_bad` precedence; `int32_t` col bound; binary `MiB` + `clock_gettime`/`iters>0` guards; independent `act_lut` decode; Lean docstrings; explicit compiler flags | **All `9/9` closed:** `code 227` fixed & asserted; `verify_self_ast_purity` enforces import allowlist, attribute calls, `eval`/`exec`/`__import__`, and float format-spec rejection; `R5_01`/`R5_05` exercise BOTH weight-LUT and act-LUT; C tests `rows=0`/`cols=0`, 2-bit code-`3`/`-3` tail-pad, and `cols > 16777215 -> -5`; AVX2 checks `v_row_bad` per row before tail checks (verified by R5 precedence test); `packed24_lut.c` uses exact binary `MiB` (`1048576.0`), checked `monotonic_ns_checked`, and `iters > 0`; `build_activation_lut243_exact_q` validates `x_vec` and decodes via `unpack5_byte`; `netFlowVal` & `T_B6` docstrings clarified; exact compiler flags listed below. |

---

## 3. Lean `4.36.0` Verification (`200/200` Literal `[]` Axioms, `3x` Bit-Exact Build)

- **3x Clean From-Scratch `lake build` (`0` warnings, `RC=0`):**
  - `Packed24Ternary.olean`: `18f82c6650f68c384132a342e93ff535316f5714280a10fa9dea6d82389df01e` (`3/3` bit-exact)
  - `FlowCutConservation.olean`: `0de0428d9da5669c7d55f50742a12205fffc30544cdb28335373353beca2e06d` (`3/3` bit-exact)
  - `VerifyAxioms.olean`: `5e9733878fdd130120bac2a7a0986dbb9ff1f14a78f6d129092b809437facd69` (`3/3` bit-exact)
- **Exhaustive Zero-Axiom Purity (`verify_lean_axioms.py --r5-controls`):**
  - `200/200` declared theorems (`96` `Packed24Ternary` + `104` `FlowCutConservation`) match literal `does not depend on any axioms` (`0` nonempty-axiom theorems, `0` stderr).
  - `leanchecker Packed24Ternary`, `leanchecker FlowCutConservation`, `leanchecker VerifyAxioms`, and **`leanchecker --fresh VerifyAxioms` -> `RC=0`**.
  - R5 fail-closed controls: **`2/2 PASS`** (`R5_AX_01_PROPEXT_INJECTION` -> `ERR_NONEMPTY_AXIOMS`, `R5_AX_02_OMITTED_THEOREM` -> `ERR_MISSING_PRINT_AXIOMS`; `payload_sha256: 973de7f69bd5576da2302a12b4fe908fdf951506b8b5867e5021d89969007d0c`).
  - `verify_lean_axioms.py --no-leanchecker` 3-mode determinism (`-I -B`, `-I -O -B`, `-I -B -W error`): `3/3` bit-exact SHA-256 `01bc7e9030bfa761f47c1e68870f841013477d31d63bc34d60ce36556ff54e9b`.

---

## 4. Python Stage-1 Exact-`Q` & Cross-Language Golden Parity (`7/7` Bit-Exact)

- **`5x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `verify_packed24_ternary.py --selftest`:**
  - **`7/7` bit-exact stdout SHA-256:** `c4ffe72614b6812390a65831f909e512e5e7a7c58cc1a7b0a6b40068307ada71` (`payload_sha256: e959849f631190ca7fbc81e48afe4fc4c4160667fb50fdcf7b9f52a6e47338f2`, `0` stderr).
  - Self-AST purity: `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s, `ast_imports_allowlisted: true`, `0` float format specs.
  - `9/9` `R5` negative controls (`R5_01..R5_09`) PASS with exact machine-readable error codes.
- **Cross-Language C11 <-> Python Golden Parity (`P1-5`):**
  - `7` deterministic edge shapes `(16,640), (13,163), (11,129), (9,7), (1,1), (0,5), (5,0)` (`N % 5 != 0`, `N % 128 != 0`, `x[0] = -128`, `x[1] = 127`, `rows=0`, `cols=0`) + `13/13` sentinel rejections `243..255`.
  - **Python `--dump-golden` == C11 Scalar `ASan+UBSan` `--dump-golden` == C11 AVX2 `ASan+UBSan` `--dump-golden`**: **100% bit-for-bit identical** (`golden_parity_sha256: c0afe5277ce2400fda190b880c0ead644ae035a1be954e8ac07bf24b6f6ab616`).

---

## 5. C11 `ASan+UBSan` & Fair Mutually-Aligned Benchmark (`4096 / 5120 / 6400 / 11008`)

- **Sanitizer Gates (`ELF=0` Enforced via `/tmp` + `EXIT` Trap):**
  - `gcc -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (`avx2_compiled=0`, `--quick`): **`PASS`** (`0` warnings, `0` stderr, `243` bijection, `243` reciprocal, `13` sentinels, `15` seeds, `7` golden cases, `6/6` R5 controls).
  - `gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (`avx2_compiled=1`, `--quick`): **`PASS`** (`0` warnings, `0` stderr, bit-exact golden parity).
- **Honest Fair-Aligned Single-Core Measurements (GCC `16.2.1` on i9-11900H, `24 MiB` L3):**

| Regime | Shape (`rows x cols`) | `640`-Aligned | `Packed24` MiB | `2-bit` MiB | Exact Byte Reduction | AVX2 `Packed24` vs `2-bit` (`-O3 -march=native`) | Matched Scalar LUT `Packed24` vs `2-bit` (`-O3`) |
| :--- | :--- | :---: | ---: | ---: | ---: | ---: | ---: |
| `L3_resident` | `4096 x 4096` (`q_proj`) | No (`rem160=96`) | `3.203` | `4.000` | **`-19.922%`** | `0.541` vs `0.337 ms` (`0.6235x`) | `2.075` vs `2.724 ms` (`1.3131x`) |
| `L3_resident` | `4096 x 5120` | **Yes (`8*640`)** | **`4.000`** | **`5.000`** | **`-20.000%` (`4:5`)** | `0.541` vs `0.435 ms` (`0.8048x`) | `2.861` vs `3.015 ms` (`1.0539x`) |
| `L3_resident` | `4096 x 6400` | **Yes (`10*640`)** | **`5.000`** | **`6.250`** | **`-20.000%` (`4:5`)** | `0.619` vs `0.548 ms` (`0.8858x`) | `3.499` vs `4.008 ms` (`1.1455x`) |
| `L3_resident` | `4096 x 11008` (`down_proj`) | No (`rem160=128`) | `8.602` | `10.750` | **`-19.985%`** | `1.266` vs `1.146 ms` (`0.9051x`) | `7.115` vs `13.302 ms` (`1.8696x`) |
| `DRAM_streaming` | `32768 x 4096` (`q_proj`) | No (`rem160=96`) | `25.625` | `32.000` | **`-19.922%`** | `5.522` vs `4.002 ms` (`0.7248x`) | `31.946` vs `51.783 ms` (`1.6209x`) |
| `DRAM_streaming` | `32768 x 5120` | **Yes (`8*640`)** | **`32.000`** | **`40.000`** | **`-20.000%` (`4:5`)** | `5.044` vs `5.065 ms` (`1.0040x`) | `38.848` vs `35.529 ms` (`0.9146x`) |
| `DRAM_streaming` | `32768 x 6400` | **Yes (`10*640`)** | **`40.000`** | **`50.000`** | **`-20.000%` (`4:5`)** | `7.420` vs `6.336 ms` (`0.8539x`) | `31.976` vs `48.591 ms` (`1.5196x`) |
| `DRAM_streaming` | `16384 x 11008` (`gate_proj`) | No (`rem160=128`) | `34.406` | `43.000` | **`-19.985%`** | `7.198` vs `7.038 ms` (`0.9778x`) | `21.533` vs `30.780 ms` (`1.4295x`) |

- **Honest Regime Interpretation (Law 4):**
  - **Weight Memory & DRAM Traffic:** `Packed24` unconditionally delivers **exact `-20.000%` (`4:5`) weight-byte & DRAM-traffic reduction** on every `lcm(160,128)=640`-aligned width (`5120`, `6400`) and `-19.922%..-19.985%` on real LLM widths (`4096`, `11008`).
  - **Single-Core AVX2 L3 vs DRAM:** In L3-resident compute-bound execution, Radix-9 `vpmulhuw` + `vpshufb` decode carries more ALU instructions than shift-and-mask 2-bit unpack (`0.80x..0.89x` on `640`-aligned `5120`/`6400`, `0.62x`/`0.91x` on unaligned `4096`/`11008` due to scalar tail). In single-core DRAM streaming (`> 24 MiB` L3), single-thread memory traffic (`~6-8 GB/s`) still does not saturate dual-channel DDR4 (`~40-50 GB/s`), placing `Packed24` AVX2 at **near-parity (`0.85x..1.00x` on `640`-aligned `5120`/`6400`, `0.98x` on `11008`, `0.72x` on `4096`)**. Realizing the full `1.25x` (`5/4`) wall-clock throughput uplift from `-20.0%` DRAM traffic requires multi-core / bandwidth-saturated inference decode.
  - **Matched Portable Scalar LUT (`-O3`, `avx2_compiled=0`):** Comparing identical 4-row L1-tiled activation-LUT implementations, `Packed24` 5-trit/byte LUT achieves **`1.05x..1.87x`** in L3 (centering around the theoretical `5/4 = 1.25x` lookup reduction; the single `0.91x` dip on `32768 x 5120` reflects exact `1024`-byte power-of-2 row-stride L1 set aliasing across 4 simultaneous row pointers, mirrored in reverse on `4096` where `2-bit` has `1024`-byte stride).

---

## 6. `aletheia audit-check` Single-Path & Directory Verification

- **Staged Suite (`$HOME/Projects/expedition/scratch/soko_packed24_transfer`):** `PASS` (`files_scanned: 9`, `py_files_scanned: 2`, `lean_files_checked: 3`, `lean_findings_count: 0`, `lean_notices_count: 0`, `safety_findings_count: 0`, `r4_scripts_passed: 1/1`, `leak_count: 0`, `bare_assert_count: 0`, `pycache_count: 0`, `crlf_count: 0`, `ELF=0`, `DOT_LAKE=0`).
- **Single-Path `--safety-scan`:** Verified `PASS` on all `9` staged files AND this closure receipt (`$HOME/Projects/expedition/scratch/SOKO_PACKED24_R2_CLOSURE_RECEIPT.md`).
