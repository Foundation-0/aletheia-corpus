# Blinded Tier-P1 R1 Audit — `ahrazzle/soko` `Packed24` + Flow-Cut Lean `4.36.0` & C11 Transfer

- **Audit ID:** `AUDIT-SOKO-PACKED24-R1`
- **Date (UTC):** `2026-12-05T17:46Z`
- **Auditor:** `council-soko-pack-r1` (`SOP-11` / `H4` STRICT Zero-Claude, Pareto Tier-P1, `$0.00` CPU-only, targets strictly read-only)
- **Verdict:** **`REVISE_STAGE1`** (**`P0: 1 | P1: 5 | P2: 9`** — **Lean `4.36.0` pure-`Init` kernel (`153/153` theorems literal `[]`, `3/3` `leanchecker --fresh RC=0`), C11 `ASan+UBSan` (`0` UB/OOB/overflow, `x = -128` clean, `13/13` sentinel rejection across all paths, `15/15` seeds), and Python `5x -I` exact-`Q` (`243/243` bijection, `15/15` GEMV & flow-cut graphs, `8/8` `R5` controls) are verified sound and memory-safe; however, promotion to `Foundation-0/aletheia-frontier-specs`, `ahrazzle/soko`, or `Moissanite-Labs/sili-vertical` is held pending targeted R2 fixes for `1` `P0` tautological Python conservation loop (`verify_packed24_ternary.py:733-748`) and `5` `P1`s: (`P1-1`) `packed24_lut.c:1026-1037` hardcodes `cols = 4160` (`4160 % 160 == 0` vs `4160 % 128 == 64` scalar tail in AVX2 2-bit), inflating the `+13.7%` DRAM speedup (`0.79x..1.03x` on matched `640`-aligned `4480/5120/6400` and LLM `4096/11008` widths); (`P1-2`) `T_A11` models a functional `unpack5` wrapper over `List Block5Input` (`Int`) rather than an extensional 243-LUT, tail-padded slice GEMV, or C `int16`/`int32`/reciprocal-multiplier bridge; (`P1-3`) `BedrockConserved` is never defined in Lean (`T_B4` is an abstract `Phi`/`collar` schema); (`P1-4`) `VerifyAxioms.lean` `#print axioms` exits `RC=0` even when `propext` is present; (`P1-5`) unasserted Python min-cut/separation counts, literal Lawler `orig_cost = 0`, unasserted C speedup gate, and absent C↔Python golden vector parity.**)
- **Audited Targets (`$0.00`, Untouched Read-Only, `ELF=0`, `PYCACHE=0`, `NO_DOT_LAKE`):**
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/lean-toolchain` (`1` line, `sha256:582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/lakefile.toml` (`12` lines, `sha256:f01694313440de4a98b343f3e79e871c3a479c15adef1e35ebead143fdc31cc6`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/lake-manifest.json` (`6` lines, `sha256:99cea347b19d447010f97512cc72799a9837f7b86ed4e15c1abf14cb59ac1d25`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/Packed24Ternary.lean` (`836` lines, `sha256:8c3232fa7f347f1a92bce6a64c24a66e68a463f887332e487bf71323464a7d6c`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/FlowCutConservation.lean` (`1,574` lines, `sha256:4aa0c097344fc4c16c10247bb87f05947f4a2814de3330c7921f00f3fa267457`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/lean4/VerifyAxioms.lean` (`159` lines, `sha256:b70aea59e63a3b148e1059476f37a610edb1adc0601090fe71af9b59f74e2bb3`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/verify_packed24_ternary.py` (`904` lines, `sha256:fffe6f937d4c750b40c6bc24c993767e9194be23c3f890ac116aad869462d9f3`)
  - `$HOME/Projects/expedition/scratch/soko_packed24_transfer/packed24_lut.c` (`1,075` lines, `sha256:268cedb63095788546bbca9021563a9fa190edc8abda9fe396071d5c4afbb380`)
  - Companion receipt verified RO: `$HOME/Projects/expedition/scratch/SOKO_PACKED24_TRANSFER_RECEIPT.md` (`70` lines, `sha256:4bc85758a18bce00f570741bbe51130977ce02121558ee886602683576e6662d`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/soko_pack_r1_audit/` (`9` files `0444`, dirs `0555`: `8` target files + blinded `CLAIMS_SUMMARY.md` `sha256:20169637...`, zero model/vendor/CLI/host-path/tracking tokens in prompt `2ad92da7...`), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Lean `4.36.0` Build (`0` deps)** | Temp-dir copy `/tmp/soko_lean_*`: `lake build` (`leanprover/lean4:v4.36.0`, `"packages": []`) | **`Build completed successfully (10 jobs)`**, `0` warnings, `RC=0` |
| **Lean Axiom Purity (`153/153`)** | `lake env lean VerifyAxioms.lean` + automated declaration vs `#print axioms` diff | **`153/153` theorems (`65` + `88`, all `18` headline `T_A1..11`, `T_B1..7`) print literal `does not depend on any axioms`**; `0` skipped, `0` extra, `0` banned tokens in code |
| **Lean Kernel Replay** | `lake env leanchecker --fresh` on `Packed24Ternary`, `FlowCutConservation`, `VerifyAxioms` | **`3/3` `RC=0`** |
| **Static Lean Audit** | Temp-dir copy: `python3 -B -m aletheia audit-check ... --lean-audit --allow-project-import Packed24Ternary --allow-project-import FlowCutConservation --safety-scan` | **`PASS`** (`files_scanned: 6`, `lean_files_checked: 3`, `lean_findings_count: 0`, `lean_notices_count: 0`, `safety_findings_count: 0`) |
| **Exact-`Q` Python `5x -I`** | `3x python3 -I -B`, `1x python3 -I -O -B`, `1x python3 -I -B -W error` on `verify_packed24_ternary.py --selftest` | **`5/5` bit-exact** stdout `sha256:233ebd1bc0b033aae9e8767beb9d47a430580cb171224082dfbf099f6f75f44c`, `payload_sha256:63e6d9e0d2578c1abca9dceb68ac1a5b72f238f3c9efef33acb7309d942208ef`, `exact_q_outputs_sha256:292f15b0...`, `0` stderr, `243/243` bijection, `13/13` sentinels, `1,025` lengths, `15/15` GEMV (`351` rows, `21,647` MACs), `15/15` flow networks (`max_flow` in `2..8`, `960` cuts, `20` min-cuts, `5` strict PQ separations), `8/8` `R5` |
| **C11 Scalar `ASan+UBSan`** | Temp-dir `/tmp/soko_c_*`: `gcc -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all packed24_lut.c` (`--quick`), binary deleted | **`PASS`** (`RC=0`, `0` warnings, `0` stderr, `avx2_compiled: 0`, `243` codes, `13` sentinels, `15` seeds incl. `x = -128`; `ELF=0`) |
| **C11 AVX2 `ASan+UBSan` + Edge Suite** | Temp-dir `/tmp/soko_c_*`: `gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (`--quick` + custom edge test `cols in {0..6,31..33,127..129,159..161,319..321}`, `x=-128` everywhere, last-row `full_sb` sentinel), binaries deleted | **`PASS`** (`RC=0`, `0` warnings, `0` stderr, `EDGE_CASES_ALL_OK`; `ELF=0`) |
| **C11 `-O3` Multi-Width Fairness Probe** | Temp-dir `-O3 -march=native` (`15` iters) on `32768 x {4096,4160,4480,5120,6400}` & `16384 x 11008`, `-fopt-info-vec`, `iters=1 vs 30` hoist check, 4-row AVX2 2-bit ablation, binary deleted | **`cols=4160`: `1.2756x`** (`3.924 ms` vs `5.006 ms`); **`4096`: `0.7894x`** (`4.970` vs `3.923 ms`); **`4480`: `0.9709x`**; **`5120`: `0.9455x`**; **`6400`: `1.0328x`**; **`11008`: `0.9043x`** -> **CONFIRMS `P1-1`**; GCC vectorizes `:251` (`32`-byte vectors) & keeps calls inside loops -> **REFUTES `hermes` `P1-5`, `P1-6`, `P1-7`** |
| **Single-Path `audit-check --safety-scan`** | `python3 -B -m aletheia audit-check <PATH> --safety-scan --include-host-hygiene` on all `8` staged files + receipt + critiques + report + `AUDIT_LOG.md` tail | **All `PASS`** (`safety=0`, `leaks=0`, `paths=0`, `bare_asserts=0`, `crlf=0`, `pycache=0`) |

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `216.8s`, `rc=0`, `21,080 B` / `183L`, `homing=UNCERTAIN p_fail=0.31 score=+0.38` | **`REVISE_STAGE1`** (`P0: 2 \| P1: 9 \| P2: 12`) | **Upheld `P0-2` -> `P0-1`** (Python conservation tautology); **downgraded `P0-1` -> `P1-2`** (`T_A11` sound on `Int`, merged with `P1-2` C bridge); **upheld `P1-1` -> `P1-3`** (`BedrockConserved` undefined); **consolidated `P1-3/4/8/9` -> `P1-5`**; **merged `P2-1..12` into `P2-1..8`**; **REFUTED `P1-5`, `P1-6`, `P1-7` via live GCC `-fopt-info` & ablations**. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file --max-turns 48`, `route=PASS h4=PASS`), `172.1s`, `rc=0`, `3` turns, `10` RO `read_file` / `0` bash/write, `256,885 B` JSON, `homing=CONVERGING p_fail=0.12 score=+0.77` | **`REVISE_STAGE1`** (`P0: 0 \| P1: 1 \| P2: 4`) | **Upheld `P1-1` -> `P1-4`** (confirmed live: `VerifyAxioms.lean` exits `RC=0` even when `propext` is injected); **confirmed all `4` `P2`s** (`P2-1..5`); missed `verify_packed24_ternary.py:733-748` conservation tautology, `BedrockConserved` abstraction gap, and `cols=4160` benchmark asymmetry. |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14` + GCC `16.2` | `lake build` + `VerifyAxioms` + `3x leanchecker --fresh` + `5x -I` + `ASan+UBSan` + multi-width `-O3` + `-fopt-info-vec` + `audit-check` (`SNAP_GONE=1`) | **`REVISE_STAGE1`** (`P0: 1 \| P1: 5 \| P2: 9`) | **Confirmed `153/153 []` Lean soundness, `0` UB/OOB/sentinel bypasses, and exact `Packed24` `-20.0%` footprint; discovered `P1-1` (`cols=4160` alignment artifact) and refuted `3` false-positive `hermes` compiler claims.** |

Full verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SOKO_PACKED24_R1_CRITIQUES.md`.

---

## 3. Consolidated Findings (`P0: 1 | P1: 5 | P2: 9`)

### `P0` — Critical Blocking Defect (`1`)

1. **`P0-1` (Panel A `P0-2`, Confirmed on Host) — Python "2-sided collar state conservation" check is an unfalsifiable 1D descending-integer loop (`verify_packed24_ternary.py:733-748`)**
   - **Evidence:** Lines `:733-748` state `"# Conservation invariant unreachability check on complete reachable component of 2-sided collar state"`, initialize `init_phi = 9`, pop `cur_p`, add `delta in (0, -1, -2)`, and assert `visited_max_phi <= init_phi and 10 not in seen_phi` (`"conservation_max_reachable_phi": 9`).
   - **Mechanism & Impact:** Starting at `9` and adding only `<= 0` deltas guarantees `nxt_p <= 9` and `10 not in seen_phi` as a syntactic tautology for any code without modeling states, transitions `Step`, `kIn`, or `collar`. It cannot fail and gives false empirical coverage for `T_B3`/`T_B4`.
   - **Minimal R2 Fix:** Replace `:733-748` with an explicit finite-state transition system `(State, Step, Phi, kIn, collar)` implementing actual token-conserving/consuming board steps (e.g. a small 2-sided collar puzzle/gadget with reachable `kIn + collar <= M` states and unreachable `kIn + collar > M` targets, plus an `R5` negative control where an illegal `+1` token leak violates conservation and triggers `ERR_CONSERVATION_BREACH`).

---

### `P1` — Material Gaps, Benchmark Asymmetry & Overstated Claims (`5`)

1. **`P1-1` (Host Discovery — `packed24_lut.c:1026-1037`, `SOKO_PACKED24_TRANSFER_RECEIPT.md:62-64`) — Hardcoded `cols = 4160` benchmark width exploits `4160 % 160 == 0` vs `4160 % 128 == 64` scalar tail in AVX2 2-bit; `Packed24` AVX2 fails `>= 1.05x` DRAM gate on all `640`-aligned & LLM widths (`0.79x..1.03x`), and scalar 2-bit lacks symmetric 4-trit LUT**
   - **Live Host Evidence (`gcc -std=c11 -O3 -march=native`, `15` iters):**
     - `32768 x 4160` (`p24_rem160=0`, `2bit_rem128=64` -> `16` scalar bytes = `64` scalar ops/row = `2.10M` scalar iters/call): 2-bit `5.006 ms` (`27.2 GMAC/s`) vs `Packed24` AVX2 `3.924 ms` (`34.7 GMAC/s`) -> **`1.2756x`** (receipt reported `1.137x`, `3.878 vs 4.407 ms`).
     - `32768 x 4480` (`BOTH rem == 0`, `7 * lcm(160, 128)`): 2-bit `4.128 ms` (`35.6 GMAC/s`) vs `Packed24` AVX2 `4.252 ms` (`34.5 GMAC/s`) -> **`0.9709x` (FAIL `< 1.05x`)**.
     - `32768 x 5120` (`BOTH rem == 0`): 2-bit `4.555 ms` vs `Packed24` AVX2 `4.817 ms` -> **`0.9455x` (FAIL `< 1.05x`)**.
     - `32768 x 6400` (`BOTH rem == 0`): 2-bit `6.324 ms` vs `Packed24` AVX2 `6.123 ms` -> **`1.0328x` (FAIL `< 1.05x`)**.
     - `32768 x 4096` (`q_proj`, `p24_rem160=96, 2bit_rem128=0`): 2-bit `3.923 ms` vs `Packed24` AVX2 `4.970 ms` -> **`0.7894x` (-21.1% slower)**.
     - `16384 x 11008` (`gate_proj`, `p24_rem160=128, 2bit_rem128=0`): 2-bit `5.274 ms` vs `Packed24` AVX2 `5.832 ms` -> **`0.9043x` (-9.6% slower)**.
   - **Scalar Asymmetry Note:** In portable scalar (`avx2_compiled = 0`), `gemv_packed24_lut_tiled_i8` (`:400-524`) precomputes a 243-entry `int16_t` activation-LUT and unrolls `4` rows in L1 tiles, whereas `gemv_twobit_baseline_i8` (`:344-357`) unpacks `1` row at a time via stride-32 gathers and a branch per trit (no 256-entry 4-trit LUT; at matched LUT design the lookup advantage is `5/4 = 1.25x` rather than `2.22x`..`4.67x`).
   - **Minimal R2 Fix:** Benchmark across matched `lcm(160, 128) = 640`-aligned widths (`4480`, `5120`, `6400`) and real LLM widths (`4096`, `11008`), add an AVX2 tail handler (or vectorize 2-bit at 128-trit boundaries cleanly), add a matched 4-trit LUT scalar 2-bit control, and state honestly that single-core `Packed24` AVX2 delivers exact `-20.0%` memory footprint and near-parity single-core speed while multi-core / memory-bandwidth-saturated regimes are needed to realize the full `-20%` DRAM bandwidth gain.

2. **`P1-2` (Panel A `P0-1` Downgraded + `P1-2` Merged — `Packed24Ternary.lean:785-835`, `packed24_lut.c:431,637,741-759`, `SOKO_PACKED24_TRANSFER_RECEIPT.md:37`) — `T_A11` formalizes a functional `unpack5` wrapper over `List Block5Input` (`Int`) without an extensional 243-LUT, tail-padded `N % 5 != 0` slice GEMV, or C `int16`/`int32`/reciprocal-multiplier bridge**
   - **Adjudication Note:** `hermes P0-1` called `T_A11` a vacuous tautology; we **downgrade to `P1`** because `lutDot5` genuinely depends on `T_A1_unpack5_pack5` (`Fin 243` round-trip) and is mathematically true (`0` unsoundness). However, `T_A11` does NOT formalize: (a) a concrete 243-entry table (`Array`/`List`) indexed by byte/code, (b) arbitrary-`N` (`N % 5 != 0`) zero-padded slice GEMV equivalence, or (c) bounded machine-integer non-overflow (`|naiveDot5| <= 640` fitting `int16_t`, row `int32_t` bound) and C's `21846/7282/2428/810` fixed-point division identity.
   - **Minimal R2 Fix:** Either formalize an explicit `List`/`Array` 243-entry table + padded tail-slice GEMV + `|naiveDot5| <= 5 * B` bound in Lean, or tighten `T_A11` prose/receipt to "functional `Fin 243` block codec dot-product equivalence over `Int`".

3. **`P1-3` (Panel A `P1-1`, Confirmed on Host — `FlowCutConservation.lean:14,1139,1192-1223`, `SOKO_PACKED24_TRANSFER_RECEIPT.md:40`) — `BedrockConserved` is never defined in Lean; `T_B4` is an abstract `Phi`/`collar` inequality schema**
   - **Evidence:** `BedrockConserved` / `BedrockConservedSwitch3x3_15PDB` appears exclusively in comments (`:14, 1139, 1193`). `T_B4` quantifies universally over arbitrary `State`, `Step`, `Phi`, `kIn`, `inc0..blk2` and assumes `hpart : kIn s + collar s <= Phi s` as an input hypothesis without formalizing Sokoban switch/box geometry or move semantics.
   - **Minimal R2 Fix:** Either define a minimal abstract `BedrockCollarState` record with concrete push/switch transition step rules proving `hpart` and `Phi` monotonicity from step semantics, or reword docstrings/receipt to "abstract 2-sided collar & pre-funded deficit conservation schemas motivating `BedrockConserved`".

4. **`P1-4` (Panel B `P1-1`, Reproduced Live on Host — `lean4/VerifyAxioms.lean:5-159`) — `#print axioms` is diagnostic-only and exits `RC=0` even when `propext` is present**
   - **Live Host Repro:** Injecting `theorem dummy_uses_propext` (using `propext`) into a temp copy of `Packed24Ternary.lean` and appending `#print axioms` to `VerifyAxioms.lean` still exited **`LAKE_BUILD_RC=0`** and **`LEAN_ENV_RC=0`**, printing `'Packed24Ternary.dummy_uses_propext' depends on axioms: [propext]`.
   - **Minimal R2 Fix:** Add `#guard_msgs` or an elaborator assertion (`collectAxioms` must be `[]`) in `VerifyAxioms.lean` (or a CI wrapper failing on any `depends on axioms:` line).

5. **`P1-5` (Panel A `P1-3`, `P1-4`, `P1-8`, `P1-9` Consolidated — `verify_packed24_ternary.py:688-731`, `packed24_lut.c:1046-1052`) — Unasserted Python min-cut/separation counts, literal Lawler `orig_cost = 0`, unasserted C speedup/counter output, and zero C↔Python golden vector parity**
   - **Evidence:** (a) `verify_packed24_ternary.py:688-710,750-757` counts `min_cuts_enumerated` and `strict_pq_expansions` without asserting `>= 1` (`0` separations still emits `"status":"PASS"`), and `:714` sets `orig_cost = 0` literally instead of evaluating the shared-predicate cut cost function on `S = {s, u1, v1}`; (b) `packed24_lut.c:1048-1052` hardcodes `"status":"PASS"` and literal `243/13/15` counters without checking `>= 1.05x`; (c) Python (`SEEDS_15`, `Fraction`, shapes `(32,65)..(17,53)`) and C11 (`s+1` XOR seed, `int8_t`, shapes `(64,320)..(32,481)`) share zero golden input/output vectors across languages.
   - **Minimal R2 Fix:** Assert `min_cuts_enumerated >= 15` and `strict_pq_expansions >= 1`, compute `orig_cost` via `shared_pred_cut_cost(S, ...)` in Python, emit real loop counters + programmatic ratio check in C, and verify at least 1 deterministic integer golden matrix/vector parity check between Python and C11.

---

### `P2` — Non-Blocking Hygiene, Coverage & Precision Notes (`9`)

1. **`P2-1` (`verify_packed24_ternary.py:795-797`, Panel A+B):** Comment says `"perturbation on code 173"`, while `pack5_trits(1, -1, 0, 1, 1)` evaluates to `227` (`target_code = p_rows[0][0]` mutates the actual packed code cleanly). Fix comment to `code 227`.
2. **`P2-2` (`verify_packed24_ternary.py:486-508`, Panel A+B):** `verify_self_ast_purity` omits an import allowlist, `ast.Attribute` calls (`math.pow`, `builtins.float`), `eval`/`exec`/`__import__`, and float format-spec checks (file itself imports only deterministic stdlib modules and is AST-clean).
3. **`P2-3` (`verify_packed24_ternary.py:638-650,779-870`, `packed24_lut.c:826-874`, Panel A):** `run_gemv_exact_q_suite` lacks `require_ok(aligned_p24_bytes > 0)` (vacuous `5*0 == 4*0` if `shapes` changed); `R5_01`/`R5_05` exercise `gemv_packed24_weight_lut_exact_q` only (leaving `gemv_packed24_act_lut_exact_q` `:352-364` guards unexercised by `R5`); C11 omits `rows=0`/`cols=0` self-tests (verified passing on host) and omits `R5` negative controls for 2-bit reserved code `3` (`d == 3u`) and 2-bit nonzero tail pad (`-3`).
4. **`P2-4` (`packed24_lut.c:582,683,696` vs `:463`, Panel A+B):** AVX2 kernels defer `v_bad` sentinel checks until after all rows finish, overwriting `y_out` before returning `-1`, and return `-3` early at row 0 tail if both full-block sentinel (`-1`) and tail-pad (`-3`) defects coexist. Document `y_out` indeterminate on `rc != 0` or test `v_bad` per row before tail checks.
5. **`P2-5` (`packed24_lut.c:256,384,468,637`, Panel B):** `int32_t` accumulators are overflow-free at audited/LLM widths (`cols <= 16,777,215` at `|x| <= 128`), but overflow signed `int32_t` (C11 UB) for `cols >= 2^24`; document/enforce the `cols` bound.
6. **`P2-6` (`packed24_lut.c:53-59,959-980,1026-1034`, `SOKO_PACKED24_TRANSFER_RECEIPT.md:63-64`, Panel A):** Receipt & C comments label decimal MB (`3.41 MB`, `4.26 MB`, `11.93 MB`, `27.26 MB`, `34.08 MB`) as `"MiB"` (`3,407,872 B = 3.25 MiB`, `27,262,976 B = 26.00 MiB`, `34,078,720 B = 32.50 MiB`); `monotonic_ns` silently returns `0` on `clock_gettime` failure; `run_benchmark` lacks `iters > 0` guard.
7. **`P2-7` (`verify_packed24_ternary.py:257-367`, Panel A):** Both LUT GEMV paths share `dec_lut` (`build_activation_lut243_exact_q` also relies on `gemv_naive_exact_q` for `require_strict_frac(x[j])`). Document `dec_lut` sharing and validate `x_vec` inside `build_activation_lut243_exact_q`.
8. **`P2-8` (`FlowCutConservation.lean:400-401,609,1116,1428-1430`, Panel A):** `netFlowVal` uses truncated `Nat` subtraction (`outFlow - inFlow`, collapsing to `0` if `inFlow > outFlow`, though `T_B1`/`T_B2` also prove untruncated `outFlow <= inFlow + cutCap` and `outFlow = inFlow + cutCap`), and `T_B6`'s uniqueness clause (`:1428-1430`) characterizes the unique source-maximal min-cut (`∀ C, C ⊆ S'`). Clarify phrasing in docstrings.
9. **`P2-9` (`SOKO_PACKED24_TRANSFER_RECEIPT.md:62`, Host Check):** Portable scalar `4096x4160` timing in receipt (`8.49 ms` vs `18.87 ms`, `2.22x`) matches host `-O3 -fsanitize=address,undefined` scale (`8.63 ms` vs `21.73 ms`, `2.52x`) rather than plain `-O3` (`2.07 ms` vs `9.69 ms`, `4.67x`); state exact compiler flags next to scalar benchmark timings.

---

## 4. Refuted External Reviewer Claims & Verified Strengths

- **Refuted Panel A (`hermes`) Claims (`3` refuted on host):**
  1. *`hermes P1-5` ("`gemv_naive_ref_i8` cannot be auto-vectorized because of `return -2`"):* GCC `16.2.1` `-O3 -march=native -fopt-info-vec-optimized` reports `packed24_lut.c:251:30: optimized: loop vectorized using 32 byte vectors and unroll factor 128` (`naive_ns` drops `31.7 ms -> 1.25 ms` with `-march=native`); hoisting validation adds only `1.29x` (`13.37 -> 10.33 ms` on `32768x4480`).
  2. *`hermes P1-6` ("AVX2 2-bit is 1-row while AVX2 Packed24 is 4-row"):* `hermes` conflated scalar `gemv_packed24_lut_tiled_i8` (4-row L1-tiled LUT) with `gemv_packed24_avx2_i8` (which IS 1-row, matching AVX2 `gemv_twobit_baseline_i8`). Live 4-row-blocked AVX2 2-bit ablation on `32768x4480` ran slower (`5.85 ms` vs `4.16 ms`) due to YMM register spilling.
  3. *`hermes P1-7` ("Timing loops are hoist-friendly / DCE'd"):* GCC `-fopt-info` confirms all 4 kernel calls stay inside `for (it < iters)` (`clobbers memory`), and live host timing on `4096x4480` scales linearly across `iters=1` (`0.586 ms/iter`) vs `iters=30` (`0.447 ms/iter`).
- **Verified Engineering & Mathematical Strengths (`0` UB, `0` Lean Axioms):**
  - Pure-`Init` Lean `4.36.0` development (`0` deps, `153/153` theorems literally `[]` axioms, `3/3` `leanchecker --fresh RC=0`): full `Fin 243` `pack5`/`unpack5` bijection (`T_A1..T_A3`), `13/256` sentinel disjointness (`T_A4..T_A7`), exact `-20%` (`4:5`) byte dominance & `<= 4` padding for all `n : Nat` (`T_A8..T_A10`), parametric integer weak/strong flow-cut duality via constructive `n`-step reachability closure (`T_B1..T_B2`), parametric potential unreachability (`T_B3`), cut submodularity & min-cut lattice closure (`T_B5`), constructive Picard–Queyranne `sink_minimal` cut extremality (`T_B6`), and 4-placement Lawler obstruction (`T_B7`).
  - Exact `int8_t` `-128` safety (`v < 0 ? -v : v` in `int`, `vpmaddubsw` pair sum `<= 256`, five-way `int16_t <= 1280`), unaligned-safe `loadu` bounds, exact reciprocal multipliers `21846/7282/2428/810 >> 16`, uniform fail-closed `-1` sentinel & `-3` tail-pad rejection, and exact `-20.0%` footprint reduction verified across all dimensions.

---

## 5. Next Action (Focused R2 Hotfix -> Fast Delta Re-Audit)

1. Fix **`P0-1`** in `verify_packed24_ternary.py:733-748` (real finite-state `(State, Step, Phi, kIn, collar)` conservation & violation control) and **`P1-5`** (assert `min_cuts_enumerated`, `strict_pq_expansions`, computed Lawler `orig_cost`, C ratio/counters, and C↔Python golden vector parity).
2. Fix **`P1-1`** in `packed24_lut.c` & receipt (benchmark matched `lcm(160,128) = 640`-aligned `4480/5120/6400` + real LLM `4096/11008`, symmetric 4-trit LUT scalar baseline, honest single-core vs multi-core/DRAM framing).
3. Fix **`P1-2..4`** in `lean4/` & receipt (extensional 243-LUT / tail-padded GEMV / `Int` overflow bound or exact scope wording in `T_A11` & `T_B4` `BedrockConserved`; `#guard_msgs` or fail-closed axiom check in `VerifyAxioms.lean`), plus quick `P2-1..9` cleanup.
4. Re-run `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`, `5x -I`, temp-dir `ASan+UBSan`, `audit-check --safety-scan --lean-audit`, and fast blinded R2 delta audit prior to promotion.
