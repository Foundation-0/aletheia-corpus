# Cross-Architecture External Audit Report — `AUDIT-SILIKERNELS-H19D-EXT` (`Moissanite-Labs/silikernels` `H19d` `@ 65e6b70add63`)

- **Audit ID / Queue Item:** `AUDIT-SILIKERNELS-H19D-EXT` (`#3792`, `#3793`)
- **Repository / Commit:** `Moissanite-Labs/silikernels` (`isPrivate == false`), branch `feat/sm86-smem-canary-and-folded-fwht-head` @ `65e6b70add63a0ee63a7f0ba2b79d278011ba9b6` (`9` staged files)
- **Timestamp (UTC):** `2026-11-26T13:53:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --strict-mcp-config --tools "" --permission-mode plan`) on Slice 2 (`test_smem_canary_folded_fwht_r5.py`, `receipts/smem_canary_folded_fwht_ptxas_receipt.json`, `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu`) -> **`NEEDS-FIX`** *(note: Slice 1 timed out at `180s` `RC=124`, superseded cleanly by Grok on Slice 1 + dual Grok/DeepSeek on Slice 3)*
  2. `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --max-turns 2 --always-approve --no-memory --no-subagents --disable-web-search`) on Slice 1 (`verify_smem_canary_folded_fwht.py`, `README`, workflow, `.mk`) **AND** Slice 3 (`receipts/smem_canary_folded_fwht_results.json`, `holosphere_smem_canary_folded_fwht_bench.cu`) -> **`NEEDS-FIX`**
  3. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017 --disabled-tools bash,write_file,edit,read_file --max-turns 1 --time-limit 225`) on Slice 3 (`results.json` + `bench.cu`) -> **`NEEDS-FIX`** *(independently caught `bench.cu` instrumentation/saturation nuances; rejected erroneous `0x0001FFFF` false-bug claim because escalation `ded_sat=1` is intentional fail-closed design at `sm86.cu:200`)*
  4. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_silikernels_h19d`):**
     - Verified `HEAD == 65e6b70add63a0ee63a7f0ba2b79d278011ba9b6` and all `9/9` file SHA-256 digests (`#3792`),
     - Verified `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`: `f787964e387ac62158958428c33deb1a2563700a98440b425fb4fa951bb1f3b0` ×3), `test_smem_canary_folded_fwht_r5.py` (`5/5 OK` in `0.681s`), `aletheia mutate verify/verify_smem_canary_folded_fwht.py --work-root . --add-cwd` (`114/114 = 100.0%` KILLED, `0` survived, `truncated: False`), `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` (`passed: True`, `0` findings), and live `git merge-tree --write-tree` against `origin/main` (`488c6226...`, `RC=0`),
     - **Locally Verified Quantitative & Security Proofs:** Confirmed all `5/5` `mean_eval_bpb_q` and `4/4` `bpb_deltas.*_q` fields reproduce from seed `eval_bpb_q` values (`eq=True`, refuting Grok's hand-arithmetic claim on Slice 3), while reproducing `duplicate-key + RAPL`, `unbound bogus_external_sha256`, `has_forbidden_energy_claim("measured with RAPL") == False`, and `latency_speedup_q` / `fp16_quant_bpb_diff_q` rational approximation mismatches live!

---

## 1. Overall Verdict: **NEEDS-FIX** — Deterministic CUDA/SECDED math, `114/114` mutate, `3× -I`, and `origin/main` merge-tree pass cleanly, but 3 High + 2 Medium/Low verifier & receipt gaps block PASS

### Verified Passing Controls
- **Zero-Energy-Claim & Leak Hygiene:** `energy_power_status = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` across receipts; zero mJ/tok, W, RAPL, or NVML figures in the 9 slice files; zero `/home/` paths; zero bare `assert`; zero `@` handles.
- **Exact Math & Parameter Budgets:** `9,115,648` trunk params (`arm2b` `+1` / `2 B`, `arm3` `+512` / `1,024 B`, `arm4` `+131,073` / `262,146 B`), `300×8×512 = 1,228,800` tokens/seed, `64×512 = 32,768` eval bytes, `[16,11,4]` Extended Hamming SECDED positions (`{3,5,6,7,9,10,11,12,13,14,15}` + `1,2,4,8` + bit `0`), CTA-SMEM `__syncthreads` barrier placement, and all `mean_eval_bpb_q` / `bpb_deltas.*_q` / `arm3_beats_*` flags match exact `Fraction` arithmetic.
- **Updatability / Merge-Tree:** `origin/main`, `origin/smith/silikernels-readme-energy-rows`, `origin/docs/github-pages-site`, and `origin/feat/holosphere-v3-avx512-l3-cpu-engine` merge `CLEAN` (`RC=0`). Only 3 legacy feature branches (`origin/feat/su2-holonomy-scan-sm86`, `origin/feat/holosphere-s116-s117-v3-frontier-sm86`, `origin/feat/remaining-cuda-avx-rapl-kernels`) collide in `README.md`/`Makefile` (`PR #6` ref was not present locally in `publish/silikernels-h19d-smem-canary`).

### Actionable Findings Requiring Repair

1. **HIGH (`H1` — Live Reproduced) — Duplicate-key JSON bypass, unpinned raw JSON bytes, and unbound extra `*_sha256` keys (`verify_smem_canary_folded_fwht.py:5-6, 419, 485, 652-656`):**
   - Verifier docstring (`:5-6`) claims `"zero unbound external hashes; fails closed on any 1-byte tamper"`. However, `verify_on_disk` (`:653-654`) uses stock `json.loads` (last-wins) and `verify_ptxas_receipt`/`verify_results_receipt` hash only parsed canonicalized dicts (`canonical_sha256`).
   - **Reproduced Live:** Prepending a duplicate key `"energy_power_status": "45.2 W claimed via RAPL", ` (`+50` raw bytes) in `receipts/smem_canary_folded_fwht_results.json` returned **`PASS CONFIRMED`**; adding `"bogus_external_sha256": "0"*64`, reformatting JSON, and re-signing `result_sha256` also returned **`PASS CONFIRMED`**. (UTF-8 BOM is rejected by `json.loads` with `READ_OR_PARSE_ERROR`.)
   - **Fix:** Enforce a strict `object_pairs_hook` rejecting duplicate keys, pin exact allowed key sets (or verify every `*_sha256` resolves to a hashed on-disk file), bind raw vs canonical formatting bytes (e.g., canonical file check or explicit wording + raw SHA-256 test vectors), and add an independent SHA-256 KAT + duplicate-key/reordering/trailing-bytes tests in `test_05`.

2. **HIGH (`H2`) — Pure-$\mathbb{Q}$ AST guard in `test_01_zero_float_and_zero_div_ast_audit` (`verify/test_smem_canary_folded_fwht_r5.py:40-56`) misses `ast.Pow`, `ast.ImportFrom`, non-`math` float modules, complex constants, and lacks negative self-tests:**
   - Currently checks only `ast.Div`, `ast.Constant(float)`, `ast.Import` (`alias.name == "math"`), and `ast.Name` (`node.id == "float"`). It fails to catch `2 ** -1`, `from math import sqrt`, `import cmath/statistics/decimal/operator/numpy/importlib`, `builtins.float`, `getattr(..., "float")`, or `1j`, and is inline in `test_01` with zero negative self-tests proving the AST guard rejects bad code.
   - **Fix:** Move a strict `verify_pure_q_ast(src)` helper into `verify_smem_canary_folded_fwht.py` covering `ast.Div`, negative/non-constant `ast.Pow`, `ImportFrom`, forbidden modules/`__import__`, and complex literals, and add negative tests in `test_01`.

3. **HIGH (`H3` — Live Reproduced) — Uncontrolled energy/power guard omits `RAPL`, `NVML`, `nvidia-smi`, `tok/J`, and extra formatting/NFKC variants (`verify_smem_canary_folded_fwht.py:68-95, 203-218`):**
   - **Reproduced Live:** `has_forbidden_energy_claim("measured with RAPL") -> False`, `has_forbidden_energy_claim({"rapl": "ok"}) -> False`, `has_forbidden_energy_claim({"nvml": "ok"}) -> False`, `has_forbidden_energy_claim("10 tok/J") -> False`. (Confirmed `5 µW` and `5 Ω` DO return `True`.) Also formatting controls beyond ZWSP (e.g., `U+200C/200D/2060/FEFF/00AD`) and phrasing like `"per watt"` / `"mAh"` should be explicitly covered in negative tests.

4. **MEDIUM (`M1` — Verified Directly in Code & Rationals) — Unchecked receipt/benchmark invariants & documentation precision:**
   - **`latency_speedup_q` & `fp16_quant_bpb_diff_q` (`verify_smem_canary_folded_fwht.py:530-533, 559-567`):** In `receipts/smem_canary_folded_fwht_results.json`, `latency_speedup_q` differs slightly from `warp_us_per_tok_q / smem_us_per_tok_q` (`9833/9865` vs `86346/86627`, diff `1.17e-9` at `0%`; `2.49e-8` at `10%`), and `fp16_quant_bpb_diff_q` (`11/550193`, `19/759287`, `7/463838`) is an unsigned rounded approximation of `eval_bpb_q - eval_bpb_bf16_q` (`1994/99730583`, `-94669/3783181952`, `47667/3158641160`) — yet the verifier checks only `sp_q > 0` (`:533`) and never validates `eval_bpb_bf16_q`, `fp16_quant_bpb_diff_q`, `alpha_rms_q`, or `beta_rms_q` (`"0/1"` overloaded as N/A in `arm1`/`arm2`/`arm2b`/`arm4`).
   - **`ptxas` & overflow pin gaps (`verify_smem_canary_folded_fwht.py:457-465, 610-614`):** Verifier does not assert the README's exact `registers`/`barriers`/`smem_bytes` (`54/54/19/18/8`, `1/1/1/1/0`, `14004/13992/4096`), unfolded/probe `red_sys_insns == 1`/`st_sys_insns == 1`, `atoms_smem_insns == 3`, compile flags/ptxas digest, or low bits of `overflow_*_diag_u32` (`0x80000015`/`0x80000022`, checking only MSB `& 0x80000000`).
   - **Benchmark & multi-step saturation notes (`holosphere_smem_canary_folded_fwht_sm86.cu:193-204, 443`; `bench.cu:378, 431-455`):** `atom.release.sys.global.add.u32` saturates per CTA only; across CTAs/launches without host drain, SEC sums past `65,535` carry into DED (`bench.cu` CUDA-graph timing loop calls `holosphere_cell_*` `4,608` times with non-null `d_packed_canary` without intermediate drain, and passes `nullptr` for `d_logits`/`d_diag`/`d_sys_cnt`). Record `hostNativeAtomicSupported` in the receipt, test `w_hi` faults too (currently only `w_lo` is flipped), and exit non-zero in `bench.cu` on parity/SECDED failure rather than always returning `0`. Also bind or document off-repo UTF-8 corpus provenance (`scope_note`) and `arm2b` statistical tie (`-0.0042` on `2/3` seeds).

5. **MEDIUM / LOW (`M2`) — Residual test-string hygiene & C++ aliasing polish:**
   - Replace internal-looking identifiers `"W10-OBS-61"`, `"W13-OBS-BVDECIDE"`, and `"worker W10"` in `verify/test_smem_canary_folded_fwht_r5.py:88-90` (and explain/neutralize `"R5"` in filenames/docstrings for external readers); expand `.github/workflows/verify-smem-canary-folded-fwht.yml:37` hygiene grep to ban bare `assert` and internal tags.
   - Replace `reinterpret_cast<float (*)[32]>(&smem_kv_val[0][0][0])` (`holosphere_smem_canary_folded_fwht_sm86.cu:455`) with a `union` for strict C++17 aliasing hygiene.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_smem_canary_folded_fwht.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`f787964e387ac62158958428c33deb1a2563700a98440b425fb4fa951bb1f3b0`) |
| `python3 -I -B verify/test_smem_canary_folded_fwht_r5.py` | **`5 / 5 OK`** (`0.681s`) |
| `aletheia mutate verify/verify_smem_canary_folded_fwht.py --work-root . --add-cwd --workers 4 --timeout 25 --max-mutants 0` | **`114 / 114 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`passed: True`, `0` findings) |
| Live `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (`488c62266229911f89ff1c36e53840f13139a024`) |

- **Reviewed File SHA-256s (`65e6b70add63a0ee63a7f0ba2b79d278011ba9b6`):**
  - `.github/workflows/verify-smem-canary-folded-fwht.yml`: `d691150c76d6274ae0fc266a5236d7ef993a7fbf5a01e105c410769a9f930c8c`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht.mk`: `22682716e6af4d5455fceb4e1fd5a88e9ece5a41ab65ab7f70b1d729c3ef81c1`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu`: `9b605e97034c2611c1d4a856e19f443e75399164bc5633e7765595519501278a`
  - `cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu`: `0a5d6e1b1beb2b6198efec22180d0ab7d85661f943bdec88c2a77493b78a117f`
  - `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md`: `1ef18046f14e1a66005dc476e90df05a9f5f6a9a5f455d40efba08569299b4bb`
  - `receipts/smem_canary_folded_fwht_ptxas_receipt.json`: `9077e9c58acb1577eb1762510bf691f493c8df3837037e262506941eb3af95e1`
  - `receipts/smem_canary_folded_fwht_results.json`: `f7124576a3f82d93ae89e1ce5fb032de6552fd55737fdc105f6272eef125e0bc`
  - `verify/verify_smem_canary_folded_fwht.py`: `c98594f7bbb626bf173ea766270a09b43aa85cf0de5f388e7233b0678e488a44`
  - `verify/test_smem_canary_folded_fwht_r5.py`: `2000a5a9bd36b640054abb0925d406fba10eb022d64e212bab4fc69ff88104da`
