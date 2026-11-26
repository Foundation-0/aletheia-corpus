# External & Deterministic Audit — `Moissanite-Labs/silikernels` `H19d` (`DELTA2`)

- **Target:** `Moissanite-Labs/silikernels` (`H19d` CTA-SMEM Canary & Folded FWHT Head, `isPrivate == false`)
- **Commit Reviewed:** `2c8181f8290fb2769a5da466453991342bb390e1`
- **Auditor Provenance:** External deterministic/silicon suite (`nvcc --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror` on `sm_86`, `ptxas`, `3× -I`, `aletheia` audit-check / mutate / BoolOp) + external reviews (`claude 2.1.332` `sonnet`, `grok 1.0.92` `grok-4.7-build-fast`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`) with live verification
- **Verdict:** **`PASS`**

---

## 1. 9-File Delta SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-smem-canary-folded-fwht.yml` | `df38e7f2336efac69fe0c4e58a95d7d875ebc7b93dd748d6df4a0c69032496d4` |
| `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md` | `6bc830a74a3d5fcd3126cacb776d309abb36e43c406ff37e3b3c97dad7c71ffc` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht.mk` | `085168339d6f37d4a08c28deb4b9978abf9c973892aec4785eda1a6b9280099d` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu` | `7a647bf7ffa7b61aa67ee2ca44288c184ca31ef0c70735fd35adfd753b89b67f` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu` | `80f983ef9cf71f78a4735cf60c30662eabce3ef77da9c2f4b94824cf9aa6fc23` |
| `receipts/smem_canary_folded_fwht_ptxas_receipt.json` | `42cdcd74097ef520390c7db5133deffee8057b70fc412feff2c826a0341b1b07` |
| `receipts/smem_canary_folded_fwht_results.json` | `bd4cd27f8caf415c8fda7d1ded51ba0ae62b4e7b2f48585fb52e11f3f7f9a0d0` |
| `verify/test_smem_canary_folded_fwht_r5.py` | `f4078e8693a6960787ba8fe7dd349c0642d1037049812c65156adb280191a4d0` |
| `verify/verify_smem_canary_folded_fwht.py` | `94fd0b13736020c595dc853a7e5c5d20aa12dd25d537869401897dace0b1b7f7` |

---

## 2. Deterministic, Mutation & Live Silicon Verification (`ALL PASS`)

1. **Mergeability:** `4 / 4` live `git merge-tree --write-tree RC=0` against `origin/main`, `docs/github-pages-site`, `feat/holosphere-v3-avx512-l3-cpu-engine`, and `smith/silikernels-readme-energy-rows`.
2. **Scoped `aletheia audit-check`:** `3 / 3 PASS` across `verify/`, `receipts/`, and `cuda/sm86/`.
3. **Isolated `3× -I` Parity & R5 Suite:** `verify_smem_canary_folded_fwht.py --check --require-verdict CONFIRMED --json` produces bit-identical output across `-I -B`, `-I -O -B`, and `-I -B -W error` (`69a90943...`, `summary_sha256 = d8862daa...`); `test_smem_canary_folded_fwht_r5.py` bootstraps `VERIFY_DIR` into `sys.path` cleanly under `-I` and passes `5 / 5 OK` across `3× -I` (`1.540s`).
4. **Mutation & `BoolOp` Gates:** `154 / 154 = 100.0%` `aletheia mutate` (`0` survived, `truncated: False`) + `70 / 70 = 100.0%` AST `BoolOp` (`0` survived).
5. **Live `RTX 3080 Laptop GPU` (`sm_86`) Silicon & Canary Replay (`flock`):**
   - `SMEM_CANARY_ZERO_SPILL_VERIFIED=1 (5 kernels)`
   - Direct `nvcc -O3 -std=c++17 -arch=sm_86 --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu` + execution: **`RC=0`**, matching `ptxas`/results receipts across all clean (`0`/`0`), `sec16` (`16`/`1`), `ded120` (`7864320`/`1`), overflow (`sec70000` `131071`/`2147483669`, `ded70000` `4294901772`/`2147483682`), multi-CTA (`sec_carry` `131071`/`2147483669`, `ded_wrap` `4294901774`/`2147483682`), and `0%`/`1%`/`10%`/`100%` storm rows (`21.77->21.49`, `215.88->31.65` [`55->1`], `343.84->35.39` [`185->1`], `359.44->39.83` [`192->1`]).
6. **R1 Security & Energy Closures Verified Live (`ALL CLOSED`):**
   - `verify_pure_q_ast` now rejects `(1).__truediv__(2)`, `sys.modules['math']`, `from fractions import Fraction as F`, `import fractions`, and `getattr(__builtins__, k)`.
   - `has_forbidden_energy_claim` / `is_forbidden_energy_value` blocks all `9 / 9` R1 probe strings while exempting `("energy_power_status",) == "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` (`False`), and blocks `"power consumption"` (`True`).
   - CI `grep -rnEi` handles exit `rc == 1` vs `rc != 1` (fail-closed on `0`/`2`/`127`) and passes `--require-verdict CONFIRMED`; intentional SEC saturation carry into `new_ded = 1` (`sm86.cu:179`, `README.md:28`) is explicitly modeled in `sat_add_packed_int` (`verify_smem_canary_folded_fwht.py:483-498`) and verified on hardware.

---

## 3. Non-Blocking Hardening & Defense-in-Depth Notes

Two external reviews (`claude sonnet` on CUDA, `deepseek-v4-1-flash-1017` on Python/CI; `grok-4.7-build-fast` also reviewed CUDA) flagged candidate follow-ups. After checking lines `1–990` and running live Python probes (ruling out false positives such as unpinned `sec16_*`/`ded120_*`/`storms`, which are enforced in `g3_calc` at lines `875–904`, and `energy_power_status`, which is exempted at lines `418–419`), the following minor optional improvements remain non-blocking:

1. **JSON Loader Exception Boundary (`verify_smem_canary_folded_fwht.py:266-278`):** `json.dumps(..., allow_nan=False).encode("ascii")` runs outside the `try:` block; a synthetic `1e400` input parses as `inf` and raises an uncaught `ValueError` instead of `SmemCanaryVerifyError` (traceback vs JSON error exit `2`).
2. **`_HEX64_RE` Anchor (`:157`):** `r"^[0-9a-f]{64}$"` accepts a trailing newline (`is_hex64("a"*64 + "\n") == True`), though digest equality against canonical SHA-256 still rejects invalid digests; switching to `\Z` / `re.fullmatch` closes this cleanly.
3. **AST & CI Polish:** Extending `verify_pure_q_ast` for local alias rebinding (`F = Fraction; F("0.1")`), `ast.FloorDiv` (`Fraction // 1`), and `"{0.__class__.__mro__[1].__subclasses__()}".format(1)`, plus adding `sk-proj-`/`github_pat_` patterns and a standalone `verify_pure_q_ast` check on the R5 test in `.github/workflows/verify-smem-canary-folded-fwht.yml`.
4. **CUDA Kernel Polish (`cu_claude`):** Guarding or documenting the `assumed=0u` second PCIe atomic read-back, single `blockDim.x == 512` check, OR-reduction vs `smem_cta_diag` monotonicity semantics, device-side `fmaxf` NaN behavior (`bench.cu` checks `std::isfinite` on host), and adding a `.mk` rule for the `_bench` binary.
