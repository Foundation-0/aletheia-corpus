# Moissanite Labs Public Promotion Receipt — Arm 3E (`Moissanite-Labs/transverse-interp / simplex-polymer`)

- **Author Role:** `@ship-ti-arm3e` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, `CUDA_VISIBLE_DEVICES=""`, `0` GPU/weights)
- **Timestamp (UTC):** `2026-12-03T07:41:01Z`
- **Source Audit Receipt:** `verification/reports/AUDIT_S261_Q129_ARM3E_R2.md` (`qwen / qwen4-max` R2 **`PASS`**, `0 P0 | 0 P1 | 2 non-blocking P2`, all `15/15` R1 closed, `37/37` R5 PASS, `3x -I` bit-identical, `3d61aa98b9cb999305133eb2f304368f9510151b037e02c50cf63c92606f1302`)
- **Public Repository URL:** https://github.com/Moissanite-Labs/transverse-interp (`isPrivate == false`, License: `MIT`, `code-scanning/default-setup == "not-configured"`, custom `.github/workflows/codeql.yml` preserved)
- **Default Branch & Head Commit SHA:** `main` @ `2f9a51f3cddbf4918257ec9f92c6beee84c6363c` (fast-forwarded from `492516ef5d74c4089f454e160aa42df225517e71`, `20` files changed, **9/9 core repository arms live!**)
- **Breakthrough Tracker Update (`SOP-15`):** https://github.com/Moissanite-Labs/transverse-interp/issues/1#issuecomment-7371289855 (Issue `#2` strictly untouched)
- **Local Clone Path:** `$HOME/Projects/transverse-interp` (`## main...origin/main`, `0` untracked files, `0` `__pycache__`/`.lake`/weights)
- **Sealed Source Immutability (`0` Edits Verified Pre- & Post-Ship):**
  - `track-s261-transverse-interpretability/arm3e_simplex_polymer/` `tree_sha256 = 0eaedd4c77df773e3ef9ef17cfc40a122357d649b334b021e7e122b66ac974ef` (**MATCH** pre- and post-ship)

---

## 1. Public Pre-Flight & CodeQL Default-Setup Guard (`SOP-14`)

| Repository | `isPrivate` | License | `code-scanning/default-setup` | Action Taken |
| :--- | :---: | :---: | :---: | :--- |
| `Moissanite-Labs/transverse-interp` | `false` | `MIT` | `not-configured` | Preserved custom `.github/workflows/codeql.yml` (`python` + `actions`, zero SARIF conflict) |

---

## 2. Packaged Arm 3E Summary (`simplex-polymer/`, Honest Partial/Obstruction Preserved)

- **Clean-Room Public Export (`15` files, `0` internal IDs/host paths/secrets/weights; zero copied code/prompts from `simplex-safety/character-counts`):**
  - Scrubbed all internal tracking identifiers (`Track S*`, `EXP-Q*`, `Q129*`, `KG_3E_*` -> public `G1_CR_TRANSFER_AND_D3`, `G2_SAE_DEADZONE_AND_QUANT_WARP`, `G3_MSTAR_AND_HENRICI_AMP`, `G4_RUNTIME_NVML_HYGIENE`, `SOP-*`, `CS-*`, `K-06`, `AUDIT-*`, `PREREG_Q*`, `PRIOR_ART_*`, `#4xxx/#5xxx`, `expedition/track-`, `host_resource_guard`, `aletheia`, `/home/*`) while preserving `100%` of measured empirical arrays, metrics, timestamps, runtime bounds, 20 Hz NVML telemetry, and deterministic JSON/Markdown verdict parity.
  - Preserved exact Law-4 verdict **`PARTIAL_HONEST_MIXED_OR_OBSTRUCTION`** (`overall_pass = false`, scope `N0`, `G1..G3 = FAIL`, `G4_RUNTIME_NVML_HYGIENE = PASS`):
    - **E1 (`1_nv = True`, `1a = True`, `1b = False`):** `c->r` non-vacuous `3/3` (`qwen_base@L20`, `gemma4@L23`, `inkling@L41`); `W_white` closes `0.7676` mean 6-pair `GL(d)` NMSE gap (`beats_nulls = 6/6`); live GPU `2x2` sheet transfer `shift = 4/4` (Holm `p = 0.0020`), matched `LT+none -> rd_all` drop `3/4` (`43.3%`, `99.9%`, `92.1%`, `94.4%`), strict-AND `partial = 4/4`; label-free `D3`/`comm` `1/3` (`qwen_base@L19`).
    - **E2 (`2a = False`, `2b = False`):** Controlled ReLU `4.50x` SAE dead-zone MSE spike (`b_dec_residual_dist_ratio = 0.0000`) vs `TDT` `F1 = 0.9412` (`402.7x` fewer FLOPs), real smooth `qwen_base` tSVD `1.0992` (`gemma4` `0.0494`); exact Gemma-4 `512.0` proportional RoPE (`max_err = 5.96e-8`), `SiliQwen 2.0` `P8` warp `0.0931` (`c->r r = 0.9976`), and `n = 0` Gemma-4 `c->r` fallback showing `Had.16.3` (`r = 0.9077`, `peak_drop = 0.0430`, `r_sub_ov = 0.7935`) outperforms `SiliGemma V2 Block-H4` (`r = 0.8824`, `peak_drop = 0.0878` [`2.04x` higher drop], `r_sub_ov = 0.7714`; `r`-minus-prose distortion `delta = +0.0893, p = 0.0005 < 0.10`).
    - **E4 (`3a = False`, `3b = False`):** Clean-room exact `M*` `R^2 = 0.9998` (`D_skew = 0.00000000`), Gemma-4 wrapped-prose Henrici `0.57x` (`p = 0.9945`, `rho = 0.0866`), `||P_obl||_2` `p = 0.7611`, commensurate live `P(\n)` ablation at `l_cross` `live_helpers = 0/3`.
    - **Transparent Non-Blocking R2 `P2` Disclosures:** Documented in `simplex-polymer/README.md`, `PROTOCOL.md`, `REPORT.md`, root `README.md`, and Issue `#1` (`N = 2400 / 1500` disjoint seeded synthetic ReLU draws vs. `2000 / 1000` draft prose; `tokens_processed` omits auxiliary single-layer `D3`/Jacobian probe passes on `qwen_base`/`qwen_inst`/`gemma4`/`gemma4_had163`/`inkling`).
  - Updated root `README.md` (**9/9 core verified arms**, Executive Scorecard, Section 9, Energy Efficiency & Power Profile table with all 9 measured Arm 3E GPU stages), `Makefile`, `.github/workflows/ci.yml`, `tests/run_checks.py`, and `tests/test_repo_hygiene.py`.

---

## 3. Local & Live GitHub Actions Verification Matrix

- **Local `aletheia audit-check` (`$HOME/Projects/transverse-interp --safety-scan --include-host-hygiene`):** **`PASS`** (`111` files scanned, `11` `.py`, `48` `.json`; `0` CRLF, `0` `__pycache__`, `0` host/secret leaks, `0` syntax errors, `0` bare asserts, `0` unseeded RNG warnings, `0` JSON errors, `0` safety findings).
- **Local `aletheia audit-check` (`simplex-polymer --scripts verify_simplex_polymer.py --safety-scan --include-host-hygiene --strict-ancestors`):** **`PASS`** (`15` files, `r4_scripts_checked = 1`, `r4_scripts_passed = 1`, `0` findings).
- **Local `make test-hygiene` (`3x -I` parity):** **`PASS`** (`111` files, `48` JSON, `19` Lean, `11` `.py`, `0` failures).
- **Local `make test-theory` (`3x -I` parity):** **`PASS`** (`23` tamper + `6` R5 scientific controls).
- **Local `make lean` (cold isolated Lean `4.36.0` + `leanchecker --fresh`):** **`PASS`** (`TransverseDAG 191/191`, `GLGaugeTheory 315/315`, `PolymerLean 400/400` = `906/906`, `0` `Classical.choice`/`sorryAx`/`bv_decide`).
- **Local `simplex-polymer/verify_simplex_polymer.py` (empty-`HOME`, zero-HF-cache, `3x -I` parity across `-I -B`, `-I -O -B`, `-I -B -W error`):**
  - Zero-arg AND `--check --test`: **6/6 BIT-IDENTICAL** (`1763 B`, `sha256:f0f6858f6db53bfdefac50f818f8f3ff6f07ad7d4be052e61086ba5147ad38e5`, **`37/37` R5 PASS**, `G4_RUNTIME_NVML_HYGIENE = PASS`, `overall_pass = false`, `PARTIAL_HONEST_MIXED_OR_OBSTRUCTION`).
  - `--cpu-selftest`: **3/3 BIT-IDENTICAL** (`sha256:6306981db1091284c5f8fd4dffcd600942d43e88c08fe1acb8d146ff0fb96d8a`, `anchors_verified = 8`, synthetic `.slqw`/`.slgb` CRC32 PASS).
  - `--torch-selftest`: **`PASS`** (`device = cpu`, `alloc_post_bytes = 0`, `had163_mock_sqnr_db = 20.182`, `mock_mask_max_diff = 0.538422`, `hf_meta_check = skipped_offline_no_cache`).
- **Local `make verify-arms` (`3x -I` bit-identical across all `6` empirical arms):** **`PASS`** (`superposition-grokking` `2204 B`, `real-llm-tomography` `4567 B`, `platos-key-base-instruct` `3989 B`, `cross-family-stitching` `6010 B`, `whitened-platos-key` `5888 B`, `simplex-polymer` `1763 B`).
- **Live GitHub Actions CI (`main @ 2f9a51f3cddbf4918257ec9f92c6beee84c6363c`): `7 / 7` jobs GREEN**
  - **Transverse Interp Verification CI** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47059127813): **`success`** (`5/5` jobs: `hygiene-and-theory-python` 3.11 / 3.12 / 3.13, `lean436-formal-kernel`, `empirical-arms-cpu-verify` all `success`).
  - **CodeQL** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47059127815): **`success`** (`2/2` jobs: `Analyze (python)`, `Analyze (actions)` both `success`).

---

## 4. `SHA256SUMS` (`main @ 2f9a51f3cddbf4918257ec9f92c6beee84c6363c`, Verdict Payload `sha256:3bd3eca600fbe3daffcd7f8aefe0818c77a63912ab2bd53cd1f0aaf5fdd7a489`)

```text
a2a20d5aa9d9af909313ae28cc684308042a179f7f54eaca8bb2f83745289d81  README.md
b875940ea2f886f7f52a1dfdd448e91d0bc2debdfa4922deb714a7031556498a  Makefile
bd67c247566f56454ed03ffb1ed28aff1e75e49ba8113ed159f72a41d3b1b72e  .github/workflows/ci.yml
1eff19f78c6d9ee9f9225f9de41c52f2757fc224efcd38790fe8873a93647b76  tests/run_checks.py
d6ff5437cc9b356079219a950450c660d20ce74048a03988ade05ff116f73db1  tests/test_repo_hygiene.py
57f794ebc130528c0bd848fafa98c019da1aab23b9686e78e9bac83bc3293600  simplex-polymer/PROTOCOL.md
c4c4cd4e1f9bdea465ecf91a450acae4095fae9e5219272f37bcf9e5289a87be  simplex-polymer/README.md
1d1d37ef0c86f3636acf7b4329fd47040d90df1ebc6197e964bf25f6418f2f53  simplex-polymer/REPORT.md
d3a1210e4a3c398c88c4a30f5eb9b35de842fdeefb717ec89a109c3e972d104f  simplex-polymer/metrics_fit_and_e2a_cpu.json
e45a83bea79eb61effd18b3f9ac98fbaaaf51fac2f6bf2490b023e3f34f32970  simplex-polymer/metrics_gemma4.json
0b0ab6760c0a2506ad9ebb0d500a3fd2dc8cca09c5b90c7b65b1b5d255067507  simplex-polymer/metrics_gemma4_had163.json
118f15c53ba10404494b7db3202ad591b7d3c395f19c2c80a9c0a07ca637a78f  simplex-polymer/metrics_inkling.json
a43d1d3862386b9752f14f99a1d67ca6500b6dcbea7a4d65a18a45d5d29a04ae  simplex-polymer/metrics_qwen_base.json
6585905b6c3fd8ad9daf21bfb78d84bafeafab823ece03f8fc70d756a91461f5  simplex-polymer/metrics_qwen_inst.json
3905c3eb2ea8f0a92c3e77878e1a97323be4363ad26d5318c712f710f4b0013c  simplex-polymer/metrics_siligemma2.json
c34f843a300351f24333b6a7d67c188d9463a3097f49468409e1c2098c679aac  simplex-polymer/metrics_siliqwen2.json
61facd2a9107ae1d53f5ad457bf18258ed273fb5c40440d1df5e9b3ad2845273  simplex-polymer/metrics_transfer_into_gemma4.json
90341331b1305cdc46ec44fdad40751730f93cab02f3470e6630a1da76bcd024  simplex-polymer/metrics_transfer_into_qwen.json
74bb4b48ed73e92f725a145ad17389c58737d31f8f2c4164a026dcf680804ac5  simplex-polymer/verdict.json
15deb0f3a07ce0ef9b8489900b8f8ecac84844dbcb823657f412838ad13e52bb  simplex-polymer/verify_simplex_polymer.py
```
