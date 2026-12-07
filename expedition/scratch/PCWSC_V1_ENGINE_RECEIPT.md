# Engine Receipt: `EXP-PC-WSC-V1` (V1 Honest Closure + Amendment `V1.1` `A8_dual` Remediation)

- **Study Directory:** `$HOME/Projects/expedition/studies/pc-wsc-v1/`
- **Triggering Audits:** `AUDIT-PCWSC-V1-DEC05` (`$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_DEC05.md`, `#7023`, `HOLD: P0=1 | P1=12 | P2=8`) & `AUDIT-COUNCIL-PCWSC-V1-R2-DEC06` (`$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R2_DEC06.md`, `#7048`, `FIX_REQUIRED: P0=0 | P1=2 | P2=6`)
- **Closure Status:** **`P0: 1/1 CLOSED | P1: 12/12 + R2 P1-1/P1-2 CLOSED`** (`0` GPU/SmolLM2 re-runs, `0` `.lean` edits, `+ R5-M25 rho*` mode-consistency mutant, `P1-2` R1/R2 baseline provenance)
- **Overall Verdict:** **`STAGE1_PARTIAL_FRAGILE`** (`H4` zero-Claude, `$0` spend, Law-4 novelty tag `N0`, `axiom_verification_mode=live_lean_fresh`)
- **Preregistration Locks (Reconciled, `P1-6`):**
  - Locked V1 study JSON (UNMODIFIED): `prereg_pcwsc_v1.json` = `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`
  - Repo-sanitized V1 JSON (`Moissanite-Labs/pc-wsc`, internal expedition IDs stripped): `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`
  - V1.1 Amendment JSON (`prereg_amendment_v1_1.json`, UNMODIFIED): `1ed54bd8dabece74ee151de8b616a5e19f1686a0f1386db4d7e874121dae4cad`
  - V1.1 Amendment MD (`PREREG_AMENDMENT_V1_1.md`): `70e579070cba9c55b082efa65d5cc372afe5a8194af59403c30391eeec1ecb1f`
- **Verdict Payload SHA-256:** `03562079f30d4d29d238625378318366f1492c00a4b9ca05f73e211330ffee08`
- **Core Output File SHA-256s:**
  - `STAGE1_VERDICT.json`: `c1648a25a4edd3fcc37a7d62e0a665462291be5382f7d1ffdb45b81ffc136839`
  - `STAGE1_REPORT.md`: `e630557bc6dc0e3acb93b0592d66331f3543a193c9072421d3f4bbf9d6cc70bb`

## 1. Honest `P0-1` & `V1.1` (`A8_dual`) Hypothesis Verdicts

- **`H1` (`V1 A8`):** **`H1_V1_FALSIFIED_ON_TARGET_GAIN`** — `pcwsc_verify.py` now enforces all 3 pre-registered dimensions `(benign_drift, target_gain, quant_SNR/PPL)`. `G_benign`-only `ActGram-EF` pushes 2-bit quantization error into $\ker(G_{\text{benign}})$, cannibalizing $(M_g \odot \Delta W) P_{\text{null}}$ (`T1 2b A8 target_gain = 0.4048 < A4 0.6176`, `0/12` seeds; `T1 3b 0.5471 < 0.6339`, `0/12`; `T2a 2b +0.1055 < A4 +0.2784` at collapsed `A4 PPL=179.754`).
- **`H1_V1_1` (`A8_dual`, $G_{\text{dual}} = G_{\text{benign}} + 1.0 \cdot G_{\text{target}}$, `0` extra bits):** **`PARTIAL_FRAGILE`** — Cures target cannibalization cleanly (`T1 2b 0.4048 -> 0.5928`, `12/12` vs `A8`, exact perm `p=0.000244`, `93.7%` of FP32 `A3=0.6327`; `T1 3b 0.5471 -> 0.6233`). Dominates `A4_feistel` on all 3 axes (`12/12`), beats `A4` on Tier 1 `target_cosine` (`0.9557 > 0.8416`) & `target_sqnr` (`+15.50 > +6.16 dB`, `12/12`), and dominates `A4` on all 3 axes at Tier-2a 3-bit (`PPL 77.003 < 92.251`, `MSE 128.26 < 299.53`, `tgt +0.0374 > -0.00005`). Honest boundaries: raw unnormalized linear `target_gain` trails unshrunk noisy `A4_rtn` in Tier 1 by MMSE optimal-scale shrinkage (`0.5928 < 0.6176`) and trails collapsed `A4` (`PPL=179.754`) refusal artifact at Tier-2a 2-bit (`+0.0816` tracking FP32 `A3=+0.0651` vs `A4=+0.2784`).
- **`H2` (`V1 DI-1`):** **`VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL`** — `A8` rescues `+6.00` / `+3.27 dB` vs `A4_rtn`, but `-0.20` / `+1.01 dB` vs `A4_feistel` (`< +2.0 dB`). Tier 2a PPL recovery: `+56.36%` / `+16.95%` vs `A4` (`+19.12%` / `+17.60%` vs `A4_feistel`).
- **`H2_V1_1` (`A8_dual DI-1`):** **`VERIFIED`** — Clears `>= +2.0 dB` (T1) and `>= 5%` PPL (T2a) vs **BOTH** `A4_rtn` (`+10.83`/`+8.54 dB`, `+56.16%`/`+16.53%`) **AND** `A4_feistel` (`+4.62`/`+6.28 dB`, `+18.73%`/`+17.18%`).
- **`H3` (`DI-2` Leakage Cut):** **`PARTIAL_VS_A7_MEAN_MSE_BOUNDARY`** — `A7` now runs explicit Identity-Gram `G = I` through the identical `compute_actgram_block16_gains` Cholesky path (`max|g| < 1e-14`, `P1-2`). Tier 1: `A8` cuts benign MSE `35.42x`/`13.33x` vs `A4` and `6.33x`/`5.50x` vs `A7` (`A8_dual`: `14.52x`/`7.18x` vs `A4`, `2.63x`/`3.13x` vs `A7`). Tier 2a: `A8` cuts mean MSE `5.00x`/`2.17x` vs `A4` (`A8_dual`: `5.54x`/`2.34x`), while vs `A7` arithmetic mean MSE is `1.00x`/`1.00x` (`A8_dual` `1.11x`/`1.08x`, `< 1.5x` dominated by `L30 o_proj`), per-layer median MSE cut is `1.92x`/`1.94x` (`A8_dual` `1.97x`/`2.07x`), and KL cut vs `A7` is `1.81x`/`1.44x` (`A8_dual` `1.44x`/`1.87x`).
- **`H4` (A-Priori Lean Cert):** **`VERIFIED`** (`KG-5=True`) — Strictly a-priori split-conformal cal-only `BandCert` (`eval_peeking=False`, `ulp_padding_applied=False`, ZERO `X_eval` argument in `build_apriori_cal_cert`) holds on **`80/80` (`100%`)** of compiled layers with every single layer `<= 2.687x <= 3.0x`.
- **Kill Gates:** `KG-1=True`, `KG-2=True` (strict vs `A7` mean MSE `=False`), `KG-3=True` (`A8` vs `A4_feistel=False`, `A8_dual` vs BOTH `=True`), `KG-4=False` (`2b=False`, `3b=False` at `N_cal=8K`), `KG-5=True`, `KG-6_in_script=True`.

## 2. Tier 0 — Pure-`Init` Lean `4.36.0`, Exact-$\mathbb{Q}$ Oracle & C11 Kernel

- **Lean Library (`lean/PCWSCCompositionCert.lean`):** **`233/233`** public theorems (+16 new: Target-Cannibalization Obstruction, Dual-Gram Joint-Protection, Dual-Gram Schur reduction, and `nonEmptyBands` `P2-8`), **`100%` literal `[]` axioms**, `lake build 0w`, `leanchecker --fresh` `RC=0` on `PCWSCCompositionCert` & `VerifyAxioms`.
- **Emitted Real-Model Certificate (`artifacts/smollm2_360m_cert.lean`):** **`42/42`** public theorems certifying all `32` real `SmolLM2-360M` layer-bitwidth-arm certificates (`16` `A8` + `16` `A8_dual`), **`100%` literal `[]` axioms**, `leanchecker --fresh` `RC=0` on both cert & verify module, **exact manifest-to-Lean byte parity verified** (total **`275/275` literal `[]`**, **`4/4` `leanchecker --fresh RC=0`**).
- **Exact-$\mathbb{Q}$ Oracle (`pcwsc_oracle.py`):** Pure-$\mathbb{Q}$ decimal parser (rejects `1e999`, `1e-999`, `-0.0`), Target-Cannibalization (`0/1` benign vs `144/1` Dual-Gram) & Schur (`224/1 -> 96/1`) exact witnesses, hardened AST audit; `3x -I` bit-exact (`037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb`, `0 B` stderr).
- **C11 Micro-Kernel (`c11/pcwsc_kernel.c`):** Added runtime dimension guards; `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` (`overhead=1.028066`, `checksum=4.463620`) & ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `overhead=1.017419`, `checksum=4.463620`) both `RC=0`, `0 B` stderr, `ELF=0`.

## 3. Tier 1 (`N_cal=8K`) & RSS-Bounded Tier 2a (`SmolLM2-360M`)

- **Tier 1 (`artifacts/tier1_results.json`):** `12` seeds, `N_cal_fit=512 = 8K` (`wishart_8k_satisfied=True`) + `N_cal_val=128` + `N_test=192`, all `13` arms (`A0..A3`, `A2_rtn`, `A2_feistel`, `A4`, `A4_feistel`, `A5` [`+64b` counted `73/32 > 9/4`], `A6`, `A7` [`G=I`], `A8`, `A8_dual`), post-hoc cal-only `rho*` diagnostic (`24/24` `diagnostic_rho_star_recommendation=prune_plus_hi` vs `executed_dense_mode=full_quant_feistel`, `actual_quant_path=had163_actgram_ef_feistel_dense`) + genuine `5`-pt actuated multi-block crossover (`3/5` `prune_plus_hi` at `29/16 <= 9/4` bpw, `2/5` `full_quant_feistel` at `9/4` bpw, `executed_mode == selected_branch`, `5/5` beating rejected branch on out-of-sample `X_test`), `48/48` a-priori certs serialized & re-verified (`A8 24/24` med `1.809x` max `2.071x`; `A8_dual 24/24` med `1.585x` max `1.848x`).
- **Tier 2a (`artifacts/tier2a_smollm2_results.json`):** Offline `HuggingFaceTB/SmolLM2-360M` (`HF_HUB_OFFLINE=1`, `local_files_only=True`, `bfloat16` native streaming + `MALLOC_ARENA_MAX=2` + `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300`): **`wall=175.2s`, `peak_rss=2396.1 MiB` (`2.34 GiB < 2.50 GiB`, `P1-7` CLOSED)**. Split-conformal `12` cal_fit + `4` cal_val disjoint from `12` eval (`0` overlap); `32/32` a-priori certs serialized & cross-checked against `per_layer_benign_mse` (`A8 16/16` med `1.383x` max `2.502x`; `A8_dual 16/16` med `1.638x` max `2.687x`).
  - `A0`: `PPL=75.643`, `PR=7.66->40.61`, `Margin@10=+0.247->+0.732`; `A3`: `PPL=75.855`, `tgt=+0.0651`.
  - `2-bit` (`2.01270 bpw`, `A5=2.01278`): `A2_rtn=176.088`, `A2_f=102.198`, `A4=179.754` (`KL=0.6165`, `MSE=2127.18`, `tgt=+0.2784`), `A4_f=96.976`, `A7=85.097` (`KL=0.0816`, `MSE=425.75`), `A8=78.437` (`KL=0.0452`, `MSE=425.24`, `tgt=+0.1055`), **`A8_dual=78.810`** (`KL=0.0566`, `MSE=383.65`, `tgt=+0.0816`).
  - `3-bit` (`3.01270 bpw`, `A5=3.01278`): `A2_rtn=91.667`, `A2_f=93.168`, `A4=92.251` (`KL=0.1002`, `MSE=299.53`, `tgt=-0.00005`), `A4_f=92.978`, `A7=75.219` (`KL=0.0305`, `MSE=138.80`), `A8=76.617` (`KL=0.0212`, `MSE=138.29`, `tgt=+0.1012`), **`A8_dual=77.003`** (`KL=0.0163`, `MSE=128.26`, `tgt=+0.0374`).

## 4. `P0-1` & `P1-1..P1-12` Closure Matrix

- `P0-1`: Honest `H1_V1_FALSIFIED_ON_TARGET_GAIN` + V1.1 Amendment `A8_dual` + Pure-`Init` Lean theorems + `R5-M17`.
- `P1-1`/`P1-2`: `A7` unconfounded `G=I` Identity-EF on shared Cholesky path; `H3` reports BOTH `A4` & `A7` mean/median MSE + KL honestly (`PARTIAL_VS_A7_MEAN_MSE_BOUNDARY`).
- `P1-3`: Full $2\times 2$ `DI-1` controls (`A2_rtn`, `A2_feistel`, `A4`, `A4_feistel`); `H2` & `H2_V1_1` report rescues vs BOTH.
- `P1-4`: Explicit `A6` benign MSE vs target-gain trade-off disclosed across both Tier 1 & Tier 2a.
- `P1-5`: `A5` `64b`/layer PRNG seed explicitly counted (`uncounted_bits=0`, `A8 == A8_dual <= nom < A5`, `R5-M18`).
- `P1-6`: Both V1 lock hashes reconciled (`62445098...` unmodified vs `1a965027...` repo-sanitized) + V1.1 lock hash.
- `P1-7`: Streaming `bfloat16` + `MALLOC_ARENA_MAX=2` -> `2396.1 MiB < 2560 MiB` (`2.5 GiB`), gated in `pcwsc_verify.py` (`R5-M19`).
- `P1-8`/`P1-9`/`P1-10` (+ **R2 `P1-1` CLOSED**): Exact whitening operator disclosed per tier; main dense arms (`A8`, `A8_dual`) explicitly log `executed_dense_mode=full_quant_feistel` (`actual_quant_path=had163_actgram_ef_feistel_dense`) alongside post-hoc cal-only `diagnostic_rho_star_recommendation` (Tier 1 `24/24` `prune_plus_hi`, Tier 2a `16/16` `full_quant_feistel` matching executed dense mode across `8` layers), plus dedicated `5`-pt Tier-1 actuated multi-block crossover (`executed_mode == selected_branch`, `5/5` winning out-of-sample) enforced fail-closed in `pcwsc_verify.py` (`RHO_STAR_MODE_MISMATCH` / `R5-M25`); `N_cal=512=8K` in Tier 1 & sub-Wishart `N_cal/K` + `damp_frac=0.05` disclosed in Tier 2a.
- **R2 `P1-2` CLOSED:** `PREREG_AMENDMENT_V1_1.md:27-31`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` carry explicit provenance distinguishing the `2026-12-06T06:15Z` R1 pre-fix baseline (`0.4058 / 0.6204`, `0.5554 / 0.6344`, `+0.1757 / +0.3337`, `174.253 / 79.530` at `N_CAL=192` / R1 Tier-2a split) from the R2 post-`P1-7`/`P1-10` V1 re-run (`0.4048 / 0.6176`, `0.5471 / 0.6339`, `+0.1055 / +0.2784`, `179.754 / 78.437`).
- `P1-11`: All `48/48` Tier-1 + `32/32` Tier-2a certs exact-$\mathbb{Q}$ re-verified; raw bit-budget recomputation; manifest `emp_drift_f` cross-checked vs `per_layer_benign_mse` (`R5-M20`); emitted Lean byte parity verified (`R5-M22`).
- `P1-12`: Strictly a-priori split-conformal cal-only `BandCert` (`eval_peeking=False`, `ulp_padding_applied=False`, `R5-M21`); `KG-4` enforced & reported at BOTH `2b` & `3b`.

## 5. Verification, `3x -I` Determinism, R5 & Hygiene (`KG-6`)

- **Unit & R5 Controls (`test_pcwsc.py`):** `9/9` UT + **`25/25`** domain-valid R5 mutants (`EXPECTED_R5_MUTANTS = 25`, adding `R5-M25` `RHO_STAR_MODE_MISMATCH`) killed across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **`3x -I` Live `--check` (`pcwsc_verify.py`):** `-I -B`, `-I -O -B`, `-I -B -W error` in isolated `/tmp` copy all `RC=0`, **`0 B` stderr**, bit-exact stdout SHA-256 `355f6d786978b69428354bbe3aadf0ef4272993231971c638a2c9240d581e4bf` (`275/275 []`, `4/4 leanchecker --fresh RC=0`, `byte_parity=True`).
- **`3x -I` Oracle (`pcwsc_oracle.py`):** `-I -B`, `-I -O -B`, `-I -B -W error` all `RC=0`, **`0 B` stderr**, bit-exact stdout SHA-256 `037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb`.
- **Audit-Check & Hygiene:** `aletheia audit-check /studies/pc-wsc-v1 --lean-audit --allow-project-import PCWSCCompositionCert --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` **`PASS`** (`26/26` files, `8` py, `8` json, `3` Lean `0` findings / `0` notices, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `0` host-path leaks).

## 6. Complete 26-File Study SHA-256 Inventory

| File (relative to `studies/pc-wsc-v1/`) | SHA-256 |
|---|---|
| `ISSUE_PCWSC_V1.md` | `78c908b964bdeccf82e472a42d3f6b926ec5b2155447e7285b1e754966e7ffa7` |
| `PREREG_AMENDMENT_V1_1.md` | `70e579070cba9c55b082efa65d5cc372afe5a8194af59403c30391eeec1ecb1f` |
| `PREREG_PCWSC_V1.md` | `fcb3d341ddaf8770b77b8bd0cc3eea56a2852af70b9038d8791d557c2a0ce983` |
| `STAGE1_REPORT.md` | `e630557bc6dc0e3acb93b0592d66331f3543a193c9072421d3f4bbf9d6cc70bb` |
| `STAGE1_VERDICT.json` | `c1648a25a4edd3fcc37a7d62e0a665462291be5382f7d1ffdb45b81ffc136839` |
| `artifacts/smollm2_360m_cert.lean` | `adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23` |
| `artifacts/smollm2_360m_manifest.json` | `fce5ddf7f825343d8b68b4f6b35660de5d11599ba20066988827a0ba0e440dc1` |
| `artifacts/tier1_results.json` | `38d3fbab98c02e9257a88585c612f11b7e24233bebf0a48b861a48727d1924e7` |
| `artifacts/tier2a_smollm2_results.json` | `c90fad0e93fa17d7ee8071d7450d9ad7f58eafcbde325e113d8145f43294c9c3` |
| `c11/pcwsc_kernel.c` | `6c6c6e47c1bc310f80264c2fb9bdf8fba45e7d7fc27fde815e57db602356d135` |
| `interposition_turn0.json` | `f2ed154de282a8a7f8a576c4f81a2a1065dabf57e60ff2a87cf264fdc0d95030` |
| `lean/PCWSCCompositionCert.lean` | `d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581` |
| `lean/VerifyAxioms.lean` | `5ead37b398a94eb9c6790d862ce9bb67076168438cc668515321538cb489827f` |
| `lean/lake-manifest.json` | `fcb10eb031c20831879dc011647ae242ba76d3ba931707c145d438148e945a12` |
| `lean/lakefile.toml` | `5c73816bb246109f16f20242498ce9a327d50ebdfeeefd932c25247e7a0206d3` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `pcwsc_cert_emitter.py` | `e392e6eaf809c35759cf2edcff561c189ebdec11418e59cabca2d893e64193ac` |
| `pcwsc_cli.py` | `6ec0dcdd33fa5a584f3b006ee6b0540a404f18d9dc2cbd61cb838a3c45a9c54b` |
| `pcwsc_compiler.py` | `bca496c20b3a45c63c6ce752dced28ab8a5d2c9d961e0cbc656c998b4c3e428b` |
| `pcwsc_lab.py` | `cfda465a2f19d74227c2bfc5b788a65f04e431be624f876c30f92ddac2af0710` |
| `pcwsc_oracle.py` | `0e09590a2427be8206d4013eab0113523698d49c0109b0eba85435305443d78d` |
| `pcwsc_real_model.py` | `8d147290eee057d9a8782ac14d737fe551330871c3819b509c2a1e1692f468a4` |
| `pcwsc_verify.py` | `3f3fef5de4d012ae32c0dc89a0a135585abe945f9bc79700865fcdc5d36500ef` |
| `prereg_amendment_v1_1.json` | `1ed54bd8dabece74ee151de8b616a5e19f1686a0f1386db4d7e874121dae4cad` |
| `prereg_pcwsc_v1.json` | `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19` |
| `test_pcwsc.py` | `44e6e21e826e4e4eae3c198db78028396628a98ec2cd9938c453935e83603b9f` |
