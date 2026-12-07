# Track S175e (`EXP-Q55e`) — Multi-Step Horizon Scaling + GSM8K OOD Transfer of Zero-Backprop `B2_MidStack_P216` `LoRA-ES` on `28/28L` `Qwen2.5-1.5B-Siliquant-A16-BlockH4` — Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S175E` / `EXP-Q55e` / `PREREG-W22-MIDSTACK-SCALE` (`SHA-256: 8b656ef3d010dbedea9e02cdc1418109e380289e1e1eb0d4647355e9e628c52e`)
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_SELECTIVE`** (`passed=['KG-S1']`, `killed=['KG-S2']`)
- **Hardware & Governance:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`8192 MiB`), overall peak VRAM **`5304.0 MiB`** (`5.18 GiB`, alloc `4324.0 MiB`), wall-clock **`580.4 s`** (`9.67 min`, `within_12min_budget=True`), `0 B` backprop, `0` SECDED syndromes across `81,887,232` `A_16` blocks (pre & post), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: 518f64f5a418df57e70f540523d898f36765d983774cc420962c1a9ad76117c3`)
- **Replication Anchor (vs `S175d`):** **`REPLICATED`** — `B0` `|dGT_NLL| = 0.00e+00`, `|dPass| = 0.00e+00`, `|dWT2| = 0.00e+00`; `M1` per-seed `|dGT_NLL|` = `s1751: 0.00e+00`, `s1752: 0.00e+00`, `s1753: 0.00e+00`

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Gate | Preregistered Criterion | Measured Live Outcome | Verdict |
|---|---|---|---|
| **`KG-S1`** (Scaling Gain) | `M2_20step` beats `M1_5step` AND `B0` on held-out `128`-item GT NLL on `3/3` seeds, item 95% CI `> 0` for both, mean Pass@1 `> 8.91%`, every-seed WT2 drift `<= +0.15`, `< 6.5 GiB`, `0` SECDED, `<= 12 min` | `M2` vs `B0`: `+0.1102` (95% CI `[+0.0833, +0.1382]`, `p_perm=9.999e-05`), `3/3` seeds; `M2` vs `M1`: `+0.0514` (95% CI `[+0.0345, +0.0687]`, `p_perm=9.999e-05`), `3/3` seeds; Pass@1 `M2` `13.54%` (`M1` `9.11%`, `B0` `7.03%`); max-seed WT2 drift `+0.0776` | **`PASS`** |
| **`KG-S2`** (OOD Non-Regression) | On `64` unseen Python-verified GSM8K items: `M2` gold-NLL item CI upper `>= 0` (no significant regression), CI lower `> -0.02`, direct Pass@1 `>= B0 - 2/64` | `B0 - M2` gold NLL: `-0.0450` (95% CI `[-0.0552, -0.0354]`, `p_perm=9.999e-05`); direct Pass@1 `M2` `9.90%` vs `B0` `7.81%`; transfer class **`DEGRADES`** | **`KILL_FALSIFIED`** |

---

## 2. Held-Out Countdown, WikiText-2 & GSM8K OOD Comparison (`n = 3` seeds, means)

| Arm | ES Updates | Countdown Pass@1 | Verifier Rew | GT NLL | WT2 NLL (drift) | GSM8K Gold NLL | GSM8K Direct Pass@1 | Cal NLL | `Delta_W` RMS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`B0_Base_1p5B`** | `0` | `7.03%` | `0.3434` | `0.5341` | `2.6423` (`+0.0000`) | `0.6420` | `7.81%` | `0.6212` | `0` |
| **`M1_5step`** | `4` | `9.11%` | `0.3638` | `0.4753` | `2.6757` (`+0.0335`) | `0.6577` | `9.38%` | `0.5322` | `0.0040` |
| **`M2_20step`** | `20` | `13.54%` | `0.3841` | `0.4239` | `2.7116` (`+0.0693`) | `0.6870` | `9.90%` | `0.4444` | `0.0058` |

- **Pinned `S175d` `B2` (5 seeds):** GT NLL `0.4722`, Pass@1 `8.91%`, WT2 `2.6767`.
- **`M1` vs `B0` (Countdown GT NLL):** `+0.0588` (95% CI `[+0.0464, +0.0713]`, `p_perm=9.999e-05`); **`M1` vs `B0` (GSM8K gold NLL):** `-0.0158` (95% CI `[-0.0220, -0.0095]`, `p_perm=9.999e-05`); **`M2` vs `B0` Countdown Pass@1 items:** `+0.0651` (95% CI `[+0.0130, +0.1172]`, `p_perm=0.0185`); **`M2` vs `B0` GSM8K direct Pass@1 items:** `+0.0208` (95% CI `[-0.0104, +0.0521]`, `p_perm=0.3611`).
- **Seed-level exact one-sided sign-flip (`n = 3`, min attainable `p = 0.125`):** `M2` vs `M1` `p = 0.1250`, `M2` vs `B0` `p = 0.1250`.
- **OOD slice provenance:** `openai/gsm8k` `main/test` (`1319` rows, `1108` eligible after exact Python re-evaluation of every `<<expr=value>>` annotation), `64` selected with seed `175005` (`selection_sha256: e7e7400bf429fb70c3eaeac9efe7cd49b31637c9e2a0044170afbee3eab3b05f`, `187` annotations verified), zero use during ES / clamp / seed selection.

---

## 3. Per-Seed Results

| Arm | Seed | Pass@1 | Rew | GT NLL (dB0) | WT2 (dB0) | GSM8K NLL | GSM8K Pass@1 | Cal NLL | Prompt KL | Accepted | Rollbacks | Evals | Train (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `M1_5step` | `1751` | `7.03%` | `0.3551` | `0.4750` (`-0.0591`) | `2.6688` (`+0.0266`) | `0.6558` | `12.50%` | `0.5224` | `0.0254` | `4/4` | `0` | `53` | `33.3` |
| `M1_5step` | `1752` | `10.94%` | `0.3709` | `0.4821` (`-0.0520`) | `2.7010` (`+0.0587`) | `0.6487` | `9.38%` | `0.5352` | `0.0182` | `4/4` | `0` | `53` | `33.2` |
| `M1_5step` | `1753` | `9.38%` | `0.3652` | `0.4687` (`-0.0654`) | `2.6573` (`+0.0150`) | `0.6687` | `6.25%` | `0.5390` | `0.0257` | `4/4` | `0` | `53` | `33.3` |
| `M2_20step` | `1751` | `14.84%` | `0.3810` | `0.4238` (`-0.1103`) | `2.7059` (`+0.0636`) | `0.6931` | `7.81%` | `0.4197` | `0.0657` | `18/20` | `0` | `264` | `166.1` |
| `M2_20step` | `1752` | `8.59%` | `0.3610` | `0.4379` (`-0.0962`) | `2.7090` (`+0.0668`) | `0.6562` | `9.38%` | `0.4754` | `0.0240` | `20/20` | `1` | `261` | `163.7` |
| `M2_20step` | `1753` | `17.19%` | `0.4104` | `0.4099` (`-0.1242`) | `2.7199` (`+0.0776`) | `0.7117` | `12.50%` | `0.4380` | `0.0513` | `20/20` | `0` | `262` | `166.1` |

---

## 4. PIWL-Style Trust-Clamp Log (cal_ds + WT2-validation only)

| Seed | t | Action | Cal NLL | WT2-val Drift | Train GT NLL | Prompt KL | eta scale | Best t after |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `1751` | `0` | `RECORD_ONLY` | `0.6212` | `+0.0000` | `0.0000` | `0.0000` | `1.0` | `0` |
| `1751` | `4` | `RECORD_ONLY` | `0.5224` | `+0.0218` | `0.4962` | `0.0254` | `1.0` | `4` |
| `1751` | `8` | `ACCEPT` | `0.4592` | `+0.0249` | `0.4085` | `0.0613` | `1.0` | `8` |
| `1751` | `12` | `ACCEPT` | `0.4287` | `+0.0357` | `0.3638` | `0.0636` | `1.0` | `12` |
| `1751` | `16` | `ACCEPT` | `0.4310` | `+0.0506` | `0.3351` | `0.0664` | `1.0` | `12` |
| `1751` | `20` | `ACCEPT` | `0.4197` | `+0.0516` | `0.3240` | `0.0657` | `1.0` | `20` |
| `1752` | `0` | `RECORD_ONLY` | `0.6212` | `+0.0000` | `0.0000` | `0.0000` | `1.0` | `0` |
| `1752` | `4` | `RECORD_ONLY` | `0.5352` | `+0.0550` | `0.5102` | `0.0182` | `1.0` | `4` |
| `1752` | `8` | `ROLLBACK` -> t=4 | `0.4646` | `+0.1174` | `0.4070` | `0.0407` | `1.0` | `4` |
| `1752` | `12` | `ACCEPT` | `0.5107` | `+0.0687` | `0.4772` | `0.0218` | `0.5` | `12` |
| `1752` | `16` | `ACCEPT` | `0.4861` | `+0.0666` | `0.4425` | `0.0237` | `0.5` | `16` |
| `1752` | `20` | `ACCEPT` | `0.4754` | `+0.0687` | `0.4304` | `0.0240` | `0.5` | `20` |
| `1753` | `0` | `RECORD_ONLY` | `0.6212` | `+0.0000` | `0.0000` | `0.0000` | `1.0` | `0` |
| `1753` | `4` | `RECORD_ONLY` | `0.5390` | `+0.0376` | `0.4885` | `0.0257` | `1.0` | `4` |
| `1753` | `8` | `ACCEPT` | `0.4596` | `+0.0515` | `0.3992` | `0.0482` | `1.0` | `8` |
| `1753` | `12` | `ACCEPT` | `0.4638` | `+0.0621` | `0.3607` | `0.0540` | `1.0` | `8` |
| `1753` | `16` | `ACCEPT` | `0.4448` | `+0.0626` | `0.3414` | `0.0536` | `1.0` | `16` |
| `1753` | `20` | `ACCEPT` | `0.4380` | `+0.0627` | `0.3223` | `0.0513` | `1.0` | `20` |

---

## 5. Staged Adapter (`SOP-13` Prep, Outside `expedition/`, No Upload)

- **Path:** `hf-releases/staging-s175e-midstack-lora-es/adapter.safetensors` (home-relative, outside `expedition/`) (+ `adapter_receipt.json`, `receipt_sha256: 9b567b45dd9892298981bcc32c2b5f02f4aac527860dcc63db2bcf092e6cc319`)
- **Selected seed:** `1751` (min final cal_ds GT NLL (disjoint cal split)); **SHA-256:** `a355379e0609cfa103ab28bfc47df8540474a96dc20fc2ae8a90ab692cfad210` (`4,373,312` B, `112` tensors, `1,089,536` FP32 params = fused rank-8 `lora_A = [A0 + dA ; dA]`, `lora_B = [dB , B0]`, scale `1/sqrt(8)`).
- **Verification:** bitwise reload round-trip `True`, reloaded cal NLL parity `0.00e+00` (`<= 1e-5`); `upload_authorized = False` (awaiting Stage-2 external audit).

---

## 6. Pinned Provenance (`SHA-256` Verified on Disk)

- `portal216_dossier`: `867449dc2a803ed151162f5c0d5e0a2fef2e8d9f616e276d8bbc22b3bde26757`
- `portal216_interpose`: `01bf381dfc570ecae60f91a0d6931f4eff8923d8e7dfb7c42ddafe43e635f85e`
- `s175c_stage1_verdict`: `0a6e7bd8ae33e5e4ab48d121de3e6534d69485029b7fa60edb950ab762565ff5`
- `s175d_bench_script`: `d7f7822c9eab0a8bf5857bf2240acb72241007429e536359b5955f4c4a6e7863`
- `s175d_prereg`: `9851ce4a669309e896c6d960b305319afc8146597ba8bcf4efdebfcfd151132b`
- `s175d_stage1_verdict`: `9f2fb3269d2f8f0386d4718ae2bd17400fe19119df997fa818516f25bd7439e9`
- `s175d_test_script`: `fbc15edbcf99e44149f82efd94902d844b564d5acd89441f44160c8a612334fa`
- `siliquant_1p5b_receipt`: `65f5628258929fbbdecab38a7c861d0f7a863ddb6a315e929741faa9d59744f9`
- `gsm8k_main_test_parquet`: `ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59`
- `model_safetensors_1p5b_siliquant`: `3dce94e402ce4a23c36a47d0a1187b5f7242ddb5c87a09d27925c048822d97a4`
- `wikitext2_raw_test_parquet`: `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91`
- `wikitext2_raw_validation_parquet`: `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c`

---

## 7. Law-4 Forensic Analysis (Hand-Written After Adjudication; Numbers Taken Verbatim From `STAGE1_VERDICT.json`)

- **Replication anchor is exact, not approximate.** `B0` reproduces `S175d` bit-for-bit (`0.534099561162293` GT NLL, `7.03%`, `2.64225` WT2), and the `M1` snapshot after update 4 reproduces the `S175d` `B2` per-seed GT NLL with `|d| = 0.0` on all three seeds (`0.4750 / 0.4821 / 0.4687`). This confirms the nested-horizon design: `M2` is literally the `S175d` trajectory continued for 16 more updates, so `M2 - M1` isolates the effect of horizon alone.
- **`KG-S1 = PASS`: in-distribution scaling is real and large.** Going from 4 to 20 ES updates lowers held-out Countdown GT NLL from `0.4753` to **`0.4239`** (`M1 - M2 = +0.0514` nats, item CI `[+0.0345, +0.0687]`, `3/3` seeds) and from `B0` by **`+0.1102`** nats (CI `[+0.0833, +0.1382]`). Mean Pass@1 rises to **`13.54%`** (`B0` `7.03%`, `M1` `9.11%`, `S175d` `B2` `8.91%`), so the `>= 10.5%` stretch target is met. The item-level Pass@1 CI against `B0` is positive (`[+0.013, +0.117]`), but the gain is uneven across seeds: `s1752` goes *down* from `10.94%` (`M1`) to `8.59%` (`M2`), while `s1751` reaches `14.84%` and `s1753` reaches `17.19%`. All runs stayed in budget: peak `5304 MiB`, `580.4 s`, max-seed WT2 drift `+0.0776 <= 0.15`, `0` SECDED. **Caveat:** with `n = 3` seeds the exact seed-level sign-flip `p` cannot go below `0.125`, so the item-level CIs carry the statistical weight here.
- **`KG-S2 = KILL_FALSIFIED`: the gains do not transfer, and the OOD harm grows with horizon.** On the `64` unseen, Python-verified GSM8K items, gold-rationale NLL gets worse as training continues: `B0 0.6420` -> `M1 0.6577` (`-0.0158`, CI `[-0.0220, -0.0095]`, already significant at the `S175d` horizon) -> `M2 0.6870` (`-0.0450`, CI `[-0.0552, -0.0354]`). That breaks both the no-significant-regression condition and the `0.02` non-inferiority margin. Direct-answer GSM8K Pass@1 moves up slightly but not significantly (`7.81%` -> `9.90%`, CI `[-0.010, +0.052]`). Taken together: the adapter makes the model better at producing Countdown expressions, but it pulls the model's general arithmetic word-problem language away from the base. This is Countdown-specific specialization, not general reasoning transfer.
- **The trust clamp fired once, on the drift signal.** For `s1752`, WikiText-2-validation drift reached `+0.1174 > 0.10` at `t = 8`, which triggered a rollback to `t = 4` and halved eta. That seed then finished with the smallest OOD harm (`0.6562`), but also the smallest Countdown gain (`0.4379`), and it was the only seed whose Pass@1 fell versus `M1`. Its held-out WT2 drift (`+0.0668`) sits between the other two seeds (`+0.0636` and `+0.0776`). The cal NLL clamp (`+0.005` tolerance) never fired. The stopping signals used here (cal NLL on in-distribution items plus general-text drift) do not catch the OOD-arithmetic regression, which is the main methodological lesson of this run.
- **Staged adapter.** The adapter for `s1751` was selected on cal only (lowest final cal NLL `0.4197`) and staged under home-relative `hf-releases/staging-s175e-midstack-lora-es/` (`a355379e...`, `4,373,312` B, bitwise round-trip and cal-parity `0.0` verified, `upload_authorized = false`). Its own OOD GSM8K gold NLL is `0.6931` (vs `B0` `0.6420`), so any future model card must state that it is a **Countdown-specialized** sidecar with measured GSM8K language-modeling regression.
- **Clamp-log cosmetic note.** In Section 4, the `t = 0` rows show `Train GT NLL = 0.0000` and `Prompt KL = 0.0000` because those fields were not logged at `t = 0`. The real `t = 0` train GT NLL is `0.6192`, the first entry of each seed's `iter_train_gt_nll_curve`.
- **Stage-2 directions (`CS-06`).** (1) Add a disjoint *OOD-arithmetic* drift term to the clamp/fitness (for example, held-out GSM8K-train gold NLL as a KL-style guard) and test whether `KG-S1`-level Countdown gains can coexist with `KG-S2` non-regression. (2) Look for an early-stopping frontier between `t = 4` and `t = 20` on the Countdown-gain vs OOD-harm Pareto curve. (3) Evaluate chain-of-thought GSM8K Pass@1 (not just direct-answer) before any public release claim.
