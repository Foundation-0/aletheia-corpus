# Receipt: `EXP-WC-SPEC-R05-STAGE4-CISPO-BBP` — `Foundation-0/wc-spec` Round 05 Push-First Synthesis

- **Timestamp (UTC):** `2026-12-03 21:39Z`
- **Agent / Execution Policy:** `spec-r5-h200-push` (`0` local GPU usage, `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, isolated clone deleted `SNAP_GONE=1`, `0` diff on `experiments/round_01..04/`, `0` secrets)
- **Repository & Push Target:** `Foundation-0/wc-spec` (`isPrivate = true`, push-first `[PRE-AUDIT / TEAM-OPEN]` -> `origin/main`)
- **Commits Pushed (`a215674..b16cec8`):**
  - Preregistration lock commit: `d99bf97d857e9ac6dc6463d62877349b5924d56c` (`PREREGISTRATION.md` `sha256:7c8090309e0f2ebd08b186b89511e161129ec31314de000f473024e9384606de`)
  - Final Round-05 data/code/report commit: **`b16cec8223d51e5831a23b688dc70f1472bb2a13`**
- **Issue `#1` Signpost (`@43therean`):** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7393104260`

---

## 1. Headline Live Lean `4.36.0` Results (`n = 120` Unseen Pure-`Init` Theorems, `fp = 5cf85359...`)

| Metric | Round 03 | Round 04 | **Round 05 (`sft_fallback`)** | Paired McNemar vs R03 (`p2`) | Paired McNemar vs R04 (`p2`) |
|---|---:|---:|---:|---|---|
| **Matched `1`-Turn `pass@1`** (`DeepSeek-V4.1-Flash = 50/120`) | `40/120` (`33.3%`) | `38/120` (`31.7%`) | **`54/120` (`45.0%`, `+4` vs `DeepSeek-V4.1-Flash`!)** | `+14` (`+26/-12`, `p=0.0336`) | `+16` (`+22/-6`, `p=0.0037`) |
| **`pass@4` (`T=0.7`, `4` samples)** | `44/120` (`36.7%`) | `51/120` (`42.5%`) | **`69/120` (`57.5%`)** | `+25` (`+28/-3`, `p=5e-6`) | `+18` (`+22/-4`, `p=0.00053`) |
| **`2`-Turn `K=2 REPL` (`+19` rescued)** | `53/120` (`44.2%`) | `48/120` (`40.0%`) | **`73/120` (`60.8%`)** | `+20` (`+27/-7`, `p=0.00082`) | `+25` (`+27/-2`, `p=2e-6`) |
| **Combined `p@4 \| K=2` Union** | `55/120` (`45.8%`) | `60/120` (`50.0%`) | **`80/120` (`66.7%`)** | `+25` (`+27/-2`, `p=2e-6`) | `+20` (`+22/-2`, `p=3.6e-5`) |

- **By Tier (`p@1 / p@4 / K=2 / Union`, out of `30` each):**
  - `T1`: **`15 / 17 / 18 / 18`** (`60.0%`)
  - `T2`: **`9 / 12 / 10 / 12`** (`40.0%`; `t2_int_quad_nonneg = 6/6 p@1`, `t2_qrat_add_comm = 6/6 p@4`)
  - `T3`: **`15 / 22 / 22 / 27`** (`90.0%`; `+3` above R03's peak `24/30`, `+10` over R04 `p=0.0129`)
  - `T4`: **`15 / 18 / 23 / 23`** (`76.7%`; `t4_shear_det_invariant` unlocked `0/6 -> 5/6` K=2)
- **By Seed (`p@1 / p@4 / K=2 / Union`, out of `40` each):** `42`: `22 / 23 / 28 / 28`, `1337`: `16 / 23 / 21 / 25`, `2026`: `16 / 23 / 24 / 27`.

---

## 2. Live `CISPO`, `G10_BBP`, `Riccati 2048`, & Spend Accounting

- **Live `CISPO` (`G6 PASS`):** `8/8` live online `CISPO` steps (`2` epochs, `12` active groups: `7 T2 + 5 T3`, `31/112` verified, `12/12` `C_max = 0.50 < 0.80` verified dominance, `0` zero-escape breaches). Protected-token entropy stayed strictly healthy throughout (`min = 0.17625 > 0.05`, `mean = 0.22700`, range `[0.17625, 0.27002]`, `0` `HALT_GOODHART`, `0` alarms), with live `GRPO` dead-zone gradient rescue up to `3.76%` (`max_kl = 0.15210`, `peak_vram = 76.665 GB`). Post-CISPO val `9/30` (`T3: 5->6`, `T2: 5->3`) vs SFT val `10/30` cleanly triggered locked zero-test-peeking `sft_fallback`.
- **Live `G10_BBP` (`bbp_early_stop.py`):** `9` checkpoints logged across `5` layers (`L15..L55`, steps `15..119`; step `80` `0.518454` & step `119` `0.512817` live-reverified from saved `.safetensors`). Real LoRA calibration finding: default synthetic `stop_rel_drop=0.08` signaled at step `80` (`val = 5/30`), whereas continuing in calibration mode doubled held-out val to `10/30` at step `119`.
- **Valid `2048`-Tok Riccati (`G7 PASS`):** `0` prompt truncations (`h0_max = 1,756 <= 2,048`), `47/66` (`71.2%`) measured non-`k=1` transitions contractive (`mean_rho_hat_measured_non_k1 = 0.42174 < 0.618`), `P390` `0/546` verified FP.
- **Precision & Honest Gate Disclosures (`8/10 PASS`, `2/10` Honest `FAIL`):**
  - `G1, G2, G3, G4, G6, G7, G8 (allow_tf32=False), G10`: **`PASS`**.
  - **`G5 FAIL` (VRAM Headroom Only):** FP64 `GaugeWhitenedActGRA` geometry (`qr <= 7.30e-08`, `leak <= 1.12e-08`) & NVML (`3,510/3,510`, `telemetry_complete=True`) PASSED, while Phase-C `bs=10/3` eval peak reached `91.925 GB` -> **`48.476 GB <= 50.0 GB`** free headroom.
  - **`G9 FAIL_SPEND` (Combined Wall Time Only):** Combined Modal `1x H200` spend across Container 1 (`ap-DZM9qLXBAELBjOleQcOtVN`, `4,015.0s`, `$5.0634` — SFT + BBP + teardown bug fix) + Container 2 (`ap-wBvJzCttf1Xtps7D27essM`, `1,767.32s`, `$2.2288` — fixed-entropy live `CISPO` + full `120`-task eval) = **`$7.2921 <= $7.50` USD PASS**, combined wall **`5,782.32s` (`96.37 min > 95.0 min` cap)** -> honest `FAIL_SPEND` despite crushing all efficacy targets (`54 > 50`, `69 > 55`, `80 >= 75`).
- **Adapters (Volume Only, `WEIGHTS=0` in Git):** `wc-spec-scale-cache:/stage3_runs/round_05_stage4_cispo_bbp/{sft_step80_adapter,sft_adapter,cispo_adapter}`.

---

## 3. Verification Receipts (`0` Findings Across All Gates)

- **Local CPU Lean `4.36.0` + `leanchecker --fresh` Parity (`G3`):** `198/198` (`100.0%`) claimed solved proofs independently replayed locally + verified by `leanchecker --fresh` (`RC=0`), `198/198` `P385` zero-escape, `0` forbidden axioms (`{propext: 198, Quot.sound: 188}`), `0` `grind`, `100.0%` exact task-ID match (`pass@1=54`, `pass@4=69`, `K=2=73`, `union=80`).
- **`3x -I -B` Bit-Identical Parity (`verify.py`):** `-I -B`, `-I -O -B`, and `-I -B -W error` bit-identical (`sha256:f18458ca38a36323485e0af8dd3027590974251d808992ab1580e557578ae55e`, `24/24` R5 negative controls, live R5 suites `14/14 + 18/18 + 6/6 + 7/7`, `wall_s=1.612s`, `max_rss_kb=26516` on `stderr`).
- **`aletheia mutate --max-mutants 0` (`verify.py` via `test_round5.py`):** **`102/102 = 100.0%` killed** (`0` survived, `null_mutant=passed`, `truncated=False`).
- **`aletheia audit-check --safety-scan --include-host-hygiene --prereg-check --plan-commit d99bf97... --data-commit HEAD --scripts verify.py test_round5.py --strict-ancestors`:** **`PASS` (`0` findings)** on `round_05_stage4_cispo_bbp/` (`7` files, `r4=2/2`, `PYCACHE=0`, `bare_assert=0`), `experiments/INDEX.md`, and `README.md`.
- **Regression & Readiness:** `round_03/verify.py` PASS, `round_04/verify.py` PASS, `scripts/check_submission_readiness.py` PASS (`0` errors, `weights_in_git=0`), `DIFF_R14=0`, `SNAP_GONE=1`.
- **Artifact Digests:**
  - `PREREGISTRATION.md`: `7c8090309e0f2ebd08b186b89511e161129ec31314de000f473024e9384606de`
  - `modal_raw.json` (`428,043 B`): `9c54742cc30f30c379dbfe85aeb42dca4813911af9782fd4bee475fe26908b9e`
  - `results.json` (`51,313 B`): `88626d13e64206eb7e67c8fbe2964973a4b6376bc4ab1f82033899cacbd99895`
