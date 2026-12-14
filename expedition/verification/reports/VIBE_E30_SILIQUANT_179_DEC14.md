# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#179` (`VIBE-E30`)

- **Target PR:** [`Moissanite-Labs/siliquant#179`](https://github.com/Moissanite-Labs/siliquant/pull/179) (`feat/siligoedel-v32-pcwsc-lora-schmitt` -> `main@065718fc48e6f0ecc0bd0b6cc5bf6a578a65fe69`, `1` commit, `11` added files under `studies/siligoedel-v32-pcwsc-lora-schmitt/`, `+8,612` additions / `0` deletions, `360,768 B` total)
- **Audited PR Commit:** `4d55afda1aadf20e9ce8a4f46aa42a13f93e4f32` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `WEIGHTS=0`, `WC_PRIV=0`; all `11/11` PR files git-blob-SHA verified bit-exact against GitHub PR files API)
- **Hugging Face Fail-Closed Check:** Confirmed clean fail-closed `NO-GO` — neither `ahrazzle/SiliGoedel-V3.2` nor `ahrazzle/siligoedel-v3-2-staging` exists on Hugging Face (`hf models info` returns `Model ... not found` for both; public `https://huggingface.co/api/models?author=ahrazzle` lists `57` models containing only `ahrazzle/SiliGoedel-V3` and `ahrazzle/SiliGoedel-V3.1`; unauthenticated HTTPS returns `401`).
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded `6,101 B` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `81.8s` [`04:23:23.635Z`–`04:24:45.392Z`], `steps=5`, `336,788` input / `205,312` cached / `6,872` output tokens, `cost_usd=0.0`, `21` unique `file_system.read_file` tool calls reading all `12/12` snapshot files [`8,638` lines] end-to-end with `0` lines skipped)
- **Snapshot Lifecycle:** Exported exact `4d55afda1aadf20e9ce8a4f46aa42a13f93e4f32` PR tree (`11` added files + `PR_179_BODY.md`, `12` files / `364,515 B` total) into `$HOME/.cache/aletheia-snaps/siligoedel_v32_nogo_audit/` (`chmod -R a-w`); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and empty parent `$HOME/.cache/aletheia-snaps/` removed via `rmdir` (verified absent). Zero edits to local `siliquant` checkout (`git status --porcelain` empty, `HEAD=a932382d3e77381f543d88db6f80d6d8c3da34d6`).
- **Live GitHub CI (`gh pr checks 179 --repo Moissanite-Labs/siliquant`):** **11/11 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `CI/cpu-parity-and-hygiene` (`3.11`/`3.12`/`3.13`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `site hub check/hub-check`, and `3` sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded + `1` mech], **`5` info** [`4` blinded + `1` mech]; PR `#179` is an honest, mathematically sound, fail-closed `NO-GO` study and is merge-safe as-is, with four minor oracle-alignment / experimental-confound / CI-wiring polish items noted).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `3` minors, `4` info; all `12/12` snapshot files read completely end-to-end via `21` unique `file_system.read_file` calls, `0` bash/write calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, `<250 MiB` RAM)

Executed on an isolated temporary writable copy (`tempfile.TemporaryDirectory`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, peak child RSS **`34.40 MiB`**, well under the `<250 MiB` cap):

- **Git-Blob-SHA Parity (`11/11` PR Files):** Every file in `4d55afda1aadf20e9ce8a4f46aa42a13f93e4f32` matched GitHub's PR files API `sha` bit-for-bit (`0` mismatches):
  - `SHA256SUMS` (`e84fe4980be74af5c8173f72953370dff3d595bc`, `914 B`)
  - `STUDY.md` (`f2aaa6c47f916251d2803991e926e45e746275a9`, `12,757 B`)
  - `check.sh` (`2c2e2aaa32e62c9e99c401a0294327ac54ab6032`, `1,994 B`)
  - `grade_v32_receipts.py` (`e4685447a0927780ccf2d8843b1f3946ad43a778`, `23,022 B`)
  - `receipts/STAGE1_VERDICT.json` (`dfdff30ccd8f0fefa870dfcc961a51a181c19fdd`, `6,872 B`)
  - `receipts/a100_head_to_head_telemetry.json` (`0e8a75da588433eddce3b3f25cb43cd3c7d5ccca`, `28,009 B`)
  - `receipts/lean_eval_80_report.json` (`4b75a9b1977ad115f7a7d2ad9ed72f1c616a52b7`, `32,842 B`)
  - `receipts/track2_cloud_telemetry.json` (`e4cad10eda0673b115685eb97e8c98ec838dd4fb`, `5,532 B`)
  - `run_v32_track2_build_eval.py` (`b4af8a5a26a3b10b8b630366d77a033410a3a77d`, `77,450 B`)
  - `siligoedel_v32_core.py` (`a35c4fc8aab6e5f5bb52e0c40964e06bc50d9748`, `149,531 B`)
  - `verify_study_cpu.py` (`01b8f1526d4d6caa42fb7c6224e2e384531f0f4b`, `21,845 B`)
- **`SHA256SUMS` & Self-Seals:** `sha256sum -c SHA256SUMS` returned **`10/10 OK`** (`RC=0`). All `4/4` JSON receipts self-seal bit-exact (`ensure_ascii=False`, sorted keys, compact separators, `allow_nan=False`), and all `3/3` cross-file SHA-256 links inside `STAGE1_VERDICT.json` match:
  - `STAGE1_VERDICT.json`: `73b8887eac6c816f596cc5a7323a7055e342d83349813ef0d8891065cc005d98`
  - `a100_head_to_head_telemetry.json`: `c28c679cf0fa5bcdc64f824ba2e39dac772267de15f1a063453d29a29f875df4`
  - `lean_eval_80_report.json`: `fb3f68a16238dffafdf9388e6fbf8d5669cd940032e80b6c3cbc544c159f8126`
  - `track2_cloud_telemetry.json`: `dc23b4da0b45b9805356d90080c91fdaa401f7e819467443d5ff3892b3f0b460`
- **3-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_study_cpu.py`: `RC=0`, byte-identical `536 B` stdout, `0/0/0 B` stderr, `SHA-256 = 7c3aa22e4a35eefe0be4bafc06c9ad17fa5e813430e4db8347c279775e230501` (`"overall_pass": true`, `"decision": "NO_GO"`, `"go_publish_hf": false`).
  - `verify_study_cpu.py --run-mutants`: `RC=0`, byte-identical `254 B` stdout, `0/0/0 B` stderr, `SHA-256 = 5ba68e6ae556444493520fc51dd8131700e9924be1254b6f08280605474c1196` (**`6/6`** mutants killed: `mutant_max_banned_zero`, `mutant_max_banned_negative`, `mutant_bad_thresholds`, `mutant_tampered_go_flag`, `mutant_resealed_axiom_violation`, `mutant_resealed_cold_reload_fail`).
  - `grade_v32_receipts.py --unit-selftest-only`: `RC=0`, byte-identical `79 B` stdout, `0/0/0 B` stderr, `SHA-256 = c1305287ae6657de1062d960caf5b7e192658c4e20d5dc965ebc51748aee54b9` (`gates=8/8, max_banned_guard=OK`).
  - Full `bash check.sh`: `RC=0`, `1,384 B` stdout, `0 B` stderr, `SYNTAX_AND_NO_BARE_ASSERT=PASS`, `SILIGOEDEL_V32_STUDY_CHECK=PASS`, `0` `__pycache__`/`.pyc` artifacts created.
- **Hygiene, Privacy, AST & NVML Disclaimer Scan (`11/11` PR Files + `PR_179_BODY.md` + Commit Message):**
  - `WEIGHTS=0`, `WC_PRIV=0`, `SYMLINKS=0`, `CRLF=0`, `AST_ASSERTS=0` (`0` `ast.Assert` nodes across all `4` Python files: `grade_v32_receipts.py` `549L`, `run_v32_track2_build_eval.py` `1,638L`, `siligoedel_v32_core.py` `3,530L`, `verify_study_cpu.py` `449L`).
  - `0` secrets/API tokens, `0` `/home/<user>` or `/Users/<user>` paths, `0` internal IDs (`EXP-*`, `SOP-*`, `LPI-*`, `WEAVE-*`, `AUDIT-*`, `CS-*`, `KG-*`, `VIBE-E*`, `Track S*`, `#7xxx`, `#45xx`), `0` reviewer/AI-vendor/CLI names (only upstream base architecture `Qwen3.5` in `siligoedel_v32_core.py:3,5,3418` for `PrincetonPLI/Goedel-Prover-V3`), `0` `TODO`/`FIXME`/`XXX`/`HACK`.
  - Verbatim NVML disclaimer (`"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."`) present in `STUDY.md:64`, `STAGE1_VERDICT.json` (`5` places: root + `4` arms), `a100_head_to_head_telemetry.json` (`5` places: root + `4` arms), `verify_study_cpu.py:30-33`, and `grade_v32_receipts.py`.

---

## 3. Findings & Nits (Blinded Reviewer + Independent Mechanical Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Blinded + Mech | `siligoedel_v32_core.py:317-323` vs `verify_study_cpu.py:101-107` | **Schmitt config validation bounds slightly looser in reference oracle:** `SchmittConfig.validate` requires `0 < theta_low`, `2 <= min_period`, `min_match >= 4`, `0.0 < penalty <= 50.0`, `max_banned >= 1`, whereas `ExactSchmittConfig.validate` accepts `0 <= theta_low`, `1 <= min_period`, `min_match >= 1`, `penalty > 0.0` (no upper bound). Shipped config (`4/8/3/12/10.0/4`) passes both and `grade_v32_receipts.py` directly tests core `SchmittConfig(max_banned=0/-1).validate()`, so zero receipt impact; aligning bounds tightens oracle fidelity. |
| **M2** | **minor** | Blinded + Mech | `siligoedel_v32_core.py:349-414` vs `verify_study_cpu.py:124-160` | **Multi-period Schmitt handling differs between core and CPU oracle:** Core `_find_active_periods` collects **all** active periods (`hits: list[int]`), uses `min(p, min_match)` when `require_full_period=False`, bans continuation tokens across every active period via FIFO `pop(0)`, and unions live `active_periods` in `get_banned_tokens()`; `ExactSchmittOracle` returns only the smallest period, uses `min_match` when `require_full_period=False`, and slices `banned[-max_banned:]`. Hysteresis transitions (`>= theta_high` latch, `< theta_low` release) and single-period behavior under shipped `require_full_period=True` match. |
| **M3** | **minor** | Blinded + Mech | `STUDY.md:46`, `run_v32_track2_build_eval.py:1335-1354`, `lean_eval_80_report.json` | **No zero-shot `Track2_ZeroShot` arm on `test_eval_80`:** Zero-shot `PC-WSC+DRQ` was evaluated on `p1..p6` (`3/6`) and surrogate NLL/KL (`1.065899`/`0.076899` Numina, `0.949718`/`0.070310` Pure-`Init`), not on the `80`-theorem `leanchecker --fresh` benchmark. Attributing the `8/20 -> 3/15` drop strictly to unmasked Pure-`Init` LoRA rests on `p1..p6` parity + surrogate KL + error-code/text forensics rather than a full zero-shot oracle arm. `STUDY.md:46` honestly scopes this as the next-iteration test, so non-blocking. |
| **M4** | **minor** | Mech | `.github/workflows/ci.yml` & PR `#179` file list | **Study `check.sh` not wired into GitHub Actions CI (and no `README.md` hub entry):** All `11/11` PR CI checks are GREEN, but none invoke `studies/siligoedel-v32-pcwsc-lora-schmitt/check.sh` (only CodeQL `Analyze (python)` scans the new `.py` files, and `site hub check/hub-check` passes because `site/build_hub.py:415` indexes only `studies/*/README.md`). Adding a lightweight workflow executing `check.sh` would enforce automated CI verification. |
| **I1** | **info** | Blinded | `receipts/track2_cloud_telemetry.json:26,30` | **Opaque cloud job IDs in public receipt:** `canceled_setup_job_id` (`6b1f5847cc12545d6567e0ac`) and `main_job_id` (`6b1f586c83f78225c4a3f2a8`) are committed for billing provenance. Not secrets/credentials; noted as optional provenance strings. |
| **I2** | **info** | Blinded | `receipts/track2_cloud_telemetry.json:103-142` | **LoRA `loss_last > loss_first` under time-capped early stop:** `stopped_by_time: true` (`607.14 s` vs `600 s` cap) with `loss_first = 0.15748` and `loss_last = 0.2014`, while `val_best_nll` improved monotonically (`1.095871 -> 1.051535 -> 1.046997`, `kept_by_val_gate: true`). Consistent with mini-batch variance + val-gated best-state restore; worth noting when reading LoRA convergence. |
| **I3** | **info** | Blinded + Mech | `run_v32_track2_build_eval.py:13` vs `track2_cloud_telemetry.json:11,93` | **Docstring VRAM figure reflects `keep_d4_packed=True`:** Line 13 cites *"holding the full 27B quantized model in `7.73 GiB` VRAM"*, whereas the committed run used `keep_d4_packed: false` (`model_vram_alloc_gib = 47.74`, `gpu_payload_gib = 6.7002`, `archive.gib = 7.9215`, `peak_vram_gib = 64.922`). Cosmetic only. |
| **I4** | **info** | Blinded + Mech | `PR_179_BODY.md:9,11,20` vs `STUDY.md:15,17,40` vs `lean_eval_80_report.json` | **Two distinct truncation metrics cleanly tracked, header abbreviated in PR body:** `STUDY.md` explicitly distinguishes `Truncated Rejections` (`189/320`, `truncated_rejected_count`) from `Truncated at 384-token generation cap` (`190/320`, `hit_384_token_cap`, where `1` length-384 `V3` output passed). `PR_179_BODY.md:9` shortens Table 1's header to `Truncated` (`189`) while bullet 1 cites `190 -> 216`. Both trace cleanly to the JSON; no numerical contradiction. |
| **I5** | **info** | Mech | `STUDY.md:44` vs `siligoedel_v32_core.py:3003`, `run_v32_track2_build_eval.py:721` | **Minor function-location phrasing & offline candidate transcript citations:** `STUDY.md:44` groups `build_pure_init_token_chunks` (`siligoedel_v32_core.py:3003`) and `train_k1_lora_multicorpus` (`run_v32_track2_build_eval.py:721`) under *"In `siligoedel_v32_core.py`, ..."*. The three lost greedy theorem IDs (`2b1896f6f2d0a03e`, `e98c63dacbe5e940`, `de66474040b24395`) are confirmed in `lean_eval_80_report.json` `pass1_lost_ids`, while their raw candidate JSONLs (SHA-256 sealed in `a100_head_to_head_telemetry.json`) are omitted to keep PR size compact. |

---

## 4. Digit-by-Digit Parity Matrix (`PR_179_BODY.md` vs `STUDY.md` vs Sealed JSONs)

| Metric / Claim | Sealed JSON / Independent Recomputation | `STUDY.md` | `PR_179_BODY.md` | Status |
| :--- | :--- | :---: | :---: | :---: |
| `V3` Baseline (`Arm_V3_Base`, `test_eval_80`, `k=4`) | `Pass@1 8/80` (`10.00%`), `Pass@4 20/80` (`25.00%`), `30/320` verif, `21` loops, `189` trunc rej / `190` cap hits, `284.62` mean tok (`91,080/320`), `p1..p6 3/6` | Exact | Exact (`I4`) | EXACT |
| `V3.1` Anchor (`Arm_T1_V3_Schmitt`, `test_eval_80`, `k=4`) | `Pass@1 8/80` (`10.00%`), `Pass@4 20/80` (`25.00%`), `30/320` verif, `15` loops (`-28.57%`), `185` trunc rej / `186` cap hits, `283.07` mean tok (`90,583/320`), `p1..p6 3/6` | Exact | Exact | EXACT |
| Track 2 LoRA (`Arm_T2_LoRA`) | `Pass@1 3/80` (`3.75%`), `Pass@4 15/80` (`18.75%`), `23/320` verif, `14` loops, `216` trunc rej & cap hits, `316.73` mean tok (`101,352/320`), `p1..p6 3/6` | Exact | Exact | EXACT |
| Track 2 + Schmitt (`Arm_T2_LoRA_Schmitt`) | `Pass@1 3/80` (`3.75%`), `Pass@4 15/80` (`18.75%`), `23/320` verif, `8` loops (`-42.86%` rel, `-61.90%` vs V3), `210` trunc rej & cap hits, `312.92` mean tok (`100,134/320`), `p1..p6 3/6` | Exact | Exact | EXACT |
| Exact two-sided McNemar vs `V3.1` | `Pass@1`: `+1` (`2acdcb30d0c2c3ba`) / `-6`, `p = 2*(1+7)/128 = 0.125`; `Pass@4`: `+4/-9`, `p = 2*1093/8192 = 0.2668457031` (`0.2668457`) | Exact | — | EXACT |
| Out-of-checkpoint Schmitt replication | `12/12` intervened on `base_gen_tokens == 384`, `16` latches, `93` steps, `1,218` tokens saved (`101,352 -> 100,134`), `0/23` FP, `p1..p6` bit-exact strings, wall `785.69 s` vs `787.64 s` | Exact | Exact | EXACT |
| Surrogate NLL & Top-64 KL (`Numina` & Pure-`Init`) | Numina NLL `1.011116` vs BF16 `1.035945` (`-0.024829`), Pure-`Init` NLL `0.920573` vs BF16 `0.934498` (`-0.013925`); ZS KL `0.387614/0.076899 = 5.0406x`; LoRA KL `0.154938/0.065060 = 2.3815x` | Exact | Exact | EXACT |
| Causal error-code & text forensics (`V3 -> T2`) | `\ndef `/` \nprivate `: `191 -> 253` (`59.7% -> 79.1%`, `+62` / `+19.4 pp`); `ERR_BANNED_SECONDARY_DECL 11 -> 22`; `ERR_STATEMENT_TAMPERED 154 -> 186`; `ERR_LEAN_TYPECHECK 93 -> 68`; `ERR_LEAN_SYNTAX 28 -> 19` | Exact | Exact | EXACT |
| Archive, VRAM, cold reload & cloud spend | `8,505,647,360 B = 7.9215 GiB` (`6.7002` GPU + `1.2211` CPU, `2.5299 bpw`, `max_lattice_rt_err = 0.0`); cold reload `delta_max_abs = 0.0`, `logits_sha256 = 886117b672bbd75f...`; peak VRAM `64.922 GiB` (`14.328 GiB` headroom); `4,225 s / 3600 * $2.50 = $2.934 <= $3.50` | Exact | Exact | EXACT |
| 10 Hz NVML telemetry (`4` arms + disclaimer) | `V3`: `328.59 W`, `2.9064 J/tok`, `0.3441 tok/J`, `73.5324 Wh`, `71.0/61.4 C`, `8,039` (`9.98 Hz`); `V3.1`: `319.38 W`, `2.8308`, `0.3533`, `71.2290 Wh`, `64.0/52.8 C`, `8,014`; `T2`: `327.77 W`, `2.5409`, `0.3936`, `71.5350 Wh`, `67.0/60.7 C`, `7,849`; `T2+S`: `327.47 W`, `2.5758`, `0.3882`, `71.6457 Wh`, `67.0/60.2 C`, `7,870`; verbatim disclaimer in all arms & `STUDY.md` | Exact | — | EXACT |

---

## 5. Blinded Reviewer Raw Summary Excerpt (`vibe/mistral-large-4-0`)

> **Verdict: PASS_WITH_NITS** — Blockers: 0, Majors: 0, Minors: 3, Info: 4
>
> All 12 files read completely, 0 lines skipped (`21` unique `file_system.read_file` calls, `0` bash/write calls).
>
> No blockers or majors found. No secrets, tokens, home-directory paths, weight binaries, or debug markers in any of the 12 files; `SHA256SUMS` covers exactly the 10 study files (`WEIGHTS=0` claim holds). The `NO_GO` is logically sound and honestly scoped; the prefix re-echo mechanism is directly evidenced by code (`build_pure_init_token_chunks` packs raw `context_trimmed` + theorem with unmasked KL over all tokens) and by error-code deltas; the out-of-checkpoint Schmitt replication is methodologically sound.
