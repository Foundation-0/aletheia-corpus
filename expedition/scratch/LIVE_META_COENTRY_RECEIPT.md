# Live Launch Receipt: Meta Co-Entry #2 (`Muse-Glimmer-30B` OrthTriad FT)

- **Date (UTC):** `2026-12-05T11:57:17Z`
- **Worker / Assignment:** `run-meta-coentry` (`#6608`, `$HOME/Projects/expedition/scratch/BRIEF_run_meta_coentry.md`)
- **Pre-Spend Audit Ref:** `council-halo-triad-r7` (`#6607`, `CLEAR_FOR_LIVE_SPEND`, `P0:0 | P1:0 | P2:6`)
- **Final Launch Status:** **`HALTED_FAIL_CLOSED (INFRA_AND_API_SURFACE_MISMATCH)`**
- **Live Spend USD:** **`$0.00`** vs **`$28.00`** hard cap (`$21.50` staged tranche target)
- **Remaining Meta Credit:** **`~$93.37`** intact (expires `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`; `0` API calls made in this run)
- **Meta API Active / Duplicate Jobs:** **`0`** (`network_calls=0`, `subprocess_invoked=false`, and `https://api.meta.ai/v1/fine_tuning/jobs` does not exist — `HTTP 404`)
- **Local GPU Usage:** **`0 MiB`** (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch checkpoints loaded on local RTX 3080)
- **H4 Zero-Claude:** **`PASS`** (`0` Claude/Anthropic calls or references)

---

## 1. Audited Repository & Credential Hygiene Verification

| Target | Branch | Verified HEAD SHA | Dirty Files | `__pycache__` | Notes |
| :--- | :--- | :--- | :---: | :---: | :--- |
| `$HOME/Projects/wc-opti` | `feat/orthtriad-qsi-gate-p441` | `b584848eadc6ea3a02f64f797787c8ecf9f68253` | `0` | `0` | Matches R7 audit; untouched |
| `$HOME/Projects/wc-spec` | `feat/orthtriad-oracle-lock-38thm` | `9d4545ec73c72c1c857d6196fffc82a9e7ecf6a7` | `0` | `0` | Hosts `scripts/launch_meta_ft_orthtriad.py`; untouched |
| `$HOME/Projects/wc-showcase` | `main` | `c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f` | `0` | `0` | Strictly untouched (`wc-showcase#1` not touched) |

- **Credential Path & Metadata Check (`stat` ONLY — `0` secret bytes read, printed, or logged):**
  - Audited key location: `$HOME/Documents/aletheia/setup/chabi/meta.txt` (`mode=0600`, `52 B`, symlink-free ancestors) and `$HOME/Documents/aletheia/setup/chabi/halo.txt` (`mode=0600`, `39 B`). *(Note: brief referenced `$HOME/Projects/expedition/chabi/meta.txt`, which does not exist; audited scripts resolve `$HOME/Documents/aletheia/setup/chabi/meta.txt`.)*

---

## 2. Exact Commands Executed (Redacted, Zero Secrets)

### 2.1 Zero-Spend Pre-Flight Dry-Runs (`$0.00`, Bit-Exact Match to R7 Audit)
```bash
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-spec/scripts/stage_meta_dec9_dryrun.py" --dry-run \
  > "$HOME/Projects/expedition/scratch/live_meta_coentry/stage_dryrun.json"

CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 \
  --config experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml \
  > "$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_sft.json"

CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 \
  --config experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml \
  > "$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_dpo.json"

CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --dry-run --max-budget-usd 28.00 \
  --config experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_muse_glimmer_30b.yaml \
  > "$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_grpo.json"
```
All `4/4` dry-runs exited `RC=0` with `$28.00` hard cap confirmed (`$21.50` staged total: SFT `$7.20`, DPO `$5.20`, Offline-GRPO `$5.50`, plus M1a/M1b `$3.60`), `h4_zero_claude=true`, `contraction_certified=true`, `bleed_lambda_q="0/1"`, `rho_inf_q="4/7"`, `halo_cli_on_local_path=false`, and SHA-256 digests bit-exact against `AUDIT_HALO_ORTHTRIAD_R7_DEC05.md`.

### 2.2 Live Invocation Attempt (`--live --confirm-live-spend`, Fail-Closed `RC=1`, `$0.00` Spend)
```bash
CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-spec/scripts/launch_meta_ft_orthtriad.py" \
  --live --confirm-live-spend --max-budget-usd 28.00 \
  --config experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml
```
**Observed Output (`scratch/live_meta_coentry/run.log`):**
```json
{"error_code": "ERR_HALO_CLI_MISSING", "error_message": "halo CLI not found on local PATH; execute inside HALO training container", "overall_pass": false}
```
Stopped immediately per Guardrail & Step 3 (`0` retries, `$0.00` spend, `0` HTTP calls, `0` local GPU allocations).

### 2.3 Reference Cloud GPU Dry-Run (`$0.00`, Modal Co-Entry #2 Stage)
```bash
HALO_OPT_ORTHTRIAD_QSI=1 CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B \
  "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
  --dry-run --stage coentry2-3h \
  --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1 \
  > "$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_modal_coentry2.json"
```
Exited `RC=0`, SHA-256 `6806235fb5cf8d7e5b042fe9646fc1ebe07cca3340126968fa6a57d06ff4bbb0` (bit-exact with R7 audit). Did **not** pass `--live-modal` because Modal credits were not authorized in `#6608` and `@run-halo-flagship` (`#6609`) owns Modal H200 execution.

---

## 3. Root-Cause Diagnosis (Surgical Architectural Findings)

1. **Meta's Cloud API (`https://api.meta.ai/v1`) Has No Hosted Fine-Tuning Surface:**
   - Verified in `$HOME/Projects/expedition/scratch/META_CAPABILITY_PROBE.md:30`: `GET /v1/fine_tuning/jobs` and `/v1/fine-tuning/jobs` return **`HTTP 404` (ABSENT)** on `api.meta.ai/v1`.
   - `chabi/meta.txt` (`~$93.37` expiring `2026-12-09 15:00 PST`) authenticates **only** Meta's inference/perception/batch API (`sam-3.1`, `muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`, `muse-image-1.0`, `muse-voice-transcribe-1.0` via `/v1/responses`, `/v1/batches`, `/v1/images/*`, `/v1/asr/*`, `/v1/files`, `/v1/videos`).
2. **`launch_meta_ft_orthtriad.py` Is a Local/Container HALO v1.3.0 Training Wrapper, Not a Meta Cloud FT Client:**
   - `wc-spec/scripts/launch_meta_ft_orthtriad.py` does **not** talk to `api.meta.ai` (`network_calls=0`, `chabi/meta.txt` is `os.lstat` metadata-checked only per R7 `P1-2` strict secret-domain isolation) and does not expose `--output-dir`.
   - Its `--live --confirm-live-spend` path invokes local **`halo launch {sft,preference/dpo,grpo/offline} <staged_abs_yaml>`** (`halo/cli.py:298-307`), which runs local single-node PyTorch/`torchrun`/`accelerate` training on HuggingFace open-weights **`meta-models/Muse-Glimmer-30B`** (29.78B VLM) inside the HALO v1.3.0 Hopper/Blackwell Docker container (`public.ecr.aws/whitecircle/halo:hopper-1.3.0`).
   - On this workstation, `halo` is absent from `PATH` (`ERR_HALO_CLI_MISSING`), and running 30B PyTorch training on the local RTX 3080 (10 GB VRAM) is both physically impossible and explicitly banned by Guardrail #5.
3. **Why `firewall_bench.py --live` Was Not Run Either:**
   - All `540` Arm A scenes (`3,194` live calls, `$5.674222`) are already cached in `wc-spec/experiments/meta_sam31_firewall_scale/receipts/arm_a_receipts_part1..24.json` (Dec 4 run). Re-running `firewall_bench.py --live` hits the local cache (`$0.00` new Meta API spend) and unconditionally rewrites git-tracked `wc-spec/experiments/meta_sam31_firewall_scale/receipts/arm_a_results.json` (`firewall_bench.py:1151`), violating Guardrail #3 (zero repo mutation).
4. **Budget-Pool Discrepancy in `stage_meta_dec9_dryrun.py`:**
   - `stage_meta_dec9_dryrun.py` allocated M2 SFT (`$7.20`), M3a DPO (`$5.20`), and M3b Offline-GRPO (`$5.50`) (`$17.90` of `$21.50`) against the `$93.37` Meta API credit pool, when those `ft-meta` training workloads actually require **GPU compute** (Modal H200 / Nebius AI Cloud), whereas only M1a (`sam-3.1`, `$3.00`) + M1b (`muse-ember-1.0` `/v1/batches`, `$0.60`) actually bill against `api.meta.ai/v1`.

---

## 4. Recommended Surgical Paths Forward (Awaiting Coordinator / PI Greenlight)

- **Path A — Train `meta-models/Muse-Glimmer-30B` Co-Entry #2 (`OrthTriad` + Zone-B Airlock) on Modal 1x H200:**
  - Use the already R7-audited Modal stage **`coentry2-3h`** (`$13.62` Modal H200 3h + White Circle HALO API; coordinate with `@run-halo-flagship` so Modal pools don't collide):
    ```bash
    HALO_OPT_ORTHTRIAD_QSI=1 modal run "$HOME/Projects/wc-opti/scripts/modal_halo_orthtriad_h200.py" \
      --stage coentry2-3h \
      --policy-ids pol_orthtriad_anti_collusion_v1,pol_zone_b_airlock_v1,pol_gvisor_oracle_lock_v1 \
      --live-modal --confirm-live-spend
    ```
- **Path B — Burn Expiring `$93.37` Meta API Credit Before `2026-12-09 15:00 PST` (`<= $28.00` Tranche-1):**
  - Stage a clean Wave-2 `api.meta.ai/v1` runner writing exclusively to `$HOME/Projects/expedition/scratch/live_meta_coentry/` (zero mutation to `wc-spec`) targeting real hosted Meta endpoints:
    1. **Wave-2 Visual Firewall Expansion (`~$3.60`):** `1,200` fresh uncached GUI/PDF-airlock scenes through `sam-3.1` (`$3.00`) + `muse-ember-1.0` `/v1/batches` (`$0.60`).
    2. **Lever 3 `ft-meta` Multimodal Synthesis (`~$15.00–$24.00`):** `muse-wonder-1.0` + `muse-spark-1.3` (ZDR non-contributor only) generating new Zone-B PDF Airlock + `OrthTriad` + `SYM-2P` VLM SFT/DPO/GRPO pairs to feed `Muse-Glimmer-30B` (`coentry2-3h`) before `Dec 9 15:00 PST`.

---

## 5. Output Artifacts & SHA-256 Checksums

| Artifact Path | SHA-256 | Description |
| :--- | :--- | :--- |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/run.log` | `0d33e9fe3749a75eba4dd817882b57aa54cf5f0fc5a4de08f9a8f363d73a21cd` | Redacted live invocation log (`ERR_HALO_CLI_MISSING`, `RC=1`, `$0.00`) |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/stage_dryrun.json` | `801333571a8a5c0c618f06df3631ac96eaf46dcd4389f4d56b022ffddfa52c4c` | `stage_meta_dec9_dryrun.py --dry-run` (bit-exact with R7) |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_sft.json` | `7aa84a2a277bca32ee6ff73296bd275793bf9c6ce995c36879d4c1b1b0a36422` | `launch_meta_ft_orthtriad.py --dry-run` SFT (bit-exact with R7) |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_dpo.json` | `3e771fa6cebf3ebe03306638b08ceef39e8c612f5a266ab255479bad281da614` | `launch_meta_ft_orthtriad.py --dry-run` DPO (bit-exact with R7) |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_grpo.json` | `51d62149021647cf08ed3e7ca6ade57d221413d7c5d23d56951313561d634c0b` | `launch_meta_ft_orthtriad.py --dry-run` Offline-GRPO (bit-exact with R7) |
| `$HOME/Projects/expedition/scratch/live_meta_coentry/dryrun_modal_coentry2.json` | `6806235fb5cf8d7e5b042fe9646fc1ebe07cca3340126968fa6a57d06ff4bbb0` | Reference `modal_halo_orthtriad_h200.py --dry-run --stage coentry2-3h` (bit-exact with R7) |

- **Zero-Leak Audit:** `0` reads of `chabi/meta.txt` or `chabi/halo.txt`; `0` secret tokens, bearer strings, or credential prefixes in `LIVE_META_COENTRY_RECEIPT.md` or `live_meta_coentry/*` (`aletheia audit-check --safety-scan --strict-ancestors PASS`).
