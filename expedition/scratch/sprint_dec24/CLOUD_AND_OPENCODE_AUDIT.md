# Cloud Compute, Cloud Agents & `opencode` `hy4.1-flash` Audit (2026-12-24, ZERO SECRETS)

**WhiteCircle HALO verdict:** partner GPU grants are real (HF $150, Brev $100, Modal $200+, Baseten, Nebius $150, Daytona $300), but the **$500 WhiteCircle Policy Guard API is exhausted/overdrawn**: live `tools/halo_client.py usage` = `$595.98` billed (`-$95.98` vs `$500`, `198,660` ev, cutoff `2026-12-13 23:59 PT`). It is a guardrail API, never GPU compute. **Only HF Jobs is live-ready for GPU strikes today.**

## 1. Cloud GPU Providers (live auth + readiness)
| Provider (WhiteCircle source) | Remaining / Limit | GPU types ($/hr) | Launch template (secret-free) | Status |
|---|---|---|---|---|
| **HF Jobs** `ahrazzle`/`M-Labs` ($150 WC) | `~$34.4–$41.0` of $150; `0` running | `h200` 141GB $5.00; `rtx-pro-6000` 96GB $2.75; `a100-large` 80GB $2.50; `l40sx1` $1.80; `l4x1` $0.80 | `hf jobs run pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime --flavor h200 --timeout 90m python3 -c 'import torch; print(torch.cuda.get_device_name(0))'` | **READY** — live smoke `6b2d2082b24e6835cb64156a` printed `NVIDIA L4` |
| **NVIDIA Brev** `aska` ($100 WC) | `$8.06` spent; `<$1.315` pre-auth reserve floor | `RTX PRO 4500` $3.02; `RTX PRO Server 6000` $4.04; `H200` $6.48 | `brev create NAME --type g7.2xlarge && brev exec "python3 -c 'import torch; print(torch.cuda.get_device_name(0))'" && brev delete NAME` | **BLOCKED** (reserve floor; `0` instances) |
| **Baseten** ($100 ledger / $200 WC) | `~$99.99`; `0` sandboxes | gVisor CPU microVMs; Truss GPUs need payment card | `POST /v1/sandboxes/instances` (in-memory key only) | **BLOCKED** for GPU (card required) |
| **Daytona** ($300 WC) | `~$299.60`; CPU-only `<=4 vCPU/8GiB` | NONE (GPU SKUs rejected) | `daytona` CLI/SDK absent | **BLOCKED** (CPU-only) |
| **Modal** `ahraz-arifuddin` ($200 WC + $212) | `$266.149` settled vs `$242` grants → `~$0`; `0` apps | `H100`/`H200`/`B200`/`B300` | `modal run --detach ...` | **BLOCKED** (FROZEN; needs console top-up) |
| **Nebius** ($150 WC) | `$25` AI Cloud + `~$117.96` TF | `B300` (AI Cloud) | needs AI Cloud `project-*` SA key | **BLOCKED** (no SA key) |
| **White Circle API** ($500 WC) | `-$95.98` (`$595.98` billed) | N/A — `/api/event` guardrail only | `python3 tools/halo_client.py usage` | **BLOCKED** (exhausted + expired) |
| **GCP** `gcloud` (`a@askaconsult.com`) | token refresh failed | — | `gcloud auth login` needed | **BLOCKED** |
| `aws`, `runpodctl`, `prime`, `vastai`, `daytona` | not installed | — | — | **ABSENT** |

## 2. Cloud Agent CLIs (from `scratch/lpi172_cloud_agents/CLOUD_AGENT_MATRIX.md`, live re-verified)
| CLI | Non-interactive launch syntax | H4 ML eligibility | Limits / Notes |
|---|---|---|---|
| `codex` | `codex exec --cloud "<prompt>"` (also `codex --cloud`) | **YES** (`gpt-6.3-astra`, Max 20x) | `$0` marginal; no 5h cap; `--env <ENV_ID>` |
| `devin` | `devin --cloud -p "<prompt>"`; `devin cloud drs run --devin-id <id> --command "<cmd>"` | **CONDITIONAL** — pin `swe-2-1-*`/`swe-2-flash-*`/`fusion` | `api_key_set=true`; unlimited swe tiers; cloud sandbox/build billing risk |
| `commandcode` | `commandcode cloud list\|status <id>\|stop <id>` (no CLI create) | **CONDITIONAL** — pin DeepSeek/GLM/Ling | `0` cloud sessions; creation via TUI/web only |
| `agy` | `agy --remote-agent --project <name> -p "<prompt>"` | **NO** unless pinned to Gemini | Claude/GPT available → H4 violation risk |
| `claude` | `claude --cloud "<desc>"`; `claude ultrareview <PR#> --timeout 45` | **NO (H4 banned on ML/RL)** | Non-ML only; extra paid Anthropic billing |
| `opencode` | `opencode run "<msg>" --model <slug> --format json` | YES (`opencode-go/*`, free tiers) | `opencode machine list` = experimental/disabled; local exec only |
| `vibe`, `hermes`, `qwen`, `muse` | `vibe -p`, `hermes -z`, `qwen "<q>"`, `muse exec` | YES when non-Claude pinned | Headless LOCAL only; no cloud VM exec (`qwen batch` = inference) |

## 3. `opencode` `hy4.1-flash` Diagnosis & Safe Upgrade
- **Install:** `which -a opencode` → mise shim → `[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/opencode/2.6.7`; `opencode v2.6.7` is already latest (`mise ls-remote opencode | tail -1` = `2.6.7`). `~/.config/opencode/opencode.json` sets `"update": "disable"`, and mise-managed installs are not detected by `opencode upgrade` → exact error: *"Could not detect the installation method. Pass --method to choose how to upgrade OpenCode."*
- **Safe upgrade command:** `mise upgrade opencode` (or `mise install opencode@latest`); installs into a versioned dir so shims/active sessions stay intact. Do **NOT** run `opencode upgrade --method npm|curl` (would replace the mise shim and lose auto-updates).
- **Model catalog:** `opencode models` (43 models, confirmed after `opencode reload` and `--standalone`) has `opencode-go/hy4`, `opencode-go/hy4-flash`, `opencode/hy4-flash-free` — **NO `hy4.1-flash`**. `opencode run ... --model opencode-go/hy4.1-flash` → `provider.no-route`. `tencent/hy4.1-flash` is live on **`commandcode`** and **`hermes`** (`model_pareto_db.json`, LPI-138), not `opencode-go`.
- **Working slug + 1-shot smoke (both PASS, `OK`, `cost=0`):** `opencode run "Reply with exactly: OK" --model opencode-go/hy4-flash --format json` and `... --model opencode/hy4-flash-free --format json`.
- **Allowlist/DB:** no `hy4.1` slug works in `opencode`, so no `hy4.1` allowlist edit. `scripts/ext_worker_run.py` (`OPENCODE_GO_GLM_ALLOWED`/`OPENCODE_GO_DEEPSEEK_OFFPEAK`) still blocks the working `opencode-go/hy4-flash`; enabling it on P2 = add that slug to a new `OPENCODE_GO_HY4_ALLOWED` frozenset + guard branch and a `model_pareto_db.json` row. Note snapshot `select_pareto_model.py --selftest` has a pre-existing `C26` FAIL — fix before editing DB.
