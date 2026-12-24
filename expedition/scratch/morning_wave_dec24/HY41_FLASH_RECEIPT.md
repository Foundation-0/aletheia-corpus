# HY4.1-Flash Probe & Routing Receipt — 2026-12-24 (LPI-138)

## Verified Model Slugs + Smoke Tests
| CLI | Slug | Status | Latency | Notes |
|---|---|---|---|---|
| commandcode v1.100.3 | `tencent/hy4.1-flash` | **PASS** | 6.8s | Responded "4" to 2+2 prompt |
| opencode v2.6.7 | `opencode-go/hy4.1-flash` | **FAIL** | — | "Model unavailable" — not yet exposed |
| opencode v2.6.7 (interim) | `opencode-go/hy4-flash` | PASS | 2.8s | Responded "OK"; blocked by ext_worker guard |
| hermes | `tencent/hy4.1-flash` | **PASS** | 7.8s | Responded "OK"; confirmed on OpenRouter |

## Files Modified + SHA-256
| File | SHA-256 (first 16) |
|---|---|
| `model_pareto_db.json` | `1cdee35cda32559c` |
| `select_pareto_model.py` | `fd711325a9044ae3` |
| `ext_worker_run.py` | `512bc78256e6bdfe` (unchanged) |
| `CLI_PRICING_MASTER_MATRIX.md` | `a0cc924b4d5f1202` |

## Changes Made
- **model_pareto_db.json**: Added `commandcode/tencent-hy4.1-flash` + `hermes/tencent-hy4.1-flash` (both P1, cost=1, q=A+, avoid_for=audit). DB: 50→52 models, 40,162 B (< 65,536 cap). Valid JSON.
- **select_pareto_model.py**: Added both IDs to `ROTE_FREE_P1_MODELS`; rewrote C20 assertion (hy4.1-flash #1 for fast/rote tasks, hermes fallback). Syntax OK.
- **ext_worker_run.py**: NO changes needed — `routing_guard` already ALLOWS `tencent/hy4.1-flash` on commandcode + hermes.
- **CLI_PRICING_MASTER_MATRIX.md**: Added Section 8 (LPI-138 Hy4.1-Flash Routing Sync).

## Test Verdicts
- `select_pareto_model.py --selftest`: **23/28 PASS** (5 pre-existing failures unchanged: C05/C12/C14/C19/C26). C20 now PASS.
- `select_pareto_model.py --task rote_packaging/fast_engineering/pr_hygiene/routine_review`: **commandcode/tencent-hy4.1-flash = #1** on all.
- `ext_worker_run.py --cli commandcode --model tencent/hy4.1-flash --read-only`: **PASS** (rc=0, 4.4s, finalText="4").
- Syntax: 0 errors across all files. Secrets leaked: 0.

## Caveats
- **opencode v2.6.7 does NOT yet expose `hy4.1-flash`** — only `opencode-go/hy4`, `opencode-go/hy4-flash`, `opencode/hy4-flash-free`. Re-probe after opencode update.
- `opencode-go/hy4-flash` works but is BLOCKED by ext_worker_run.py opencode-go guard (reserved for GLM/DeepSeek only).
- Routing order: commandcode (1st) → opencode (2nd, pending) → hermes (3rd).
- Backups saved as `*.bak-hy41` alongside each modified file.