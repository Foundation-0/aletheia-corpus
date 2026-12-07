# Blinded 2-Arch H4 Pre-Spend Audit: `EXP-PC-WSC-V2-CLOUD` (Modal H200 `ahraz-arifuddin` Scale-Up + Turnkey `pcwsc` CLI, `$0.00` Live Spend)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT deploy, invoke, or bill Modal GPUs! Verify `modal --profile ahraz-arifuddin app list` is empty (do NOT touch `mlabs`!). NEVER read/print `chabi/*` or `credentials.toml`.
- **STRICT H4 (0 CLAUDE):** This track involves LLM quantization, weight-space compilation, and GPU inference. ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/` in `$HOME/.cache/aletheia-snaps/pcwsc_v2_cloud_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`)
- Receipt: `$HOME/Projects/expedition/scratch/PCWSC_V2_CLOUD_STAGE_RECEIPT.md` (`sha256:12a84547719b6409c1e6693e94fee55c2f3d1e2daedfbf3afb1775816e716530`).
- Adversarially audit BEFORE any live Modal spend:
  1. **Modal Profile & Budget Safety:** Confirm `modal_pcwsc_v2_cloud.py` (`72bd47b0`) hard-rejects (`RC=2`) any `mlabs` / non-`ahraz-arifuddin` CLI flag or `MODAL_PROFILE` env var, enforces `<= $12.00` hard budget + wall-clock timeout guard, handles GPU warm-up (`torch.cuda.set_device`), chunked logits, real `NvmlEnergyMonitor` with `threading.Lock` (zero simulated NVML!), `memory_allocated()==0` teardown, and clean artifact download (won't silently lose artifacts or hang billed GPUs!).
  2. **True A-Priori `cal`-Only Certs (`0` `X_eval` Peeking) & Lean `4.36.0` Emitter:** Confirm `pcwsc/` CLI (`compile`/`verify`) computes certificates strictly from `cal` data, rejects `N_cal < K` (`OVERFIT_OBSTRUCTION`), emits genuine non-vacuous Pure-`Init` Lean `4.36.0` (`20/20 []` axioms, `0` Mathlib, live `leanchecker --fresh RC=0`), and has ZERO internal IDs or `/home/<user>` paths in `pcwsc/`.
  3. **AST/JSON/Symlink Strictness:** Adversarially probe exact-$\mathbb{Q}$ AST auditor (`json.loads`, `str.format`, aliases, `O_NOFOLLOW`, absent oracle) and Lean static lexer (`--live-lean` default; `--static-lean` never claims `PASS`).
  4. **Preregistration & Scientific Validity:** Check `PREREG_PCWSC_V2_CLOUD.md` (`067cb7c0`) & `prereg_pcwsc_v2_cloud.json` (`c0624c0f`) for clean matched nulls (`C0..C4_null`), non-tautological kill gates, and realistic Modal H200 runtime/cost math (`Qwen2.5-3B` + `Qwen2.5-1.5B` without gated HF token crashes!).

## Host Independent Parity Checks ($0.00 Live Spend)
- Re-run `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, `test_pcwsc_v2_cloud.py` (`10/10x3`, `11` R5 controls), and `verify --check` (with live `$HOME/.local/bin/leanchecker --fresh RC=0`!).
- Confirm `--cpu-selftest` AND `--torch-selftest` (via `host_resource_guard.py --exec --min-mem-gib 4`, CPU offline) pass cleanly.
- Verify `sha256sum -c SHA256SUMS` (`29/29 OK`), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (study, report, critiques, `AUDIT_LOG.md` tail).

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V2_CLOUD_PRESPEND_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V2_CLOUD_CRITIQUES.md` (with SHA-256).
- Append concise verdict (`CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`) to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, explicit `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
