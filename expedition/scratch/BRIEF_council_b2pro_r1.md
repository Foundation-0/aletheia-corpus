# Mission: Concurrent Blinded 2-Arch Non-Claude Audit (`SOP-11b`) — Live `SiliQwen-4-35B-A3B-8GB-B2-Pro` & `siliqwen#5`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULES:
- **ZERO Claude (`H4`) — ML/quantization/inference domain!** Use ONLY `qwen` (`qwen4-max`, `--max-session-turns 36 --max-wall-time 600`) and `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) via `scripts/ext_worker_run.py`.
- **ZERO model/vendor/tier/CLI names inside audit prompts!** Record CLI/model names ONLY in the report and `AUDIT_LOG.md`.
- Keep context `<300K`: snapshot code, READMEs, JSON receipts, and manifests ONLY (DO NOT copy the `14.67 GiB` `.slqw` binary — verify its SHA-256 `94ee72a8...` via `sha256sum`!) into ONE dir `$HOME/.cache/aletheia-snaps/b2pro_live_audit/`, then delete + `rmdir` post-verdict.

## Targets to Audit (ALL LIVE `[PRE-AUDIT / LIVE-PREVIEW]`)
1. `Moissanite-Labs/siliqwen#5` (`$HOME/Projects/siliqwen`, branch `feat/siliqwen4-bankai-8gb @ 793506b`, verifying full closure of R1 `P0-1`, `P0-2`, `P1-1`, `P1-2`, `P1-3` + tiled `8192`-row `E8` `lm_head` dequant + `SiliQwen4PackedEngine`).
2. Live HF Model `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/` (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro @ 6cea8182f85f`): `README.md`, telemetry JSONs, `LICENSE`/`NOTICE`, `SHA256SUMS` (verify `siliqwen4_b2.slqw` `94ee72a8...` + `0` internal IDs/host paths/secrets, no `"v1"` in title, real NVML metrics + disclaimer, Law-4 honesty).
3. Updated HF Dataset `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/` (`ahrazzle/qwen4-linguistic-tokenpage-ple @ 707c8be15245`): real `layers.1.ple` JSON + updated card consistency.
Receipt: `$HOME/Projects/expedition/scratch/BREV_SILIQWEN4_B2PRO_LIVE_RECEIPT.md`.

## Post-Verdict Action (`SOP-11b`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIQWEN4_B2PRO_LIVE_DEC04.md` and log summary line to `verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/b2pro_live_audit/`.
- If **UNANIMOUS `PASS` (`P0=0 | P1=0`)**: post concise `[BLINDED PASS]` verification comment on `Moissanite-Labs/siliqwen#5` (standalone `gh pr comment`, ZERO model/CLI/internal IDs in public comment!).
- If **ANY `P0`/`P1` FOUND**: report exact file:line for instant agile hotfix.
- Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
