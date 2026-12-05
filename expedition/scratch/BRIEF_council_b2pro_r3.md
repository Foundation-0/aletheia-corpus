# Worker Brief: `council-b2pro-r3` — Final R3 Delta Blinded Audit & `[BLINDED PASS]` Stamp for Track 1 (`SiliQwen-4`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-13`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, clean snapshot lifecycle `SNAP_GONE=1`).

## Targets (R3 Delta vs R2 `6b1eea66`)
1. `Moissanite-Labs/siliqwen#5` (`feat/siliqwen4-bankai-8gb` @ `ed278771520fe1cca361b12ebe41bbaf1a6ac7c5`, 3-file diff `+384/-62`).
2. `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` @ `d6649d93e0997c3448bc3f144e9adfcd47e1a653` (`17/17` live SHA parity, `0` `"v1"`).
3. `ahrazzle/qwen4-linguistic-tokenpage-ple` @ `716e9ce24202cc739083a2560aeeb1fe599d20f0` (`10/10` live SHA parity).

## 1. Snapshot & Focused R3 Delta Audit (`qwen4-max` + `vibe/mistral-large-4-0`, `H4=0` Claude)
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r3_audit/` (`PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Run mechanical verification (`3x -I`, `--kv-selftest`, `verify_slqw4_archive`, `publish_hf_artifact.sh --dry-run 2/2`, exact closure of R2 `P1-1` `110.02 MiB` & `P1-2` laptop `7.5418 GiB` `--vram-experts 168/160` + `P2-1..9`).
- Run blinded 2-arch non-Claude panel via `scripts/ext_worker_run.py` (clean prompts, 0 model/vendor/tier/CLI names):
  1. `qwen` CLI (`qwen4-max`) (`--max-session-turns 32 --max-wall-time 900`)
  2. `vibe` CLI (`mistral-large-4-0`) (`--thinking low --enabled-tools read_file --max-turns 30 --time-limit 360`, parallel `read_file`-only)
- Save report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIQWEN4_B2PRO_R3_DEC04.md` + critiques to `scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_R3_CRITIQUES.md` (`aletheia audit-check PASS`).

## 2. IF `0 P0 | 0 P1` (`PASS`) → STAMP `[BLINDED PASS]` LIVE (`SOP-11b`)!
1. Post crisp `[BLINDED PASS]` comment on `Moissanite-Labs/siliqwen#5` via standalone `gh pr comment` (0 internal IDs, 0 host paths, commit `ed278771` + HF SHAs).
2. Upgrade `[PRE-AUDIT / LIVE-PREVIEW]` → **`[BLINDED PASS]`** in `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` `README.md` (and `siliqwen#5` `hf_model/README.md`), recompute `SHA256SUMS`, verify `publish_hf_artifact.sh --dry-run PASS`, upload ONLY `README.md` + `SHA256SUMS` to HF (`0` `.slqw` re-upload, `0` `"v1"`), and commit+push the badge update to `siliqwen#5` (standalone `git -C ... push`)!
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict, PR comment URL, final git/HF SHAs, report SHA) + `swarm_wait`.
