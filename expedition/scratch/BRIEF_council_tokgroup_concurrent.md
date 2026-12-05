# Mission: Concurrent Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b`) of Live qwen4-tokgroup Releases

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULES:
- **ZERO Claude (`H4`) — ML/quantization/inference domain!** Use ONLY 2 non-Gemini, non-Claude external CLIs via `scripts/ext_worker_run.py`:
  1. `qwen` (`qwen4-max`, `--max-session-turns 36 --max-wall-time 600`)
  2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
- **ZERO model/vendor/tier/CLI names inside audit prompts!** Record CLI/model names ONLY in the final report and `AUDIT_LOG.md`.
- Keep your context `<300K`: snapshot all 3 targets cleanly into ONE dir `$HOME/.cache/aletheia-snaps/tokgroup_live_audit/` (exclude large `.parquet` binaries from text grep; verify `.parquet` via SHA-256 + python loader), and delete + `rmdir` post-verdict.

## Live Targets to Audit (Already Published `[PRE-AUDIT / LIVE-PREVIEW]`)
1. `Moissanite-Labs/tokenpage` PR #14 (`$HOME/Projects/tokenpage`, branch `feat/qwen4-linguistic-ple-tokenpage @ 8d4cfa19e429`)
2. `Moissanite-Labs/siliqwen` PR #5 (`$HOME/Projects/siliqwen`, branch `feat/siliqwen4-bankai-8gb @ ff2cd23755af`)
3. HF Dataset `ahrazzle/qwen4-linguistic-tokenpage-ple` (`$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/`, rev `97ca131b`)
Receipt to reference: `$HOME/Projects/expedition/scratch/TOKGROUP_GITHUB_HF_STAGE_RECEIPT.md`.

## Audit Checks
- Correctness & mathematical soundness: `SLQW4PLE` `64b` ABI pack/unpack round-trip, `GL(128)^16` whitening invariance, `Bayt al-Hikma` Arabic dotless-rasm / Unicode NFKC/cluster determinism, `Q5` QSA Indexer (`D4+H64` `85 B/t`, `DetReduce` Fix A `0`-ULP, Pre-RoPE `D3`-EMA), `PostTrain-KN` gauge preservation, `B2 Pro` memory accounting (`6.86 GiB` GPU / `6.0-6.6 GiB` RAM / `128K` in `8 GiB`).
- Security & hygiene: `0` secrets, `0` host paths, `0` internal IDs, `0` bare asserts, `0` TOCTOU/unbounded-read bugs, `SHA256SUMS` valid, Law-4 honest separation of real `Qwen4` vocab results vs synthetic `Reg-A/B` benchmarks.
- Independently run `3x -I` tests & `audit-check --safety-scan --include-host-hygiene` (1 path per invocation).

## Post-Verdict Action (`SOP-11b`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_TOKGROUP_LIVE_DEC04.md` and log summary line to `verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/tokgroup_live_audit/`.
- If **UNANIMOUS `PASS` (`P0=0 | P1=0`)**: post concise `[BLINDED PASS]` verification comments on `Moissanite-Labs/tokenpage#14` and `Moissanite-Labs/siliqwen#5` (standalone `gh pr comment`, ZERO model/CLI/internal IDs in public GitHub comments!).
- If **ANY `P0`/`P1` FOUND**: do NOT post PASS — report exact file:line + minimal reproduction so coordinator dispatches an immediate hotfix PR commit!
- Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with report path, SHA-256, and verdict, then `swarm_wait`.
