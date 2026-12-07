# Council Router Brief: `council-s232-r2` — Blinded Independent 2-CLI R2 Verification Audit of Flagship `#1: Silqing-2.0` (`Track S232`)

## 0. Strict Rules & Context Hygiene
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** NEVER invoke ANY Claude CLI or Claude model! Use strictly non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** (`mistral-large-4-0`) AND **`qwen`** (`qwen4-max`); fallback to **`muse`** (`muse-wonder-full-1.0`) or **`opencode`** (`opencode-go/deepseek-v4-pro`) / **`grok`** (`grok-4.7`) if either hits 429.
- **CPU-ONLY (ZERO GPU, ZERO PyTorch weight loading, ZERO HF upload).** Keep router reads minimal (`rg -n`, `<=120L` slices, `<200K` context).
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.**

## 1. Snapshot & Independent Pre-Checks
1. Copy `$HOME/Projects/expedition/track-s232-silqing-v2/` PLUS lightweight text/JSON metadata ONLY from `$HOME/hf-releases/staging-silqing-2.0/` (`README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts — **DO NOT copy multi-GB `.slqi`/weight binaries or huge tokenizers into the snapshot!**) into ONE clean snapshot `$HOME/.cache/aletheia-snaps/s232_r2_audit/`.
2. Independently run on CPU in `$HOME/Projects/expedition/track-s232-silqing-v2/`:
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s232-silqing-v2" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`)
   - `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_s232_silqing_v2.py --check`, `--check-staging`, and `test_s232_cpu.py`.
   - `cd "$HOME/hf-releases/staging-silqing-2.0" && sha256sum -c SHA256SUMS` (`100% OK`) + verify `publish_hf_artifact.sh --dry-run` `PASS` (NEVER upload!).

## 2. Parallel Blinded 2-CLI Adversarial R2 Audit
Write a neutral prompt file `$HOME/.cache/aletheia-snaps/s232_r2_audit/AUDIT_PROMPT.txt` (zero CLI/model/vendor names!) checking closure of ALL R1 findings (`M1..M4 + L1..L8` from `verification/reports/AUDIT-S232-SILQING-V2-R1.md`: `M1` matched NVML `t_max_per_b=64` across arms, `M2` split-KV `dist>=1024` 0-mask + live `pos=1030` parity, `M3` `--check` completeness, `M4` AST allowlists, `L1..L8`) AND hunting adversarially for ANY regression, remaining internal ID (`S232`/`Track S*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx`) in `staging-silqing-2.0/`, `silqing#4` root `config.json` issue, or C++/CUDA/Python bug!

Launch BOTH external CLIs in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900`

## 3. Synthesis, Cleanup & Handoff
1. Write `$HOME/Projects/expedition/verification/reports/AUDIT-S232-SILQING-V2-R2.md` with verified `C/H/M/L` counts, R1 closure matrix (`12/12`), false-positive rejections with evidence, and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S232-SILQING-V2-R2.md" --safety-scan --include-host-hygiene` `PASS` (`0` leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s232_r2_audit/` (`chmod -R u+w`, delete, `rmdir`).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `C/H/M/L` counts, `12/12` closure, verdict, report path + SHA-256) + `swarm_wait` in the same final turn.
