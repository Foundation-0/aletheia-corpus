# Council Router Brief: `council-s233-r2` — Blinded Independent 2-CLI R2 Verification Audit of Flagship `#2: SiliGemma-3.0` (`Track S233`)

## 0. Strict Rules & Context Hygiene
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** NEVER invoke ANY Claude CLI or Claude model! Use strictly non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** (`mistral-large-4-0`) AND **`qwen`** (`qwen4-max`); fallback to **`muse`** (`muse-wonder-full-1.0`) or **`opencode`** (`opencode-go/deepseek-v4-pro`) / **`grok`** (`grok-4.7`) if either hits 429.
- **CPU-ONLY (ZERO GPU, ZERO PyTorch weight loading, ZERO HF upload).** Keep router reads minimal (`rg -n`, `<=120L` slices, `<200K` context).
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.**

## 1. Snapshot & Independent Pre-Checks
1. Copy `$HOME/Projects/expedition/track-s233-siligemma-v3/` PLUS the lightweight text/JSON metadata files ONLY from `$HOME/hf-releases/staging-siligemma-3.0/` (`README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts — **DO NOT copy the 3 GB `.slgb` binary or `tokenizer.json`!**) into ONE clean snapshot `$HOME/.cache/aletheia-snaps/s233_r2_audit/`.
2. Independently run on CPU in `$HOME/Projects/expedition/track-s233-siligemma-v3/`:
   - `make test-cpu` (verify real ASan+UBSan `stderr == ""`, exit 0!) + `make clean` (verify `0` ELF binaries left!).
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s233-siligemma-v3" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`)
   - `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s233_cpu.py` and `verify_s233_siligemma_v3.py --check`.
   - `cd "$HOME/hf-releases/staging-siligemma-3.0" && sha256sum -c SHA256SUMS` (`9/9 OK`) + verify `publish_hf_artifact.sh --dry-run` `PASS` (NEVER upload!).

## 2. Parallel Blinded 2-CLI Adversarial R2 Audit
Write a neutral prompt file `$HOME/.cache/aletheia-snaps/s233_r2_audit/AUDIT_PROMPT.txt` (zero CLI/model/vendor names!) listing the `1M + 7L` R1 checklist (`M1` real ASan/UBSan `test-cpu` harness, `L1` `KNOWN_THROTTLE_MASK`, `L2` 128K `h_log_prev` + full 262144 diff, `L3` `ERANGE`+overflow-safe PLE parser, `L4` zero `s204`/internal IDs in staging filenames/README/NOTICE + `3b3b` parity table, `L5` `NOTICE_UPSTREAM_LICENSE.txt:6-9`, `L6` `files_scanned=10` + `CHECK_HYGIENE_STALE`, `L7` any remaining prose/receipt sync) and instructing each auditor (read-only tools ONLY, parallel `<=500L` slices, terse `1L/finding` rows) to:
1. Verify closure of EVERY R1 finding (`M1`, `L1..L7`) with exact file:line evidence.
2. Hunt for ANY regression, remaining internal IDs (`S233`/`S204`/`S200`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx`) in `staging-siligemma-3.0/`, or newly introduced C++/Python/hygiene bugs.

Launch BOTH external CLIs in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900`

## 3. Synthesis, Cleanup & Handoff
1. Write `$HOME/Projects/expedition/verification/reports/AUDIT-S233-SILIGEMMA-V3-R2.md` with verified `C/H/M/L` counts, R1 closure matrix (`8/8`), false-positive rejections with evidence, and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S233-SILIGEMMA-V3-R2.md" --safety-scan --include-host-hygiene` `PASS` (`0` leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s233_r2_audit/` (`chmod -R u+w`, delete, `rmdir`).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `C/H/M/L` counts, `8/8` closure, verdict, report path + SHA-256) + `swarm_wait` in the same final turn.
