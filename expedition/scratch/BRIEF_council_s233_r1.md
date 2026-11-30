# Council Router Brief: `council-s233-r1` — Blinded Independent 2-CLI Adversarial Audit of Flagship `#2: SiliGemma-3.0` (`Track S233`)

## 0. Strict Rules & Context Hygiene
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** NEVER invoke ANY Claude CLI or Claude model! Use strictly non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** (`mistral-large-4-0`) AND **`qwen`** (`qwen4-max`); fallback to **`muse`** (`muse-wonder-full-1.0`) or **`opencode`** (`opencode-go/deepseek-v4-pro`) / **`grok`** (`grok-4.7`) if either hits 429.
- **CPU-ONLY (ZERO GPU, ZERO PyTorch weight loading, ZERO HF upload).** Keep router reads minimal (`rg -n`, `<=120L` slices, total context `<200K`).
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.**

## 1. Snapshot Preparation (Single Clean Snapshot)
1. Create ONE clean snapshot at `$HOME/.cache/aletheia-snaps/s233_audit/` copying `$HOME/Projects/expedition/track-s233-siligemma-v3/` PLUS the lightweight text/JSON metadata files ONLY from `$HOME/hf-releases/staging-siligemma-3.0/` (`README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, any `*_RECEIPT.json` — **DO NOT copy the 3 GB `.slgb` binary or `tokenizer.json` into the snapshot!**). Ensure `PYTHONDONTWRITEBYTECODE=1`.
2. Independently run on CPU before invoking external CLIs (compact checks):
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s233-siligemma-v3" --safety-scan --include-host-hygiene --strict-ancestors`
   - `python3 -I -B verify_s233_siligemma_v3.py --check` (and `3x -I` parity `-I -B`, `-I -O -B`, `-I -B -W error`) + `python3 -I -B test_s233_cpu.py` inside `$HOME/Projects/expedition/track-s233-siligemma-v3/`.
   - `cd "$HOME/hf-releases/staging-siligemma-3.0" && sha256sum -c SHA256SUMS` (verify `100%` OK without reading the binary!).

## 2. Parallel Blinded 2-CLI Adversarial Audit
Write a neutral adversarial prompt file `$HOME/.cache/aletheia-snaps/s233_audit/AUDIT_PROMPT.txt` instructing each external auditor (read-only tools ONLY: `read_file` for `vibe`, `read_file`/`grep_search`/`glob` for `qwen`, `<=500L` parallel slices, terse `1L/finding` rows) to audit mercilessly for **CRITICAL / HIGH / MEDIUM / LOW** defects across:
1. **CUDA Kernels & Arena Safety (`siligemma_v3_kernels_sm86.cu`, `siligemma_v3_bench_sm86.cu`, `siligemma_v3_arena.hpp`, `Makefile`):** Check shared-memory races/WAR barriers (`tree_reduce`, warp reductions), boundary/clamp bugs (`pos<0||pos>=T_cap` pre-modulo, sliding-window `dist>=W` masking vs clamp!), SECDED/DED rollback (`pos=0` honest, all-tile coverage), IRIS coverage (`iris_mismatch_count_u32`, `expected_base_iris_fmix32`, loop replay), O_NOFOLLOW / integer overflow (`b>limit||a>limit-b`) / file loading safety, register/spill limits (`<=48` regs, `0 B` spill), and symmetric NVML benchmark framing across arms.
2. **Verification Harness & `--check` Integrity (`verify_s233_siligemma_v3.py`, `test_s233_cpu.py`, `PREREGISTRATION.json`):** Attack AST self-audit/hygiene gates, R5 must-fail controls (zero synthetic self-throws / early range masks), `--check` re-derivation (strict JSON equality, no hardcoded `True`, no skipped keys, exact PREREGISTRATION preservation, honest `KG-SG3-1..5` verdicts, matched NVML `t_max_per_b`/`hz`, live `sec_cnt`, VRAM/quality/parity consistency).
3. **HF Staging & Public-Release Hygiene (`staging-siligemma-3.0/{README.md,config.json,SHA256SUMS,LICENSE,NOTICE_UPSTREAM_LICENSE.txt}`):** Check for ANY internal IDs (`Track S*`, `S233`, `S204`, `S200`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`), host path leaks, `silqing#4` root `config.json` compliance (`model_type`, exact Gemma-4-E4B fields), `siligemma#6` `"Standard-Stack Release"` accuracy, inherited Gemma license notice, `UNCONTROLLED_LAPTOP` NVML disclaimer, and exact metric parity between `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `staging-siligemma-3.0/README.md`!

Launch BOTH external CLIs in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900` (since `.cu` + `.py` total >5000L, give `900s` + `48` turns + parallel `<=500L` slices!).

## 3. Synthesis, Cleanup & Handoff
1. Synthesize BOTH independent findings into `$HOME/Projects/expedition/verification/reports/AUDIT-S233-SILIGEMMA-V3-R1.md` with exact verified `H / M / L` counts, file+line citations, false-positive rejections with evidence, and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S233-SILIGEMMA-V3-R1.md" --safety-scan --include-host-hygiene` `PASS` (`0` host-path leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s233_audit/` (`chmod -R u+w`, delete all files, `rmdir`).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `H/M/L` counts, verdict, top findings, report path + SHA-256) + `swarm_wait` in the same final turn.
