# Council Router Brief: `council-s234-r1` — Blinded Independent 2-CLI Adversarial Audit of Flagship `#3: SiliQwen-3.0` (`Track S234`)

## 0. Strict Rules & Context Hygiene
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** NEVER invoke ANY Claude CLI or Claude model! Use strictly non-Gemini, non-Claude external CLIs: **`$HOME/.local/bin/vibe`** (`mistral-large-4-0`) AND **`qwen`** (`qwen4-max`); fallback to **`muse`** (`muse-wonder-full-1.0`) or **`opencode`** (`opencode-go/deepseek-v4-pro`) / **`grok`** (`grok-4.7`) if either hits 429.
- **CPU-ONLY (ZERO GPU, ZERO PyTorch weight loading, ZERO HF upload).** Keep router reads minimal (`rg -n`, `<=120L` slices, `<200K` context).
- **ZERO model/vendor/tier/CLI names inside any audit prompt sent to external CLIs.**

## 1. Snapshot & Independent Pre-Checks
1. Copy `$HOME/Projects/expedition/track-s234-siliqwen-v3/` PLUS lightweight text/JSON metadata ONLY from `$HOME/hf-releases/staging-siliqwen-3.0/` (`README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, `run_siliqwen3_inference.py` — **DO NOT copy multi-GB `.slqw` weights or large tokenizer binaries!**) into ONE clean snapshot `$HOME/.cache/aletheia-snaps/s234_r1_audit/`.
2. Independently run on CPU in `$HOME/Projects/expedition/track-s234-siliqwen-v3/`:
   - `make test-cpu` (if present — check ASan+UBSan `stderr==""`!) + `make clean` (verify `0` ELF binaries left!).
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s234-siliqwen-v3" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`).
   - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_s234_siliqwen_v3.py --check` and `test_s234_cpu.py`.
   - `cd "$HOME/hf-releases/staging-siliqwen-3.0" && sha256sum -c SHA256SUMS` (`100% OK`) + `publish_hf_artifact.sh --dry-run` (`PASS`, NEVER upload!).

## 2. Parallel Blinded 2-CLI Adversarial Audit
Write a neutral prompt file `$HOME/.cache/aletheia-snaps/s234_r1_audit/AUDIT_PROMPT.txt` (zero CLI/model/vendor names!) instructing both auditors (read-only tools ONLY, `<=500L` parallel slices, terse `1L/finding` rows) to audit mercilessly for **CRITICAL / HIGH / MEDIUM / LOW** defects across:
1. **CUDA Kernels, Arena & `Makefile` (`*.cu`, `*.hpp`, `Makefile`):** Check `0-bpw k_bias` + `H_8 x Had.16.3` `3b/3b`/`3b/2b`/`V720-64B` math, shared-memory races/barriers, OOB `pos<0||pos>=T_cap` pre-modulo, SECDED/DED rollback (`pos=0` honest), `O_NOFOLLOW`/overflow file loading, `KNOWN_THROTTLE_MASK`, real ASan+UBSan `test-cpu` (no empty `main()` stub!), register/spill (`<=48` regs, `0` spill/`LDL`/`STL`), and matched symmetric NVML framing across arms.
2. **Verification Harness & `--check` (`verify_s234_siliqwen_v3.py`, `test_s234_cpu.py`, `PREREGISTRATION.json`):** Attack AST self-audit/hygiene gates, R5 must-fail controls (zero synthetic self-throws!), `--check` re-derivation (strict JSON equality, closed receipt keyset bound to `STAGE1_VERDICT.json`, ALL `SHA256SUMS` entries hashed, `19/19` Bartleby RoPE/config parity, honest `KG-SW3-1..5` verdicts).
3. **HF Staging & Public Hygiene (`staging-siliqwen-3.0/` + `SILIQWEN_REPO_SYNC_NOTES.md`):** Hunt for ANY internal IDs (`S234`/`S220`/`S223`/`S225`/`Track S*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx`) in filenames, README, NOTICE, receipts, or sync notes; verify `silqing#4` root `config.json`, inherited Apache-2.0 license, `UNCONTROLLED_LAPTOP` NVML disclaimer (and ZERO laptop `W`/`J/tok`/`Wh` claims in `SILIQWEN_REPO_SYNC_NOTES.md` per `F(c)`!), and exact metric parity with `STAGE1_VERDICT.json`.

Launch BOTH external CLIs in parallel:
- **Auditor A (`vibe` `mistral-large-4-0`):** `$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`
- **Auditor B (`qwen` `qwen4-max`):** `qwen -m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900`

## 3. Synthesis, Cleanup & Handoff
1. Synthesize BOTH into `$HOME/Projects/expedition/verification/reports/AUDIT-S234-SILIQWEN-V3-R1.md` with verified `C/H/M/L` counts, file:line citations, false-positive rejections with proof, and clear `PASS (0H/0M)` or `FAIL_FIX_REQUIRED` verdict.
2. Verify `aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT-S234-SILIQWEN-V3-R1.md" --safety-scan --include-host-hygiene` `PASS` (`0` leaks).
3. Clean up `$HOME/.cache/aletheia-snaps/s234_r1_audit/` (`chmod -R u+w`, delete, `rmdir`).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `C/H/M/L`, verdict, top findings, report path + SHA-256) + `swarm_wait` in the same final turn.
