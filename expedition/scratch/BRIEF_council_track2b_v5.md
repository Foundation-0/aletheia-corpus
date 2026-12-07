# Assignment: Blinded Pre-Spend Audit — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (`$0.00`)

## Scope & Target
- **Repo:** `$HOME/Projects/expedition/repos/sili-vertical` branch `feat/track2b-v5-adapters @ a1b6bcbc381e708f4c981cb3eb853b3833b53bd4` (checkout into ephemeral read-only snapshot ONLY — DO NOT switch working tree on `repos/sili-vertical` `main`!)
- **Packer Suite:** `$HOME/Projects/expedition/scratch/track2b_v2/`
- **Build Receipt:** `$HOME/Projects/expedition/scratch/TRACK2B_V5_BUILD_RECEIPT.md` (`sha256: 22e2f7be...`)

## Hard Rules (`SOP-11`, `H4`, `profiles/council-router.md`)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT run `--live-pack` / `--live-eval-lora` or spawn any HF Job!
2. **HARD `H4` ZERO CLAUDE:** Use strictly non-Claude native external CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
   - Auditor 1: `qwen` CLI -> `qwen4-max` (freshly reset! `--max-session-turns 36 --max-wall-time 900`, instruct `<=500L` slices)
   - Auditor 2: `$HOME/.local/bin/vibe` CLI -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)
   - Fallback if either hits a transient limit: `muse` (`muse-wonder-full-1.0`) or `commandcode` (`deepseek-v4-pro`, upgraded tier!). **BAN `opencode-go` and `grok` (exhausted) and `claude` (`H4`).**
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
3. **Single Ephemeral Snapshot:**
   - Export `feat/track2b-v5-adapters` via `git -C $HOME/Projects/expedition/repos/sili-vertical archive a1b6bcbc381e708f4c981cb3eb853b3833b53bd4` + copy `scratch/track2b_v2/` cleanly into `$HOME/.cache/aletheia-snaps/track2b_v5_audit/` (strip `.git`, caches, secrets).
   - Focus both auditors specifically on:
     - **HF Jobs Launch Correctness (`--live-pack`, `--live-eval-lora`):** Real CLI flags (`hf jobs run` syntax!), image/dependencies, writable cache paths, HF token env passing (no secret leaks!), real per-family budget cap enforcement BEFORE launching, real teardown/timeout, exact model repo IDs & licenses, and `apros` (`SOP-24`) + `SOP-13` zero-internal-ID model card generation!
     - **C11 + CUDA `A1..A4` Kernels & `.slqw v5` Format:** Overflow/UB/bounds/NaN-scale (`-17`/`-18`/`-19`)/alignment/warp-mask correctness across `A1` (GeGLU/ReLU^2/ClampedSwiGLU/softcap), `A2` (Mamba-2), `A3` (SWA/`k_eq_v`/NoPE/`k_bias`+sink), `A4` (`D4*` `1.5625 bpw`), backward compat with `.slqw v4` `32 B` trailer, `<=48` regs `LDL/STL=0`, and `6/6` `SOP-22b` ban enforcement.
   - Delete snapshot completely post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, verify `SNAP_GONE=1`).
4. **Independent Host CPU Verification (`$0`):**
   - Independently verify `ASan+UBSan`, `make sass-audit` (`26/26 <=48` regs, `LDL/STL=0`), `3x -I` bit-exact determinism on bare Python (`test_sili_vertical.py` + `converged_v2_packer.py`), `--dry-run-all` `RC=0`, `audit-check --safety-scan PASS` (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks).
5. **Verdict, Reports & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R1_DEC05.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK2B_V5_R1_CRITIQUES.md` (`audit-check PASS`), append verdict to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host verification; else **`BLOCK_SPEND`** with exact `P0`/`P1` file:line findings.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
