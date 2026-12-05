# Brief: `council-eka1-r2` — Blinded Multi-Arch Tier-P1 R2 Delta Audit of `scratch/eka1_adapter/` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (R1 Closure Verification)
- Directory: `$HOME/Projects/expedition/scratch/eka1_adapter/`
  - `eka1_mla_latent_moe_adapter.py` (`5e037f58`)
  - `test_eka1_adapter.py` (`7dc103cb`)
  - `DRY_RUN_EKA1_MANIFEST.json` (`415d16cf`)
  - `EKA1_ADAPTER_RECEIPT.md` (`8ef6f419`)
- Prior R1 findings to confirm CLOSED (do NOT leak prior audit text/verdicts into external CLI snapshot/prompts!): `P0-1` (`global_head_dim=320`, `attn_mask=0x25`/`37`), `P1-1..P1-6` (`rotary_interleaved` live path, manifest/`v5_ext`/overlap validation, `REQUIRES_HEADER_ENUM_BUMP` gate, BF16->`FP32_RAW` router accuracy, bounded safetensors + `O_NOFOLLOW`, full `codec_histogram` SQNR gate), and `P2-1..7` (`+448 MiB` CUDA reserve -> NVFP4 PASS / BF16 FAIL, streaming I/O, golden vectors, independent MLA & Mamba-2 SSM refs).
- **DO NOT MODIFY** target code or `sili-vertical`/`track2b_v2`.

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only):**
   - Verify SHA-256 of all files in `scratch/eka1_adapter/`.
   - Run `test_eka1_adapter.py` `5x -I` (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `17/17` R5 controls, identical output SHA-256, `0` bare `assert`s).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/eka1_adapter --safety-scan`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/eka1_r2_audit/` (ZERO model/vendor/tier/CLI names or prior audit verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_EKA1_ADAPTER_R2_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_EKA1_R2_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`PASS` / `BLOCK_INTEGRATION`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait` in the same final turn.
