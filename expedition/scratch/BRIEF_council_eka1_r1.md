# Brief: `council-eka1-r1` — Blinded Multi-Arch Tier-P1 Audit of Isolated `EKA-1` `A3-MLA + LatentMoE` Adapter (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit
- Directory: `$HOME/Projects/expedition/scratch/eka1_adapter/`
  - `eka1_mla_latent_moe_adapter.py` (`7e0f1943`)
  - `test_eka1_adapter.py` (`5f0c8554`)
  - `DRY_RUN_EKA1_MANIFEST.json` (`1f829217`)
  - `EKA1_ADAPTER_RECEIPT.md` (`049f41d6`)
- **DO NOT MODIFY** target code or `sili-vertical` / `scratch/track2b_v2/`. Read-only audit + host `$0` re-verification only.

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only):**
   - Verify SHA-256 hashes of all files in `scratch/eka1_adapter/`.
   - Independently re-run `test_eka1_adapter.py` `3x -I -B`, `-I -O -B`, and `-I -B -W error` (verify identical output hash across runs, `0` bare `assert`s, `0` skips).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/eka1_adapter --safety-scan`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/eka1_r1_audit/` containing the files from `scratch/eka1_adapter/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or audit prompts!).
   - Dispatch 2 independent non-Claude external CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Audit focus:
     - Exact `soketlabs/EKA-1` tensor-name/shape coverage (`9,910/9,910`, Megatron names, MLA absorbed KV cache formula, split Mamba-2 `in_proj.{z,x,B,C,dt}`, LatentMoE latent down/up + shared/routed experts, `gcd=64`).
     - Exact `Fraction` 64K-ctx VRAM math (NVFP4 `7.1407 GiB` / BF16 `7.3092 GiB`, KV + Mamba-2 recurrent state + conv state + workspace + CUDA runtime overhead realism!).
     - `.slqw v5` adapter interface parity with Track 2B v5, SQNR roundtrip integrity (no tautologies, no self-throw R5 controls), `CrossShardScaleResolver` soundness, and HF Jobs `$3.85` dry-run pricing math.
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write blinded audit report `$HOME/Projects/expedition/verification/reports/AUDIT_EKA1_ADAPTER_R1_DEC05.md`, raw critiques `$HOME/Projects/expedition/scratch/BLIND_AUDIT_EKA1_R1_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`PASS` / `BLOCK_INTEGRATION`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait` in the same final turn.
