# Brief: `council-hf-core6-r1` — Blinded `SOP-13`/`SOP-24` Audit of 6 Private Stage-2 Certified Core-8F HF Repos (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only Metadata/Cards ONLY — ZERO Weight Downloads & ZERO Public Flips!)
Inspect metadata, `README.md`, `SHA256SUMS`, `stage2_sqnr_receipt.json`, and `manifest`/`config` JSON files (tiny text files ONLY via `hf` CLI / HF Hub API — **NEVER download `.slqw`/`.safetensors` weights!**) of the 6 newly packed & Stage-2 certified private HF repos:
1. `ahrazzle/siligptoss-20b-v2` (`@e315db73`)
2. `ahrazzle/silimistral-24b-v2` (`@8d904e39`)
3. `ahrazzle/silinemotron35-30b-v2` (`@32ead002`, verify `openmdw-1.1` / NVIDIA Nemotron license!)
4. `ahrazzle/silimuse-30b-v2` (`@19b07ce9`)
5. `ahrazzle/siligemma4-31b-v2` (`@24b6ab90`, verify Gemma license!)
6. `ahrazzle/siliqwen4-v2-b2pro` (`@a051e9d4`)
- Also audit `$HOME/Projects/expedition/scratch/track2b_v2/stage2_certify.py` (`526abaab`) & receipts (`scratch/LIVE_TRACK2B_V5_RECEIPT.md` `13531d4d`, `scratch/LIVE_TRACK2B_STAGE2_RECEIPT.md` `716252ed`).
- **DO NOT flip any HF repo public!** Keep all 6 strictly `private`.

## Mandatory Execution (`SOP-11` + `SOP-13` + `SOP-24` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Metadata & Receipt Fetch (`$0`, `WEIGHTS=0`):**
   - Download ONLY tiny text/JSON files (`README.md`, `SHA256SUMS`, `stage2_sqnr_receipt.json`, `LICENSE*`/`NOTICE*`, any `*.json` `<512 KiB`) from all 6 private repos into a clean staging snapshot `$HOME/.cache/aletheia-snaps/hf_core6_r1_audit/<repo>/` + copy `stage2_certify.py` (`526abaab`).
   - Confirm `private: true` on all 6 repos and `hf jobs ps = []`.
   - Run automated hygiene scan across all 6 repos' text/JSON files:
     - **`0` internal IDs** (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `#4xxx`, `sili-vertical` internal branch names, `chabi`, `[REDACTED_SECRET:unix_home_path]`).
     - **`0` secrets/tokens**.
     - Exact match between `README.md` reported SQNR numbers / file sizes / tensor counts / licenses / YAML frontmatter (`base_model`, `license`, `tags`) and `stage2_sqnr_receipt.json` + `SHA256SUMS`!
     - Confirm `stage2_certify.py` (`526abaab`) HTTP `206 Range` verifier math & calibrated per-codec SQNR floors (`D4*=6`, `D4=8`, `E8=14`, `MXFP8=20`, `FP32=60 dB`) have zero blind spots or vacuity!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check` on the snapshot text files (`--safety-scan --include-host-hygiene`).
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` against `$HOME/.cache/aletheia-snaps/hf_core6_r1_audit/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!):
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Audit focus (`SOP-13` + `SOP-24`):
     - Upstream license & attribution accuracy across all 6 families (`Apache-2.0`, `Mistral`, `openmdw-1.1` / NVIDIA Nemotron, `Muse`, `Gemma`, `Qwen`).
     - Zero internal IDs, host paths, stale `NOT_RUN` strings, or contradictions between `README.md` and `stage2_sqnr_receipt.json` / `SHA256SUMS`.
     - Soundness of `stage2_certify.py` (`526abaab`) HTTP `206 Range` SQNR certification (`0` false passes!).
     - Honest scope/benchmark reporting (no unverified perplexity/NVML claims; clear distinction between Stage-2 tensor-level SQNR certification and end-to-end runtime generation eval!).
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HF_CORE6_SOP13_R1_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HF_CORE6_R1_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_PUBLIC_HF` / `BLOCK_PUBLIC_HF`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
