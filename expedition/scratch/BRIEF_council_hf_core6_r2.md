# Brief: `council-hf-core6-r2` — Blinded Tier-P1 R2 `SOP-13`/`SOP-24` Audit of 6 Private Core-8F HF Repos (`$0`, `WEIGHTS=0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only Metadata/Cards ONLY — ZERO Weight Downloads & ZERO Public Flips!)
Inspect metadata/text/JSON files (`README.md`, `LICENSE`, `NOTICE*`, `SHA256SUMS`, `config.json`, `verification_receipt.json`, `stage2_sqnr_receipt.json` — tiny files ONLY, **NEVER download `.slqw`/`.safetensors` weights!**) of the 6 private HF repos at their R1-fixed commits:
1. `ahrazzle/siligptoss-20b-v2 @ fba8bacb`
2. `ahrazzle/silimistral-24b-v2 @ 480215a1`
3. `ahrazzle/silinemotron35-30b-v2 @ 556f806b`
4. `ahrazzle/silimuse-30b-v2 @ 32db33cb`
5. `ahrazzle/siligemma4-31b-v2 @ 63608254`
6. `ahrazzle/siliqwen4-v2-b2pro @ 2c8db332`
- Plus `scratch/track2b_v2/stage2_certify.py` (`53af78b4`), `test_stage2_certify.py` (`76e580f1`), and `scratch/HF_CORE6_SOP13_FIX_RECEIPT.md` (`6215231a`).
- Verify R1 closures (`P0-1..3`, `P1-1..7`, `P2-1..5`) WITHOUT leaking prior audit verdicts into the external CLI snapshot/prompts!

## Mandatory Execution (`SOP-11` + `SOP-13` + `SOP-24` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, `WEIGHTS=0`, `6/6 private=True`):**
   - Fetch ONLY tiny text/JSON files from all 6 repos into `$HOME/.cache/aletheia-snaps/hf_core6_r2_audit/<repo>/` + copy `stage2_certify.py` & `test_stage2_certify.py`.
   - Confirm `private: true` on all 6 repos, exact SHAs match, `hf jobs ps = []`, `42/42` `SHA256SUMS` coverage, HTTP `200` on `license_link`s, `0` internal IDs/host paths/secrets/stale `NOT_RUN`, `3x -I` `test_stage2_certify.py` bit-exact (`ec3b1282`), and `audit-check --safety-scan --include-host-hygiene PASS`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` against `$HOME/.cache/aletheia-snaps/hf_core6_r2_audit/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!):
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HF_CORE6_SOP13_R2_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HF_CORE6_R2_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_PUBLIC_HF` / `BLOCK_PUBLIC_HF`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
