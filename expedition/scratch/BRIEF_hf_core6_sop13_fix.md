# Brief: `hf-core6-sop13-fix` — Close All `3 P0 + 7 P1` on 6 Private Core-8F HF Repos (`SOP-13`/`SOP-24`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`, `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md`, AND mandatory **`apros`** (`$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`) first! Keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`.

## Hard Guardrails
- **KEEP ALL 6 HF REPOS `private: true`!** Do NOT flip any HF repo public (requires R2 blinded audit `CLEAR_FOR_PUBLIC_HF` + PI sign-off first!).
- **DO NOT re-pack `.slqw` weights (`0` GPU jobs, `WEIGHTS=0` locally)!** Only fix metadata/LICENSE/cards/receipts/`SHA256SUMS` + run at most tiny **`cpu-basic`** (`<=$0.10` hard cap) non-scalar 2D weight-matrix SQNR certification if needed to close `P1-5`!
- **DO NOT touch `$HOME/Projects/expedition/repos/sili-vertical`** (used concurrently by `siliv-pub-fix`). Work ONLY in `$HOME/Projects/expedition/scratch/track2b_v2/` & `$HOME/Projects/expedition/scratch/hf_core6_fix/`.

## Audit Report to Close (`3 P0 + 7 P1`)
Read `$HOME/Projects/expedition/verification/reports/AUDIT_HF_CORE6_SOP13_R1_DEC05.md` (`sha256:0aea5d11590469300b615a67d7eb77af3673c7ca58b002511dce3c70c3741f6f`) in `<=120L` slices and close EVERY SINGLE blocking finding across all 6 private repos (`siligptoss-20b-v2`, `silimistral-24b-v2`, `silinemotron35-30b-v2`, `silimuse-30b-v2`, `siligemma4-31b-v2`, `siliqwen4-v2-b2pro`):
1. **`P0-1` (Upstream `LICENSE` Files + Valid `license_link`s):**
   - Fetch exact canonical upstream `LICENSE` / `NOTICE` text for all 6 base models (Apache-2.0 for `gpt-oss-20b`/`qwen4`/`mistral`/`muse` — verify exact upstream license of each model on HF Hub!, verbatim `OpenMDW-1.1` + notice for `nemotron35-30b`, verbatim Gemma Terms of Use `LICENSE` for `gemma4-31b`), upload `LICENSE` (and `NOTICE` if upstream has one) into EVERY repo, and verify EVERY `license_link` returns HTTP `200` (zero `404`s!).
2. **`P0-2` & `P0-3` (Unified Synced Receipts + Zero Internal Leaks):**
   - Update `verification_receipt.json` across ALL 6 repos to reflect verified Stage-2 status (zero stale `NOT_RUN` / `PENDING_STAGE2`, zero `-staging` leak on `qwen4`, zero `track2b.*`, zero `apros_*`, zero `budget_usd_exact`, exact `verified_sha256sums_entries` matching actual `SHA256SUMS` line count, and full `SHA256SUMS` recomputed over all uploaded repo files!).
3. **`P1-1` (`config.json` Stale `quantization_config`):** Strip/replace stale upstream `mxfp4`/`fp8` `quantization_config` with honest `.slqw v5` packaging note (or remove conflicting upstream `quantization_config` cleanly so loaders never misread `.slqw` as `mxfp4`/`fp8`!).
4. **`P1-2` (Disclose Stripped Vision/Multimodal Tensors):** Explicitly and honestly disclose the exact stripped vision/multimodal tensor counts (`222..809` on the `4/6` text-only quantized multimodal models) in `README.md` (`apros` voice) & `verification_receipt.json`!
5. **`P1-3` (`qwen4` Card/Receipt Sync + `gemma4` Accurate LM Head):** Sync `qwen4` card with final receipt & fix `gemma4` card to accurately describe its actual tied/packed LM head codec (zero phantom `E8_H64` LM head claim!).
6. **`P1-4` (Receipt Typos):** Fix the exact typos flagged in `LIVE_TRACK2B_STAGE2_RECEIPT.md:40,43,52`.
7. **`P1-5` (Real Non-Scalar Weight-Matrix SQNR Selection in `stage2_certify.py`):** Upgrade `stage2_certify.py` so every codec selects real multi-dimensional weight tensors (e.g. `ndim >= 2` / `numel >= 256` where available, never hiding behind `[1]` scalar norms!), re-verify `3x -I` `test_stage2_certify.py`, and run a quick `cpu-basic` pass (`~$0.003`, `<=$0.10` cap, `hf jobs ps = []` teardown!) across all 6 private repos so EVERY repo's `stage2_sqnr_receipt.json` + `verification_receipt.json` + `README.md` certifies REAL 2D weight-matrix SQNR per codec!
8. **`P1-6` (`_RX_INTERNAL_ID` Hardening):** Patch `_RX_INTERNAL_ID` to catch `track2b`, `apros_`, `budget_usd_exact`, `-staging`, `PRE-AUDIT`, `TEAM-OPEN`, etc., and run it across all 6 repos' text/JSON files confirming **`0` hits**!
9. **`P1-7` (`E8_PLE_OFFLINE` & Hardware Wording):** Reconcile exact `E8_PLE_OFFLINE` bpw wording (`5.25` vs `5.250005` / exact header/scale accounting) and honest `8 GiB Ampere` / `R^2_adj` scope claims in `README.md` (`apros` voice!).
10. **Final Verification & Turn (`SOP-17`):**
    - Confirm `6/6` repos `private: true`, `hf jobs ps = []`, `WEIGHTS=0`, `6/6` `SHA256SUMS` complete & matching, `0` leaks, `audit-check --safety-scan --include-host-hygiene PASS`.
    - Write receipt `$HOME/Projects/expedition/scratch/HF_CORE6_SOP13_FIX_RECEIPT.md` (with R1 closure table + exact new commit SHAs for all 6 private repos + exact `cpu-basic` spend).
    - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
