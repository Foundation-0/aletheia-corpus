# Brief: `run-track2b-stage2` — Run `cpu-basic` Stage-2 SQNR Certification for Remaining 5 Core-8F `.slqw v5` Repos (`~$0.003` / `<=$0.50` Cap)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` AND load **`apros`** (`$HOME/.agents/skills/apros/SKILL.md`) if updating any HF model card text. Keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO local weights/GPU!

## Authorization & Context
- `#6692` (`scratch/LIVE_TRACK2B_V5_RECEIPT.md` `13531d4d`) packed all `6/6` fresh Core-8F models for `$1.9020` wall (`92.4%` under the PI-greenlit `$25.04` Track 2B budget!).
- `ahrazzle/siliqwen4-v2-b2pro` already passed `cpu-basic` Stage-2 SQNR verification (`233s`, **`$0.0006`**, `4/4` codecs `PASS`, `min=9.95 dB`, `mean=39.60 dB`, strided `MXFP8=31.48 dB`).
- The remaining 5 newly packed private HF repos need the exact same audited `cpu-basic` Stage-2 SQNR verification (`~$0.003` total, **hard cap `<=$0.50`**):
  1. `ahrazzle/siligptoss-20b-v2` (`@a7f7c334`)
  2. `ahrazzle/silimistral-24b-v2` (`@6e4f6118`)
  3. `ahrazzle/silinemotron35-30b-v2` (`@18e31db5`)
  4. `ahrazzle/silimuse-30b-v2` (`@80a7df40`)
  5. `ahrazzle/siligemma4-31b-v2` (`@bf5bf5d4`)

## Strict Guardrails
- **Work ONLY from `$HOME/Projects/expedition/scratch/track2b_v2/`** — DO NOT touch `$HOME/Projects/sili-vertical/` (used concurrently by `sili-vertical-pub-prep`)!
- **KEEP ALL 5 HF REPOS `private`!** Do NOT flip any HF repo public (requires blinded `SOP-13` audit + PI sign-off first!).
- **Hard Spend Cap:** Strictly **`cpu-basic` ONLY** (`$0.01/hr`), hard cap **`<= $0.50`** total (`0` GPU jobs!).
- **Mandatory Teardown:** Confirm `hf jobs ps` = `[]` (0 running jobs) before start AND after completion!
- **Zero Secrets / Zero Host Weights (`WEIGHTS=0`).**

## Execution Steps
1. **Pre-Flight (`$0`):**
   - Inspect `$HOME/Projects/expedition/scratch/track2b_v2/` Stage-2 `cpu-basic` verifier script used for `siliqwen4-v2-b2pro` (`6b141f2b`, `LIVE_TRACK2B_V5_RECEIPT.md`).
   - Run canary Stage-2 `cpu-basic` verification on **`ahrazzle/siligptoss-20b-v2`** first! Confirm exact codec coverage (`full codec_histogram`), calibrated per-codec SQNR floors (`D4*=6`, `D4=8`, `E8=14`, `MXFP8=20`, `FP32=60 dB`), zero `NaN`, and exact cost (`~$0.0005`).
   - If canary fails or shows a genuine SQNR floor violation on any model, record exact per-codec/per-tensor diagnostics HONESTLY (`Law 4` — NEVER loosen calibrated floors!).
2. **Complete Remaining 4 `cpu-basic` Stage-2 Runs:**
   - Run Stage-2 `cpu-basic` SQNR verification on `silimistral-24b-v2`, `silinemotron35-30b-v2`, `silimuse-30b-v2`, and `siligemma4-31b-v2` (can run cleanly sequentially or 2-at-a-time on `cpu-basic` within `<=$0.50` cap).
   - For every repo that **PASSES** calibrated Stage-2 SQNR floors, upload its verified `stage2_sqnr_receipt.json` and update its private HF `README.md` (`apros`-compliant, `0` internal IDs, `0` host paths, replacing `NOT_RUN` with exact verified Stage-2 SQNR metrics & SHA-256!). Leave any `FAIL` repo clearly marked with exact failure diagnostics.
3. **Teardown, Receipt & Final Turn (`SOP-17`):**
   - Confirm **`hf jobs ps = []`** and `WEIGHTS=0`.
   - Save logs/receipts under `$HOME/Projects/expedition/scratch/live_track2b_stage2/` and write `$HOME/Projects/expedition/scratch/LIVE_TRACK2B_STAGE2_RECEIPT.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the receipt/logs.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with `pass/5` count, per-model min/mean SQNR dB, exact USD spent, and receipt SHA-256 + `swarm_wait`.
