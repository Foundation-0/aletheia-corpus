# Batched Ledger Recording + SOP-8 aletheia-corpus Sync (Dec 26–27 Breakthrough Wave)

Work inside `$HOME/Projects/expedition/`. Keep everything clean, accurate, exact, and zero-bloat.

## Task 1: Read compact receipts ONLY (do not read giant logs!)
Inspect these exact concise receipts/FINDINGS files (<=60 lines each) to get exact commit SHAs, PR URLs, HF URLs, and verified numbers:
1. `scratch/sprint_dec24/gemma4_e4b_v2_release/HF_UPLOAD_RECEIPT.md` (Public HF Flagship #3: `ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`)
2. `scratch/sprint_dec24/portal_dec26_openevidence_meridian/UPSTREAM_PRS_SHIP_RECEIPT.md` (`openevidence/meridian#32`, `openevidence/fulcrum#25`)
3. `scratch/sprint_dec24/civ_strike10_hydro_cert_q/deliverable/FINDINGS.md` and `SHIP_RECEIPT.md` (if present) (`[REDACTED_SECRET:private_org_ref]#29`, `HydroCert-Q`)
4. `scratch/sprint_dec24/civ_strike11_fusion_cert_q/deliverable/FINDINGS.md` and `SHIP_RECEIPT.md` (if present) (`[REDACTED_SECRET:private_org_ref]#30`, `FusionCert-Q`)
5. `scratch/sprint_dec24/civ_strike9_asynccore_zeroskip/deliverable/FINDINGS.md` and `SHIP_RECEIPT.md` (if present) (`Foundation-0/silic0n#17`, `AsyncCore-ZeroSkip`)
6. `scratch/sprint_dec24/civ_strike8_battery_cert_q/deliverable/FINDINGS.md` (`[REDACTED_SECRET:private_org_ref]#28`, `BatteryCert-Q`)
7. `scratch/sprint_dec24/portal_dec26_openstriker/deliverable/FINDINGS.md` (`Toolbloxindex/OpenStriker#1`)
8. `scratch/sprint_dec24/hqk_braid_rtx3080/deliverable/FINDINGS.md` (`Moissanite-Labs/kernels#62` — full WikiText-2 + `H_64+D_64` rotated 4-bit `HQK` screening + GQA sibling-union obstruction; plus Wave 8 comment on `kernels#52#issuecomment-8111912113` responding to `orda-aska`'s `quant#225` and `quant#226`).

## Task 2: Batch-update canonical disk ledgers
1. `cartography/HF_MODEL_CATALOG.md`: Add Public HF Flagship #3 (`ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`, commit SHA, live LFS SHA, both collections, metrics, blinded PASS receipt).
2. `cartography/PI_IDEAS_LEDGER.md`: Add/update concise verified entries under `LPI-353` / `LPI-354` (civilization impact wave, Triple Crown HF flagships, `openevidence/{meridian#32,fulcrum#25}`, `OpenStriker#1`, `definition#{28,29,30}`, `silic0n#17`, `kernels#62` + M1 Max `quant#{225,226}` cross-silicon convergence). Keep entries compact!
3. `cartography/frontier_portals.md`: Record shipped status of `openevidence/meridian` + `fulcrum`, `Toolbloxindex/OpenStriker`, `orda-aska` `quant#225`/`#226`.
4. `verification/AUDIT_LOG.md`: Append ONE structured, compact audit wave entry covering all verified releases above with exact PR/HF URLs, commit SHAs, blinded audit receipts, exact oracle verdicts, and Law-4 novelty/scope tags (`N0`/`N1`/`N2`).
5. Ensure ZERO `/home/<user>` paths, ZERO secrets, ZERO weights (`WEIGHTS=0` in `expedition/`).

## Task 3: SOP-8 Secret-Scrubbed `aletheia-corpus` Sync
Check how `aletheia-corpus` sync is normally run in `$HOME/Projects/expedition/scripts/` (e.g. `publish/aletheia-corpus/` compiler script) and run the standard secret-scrubbed compiler + verification (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets). If there is a clean commit & push path for `Foundation-0/aletheia-corpus`, verify no conflicts and push/report status; if the compiler script needs a flag or PR flow, run the compiler + `verify-only` + scrub receipt cleanly and report exact status.

Write a short `<= 25` line summary receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/LEDGER_CORPUS_SYNC_RECEIPT_DEC27.md`.
