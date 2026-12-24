# W19-ORG-CAPTURE-CHECK: Map Canonical Moissanite-Labs Target Repo for W19 DSSC + Relaminarization + Silicon Mirror Capture (SOP-14, SOP-23)

## Mission (Fast 60s Read-Only Org & Local Repo Inventory)
1. List all public repos in `Moissanite-Labs` (`gh repo list Moissanite-Labs --limit 40 --json name,description,isPrivate,updatedAt`) AND check local clones under `$HOME/Projects/` (`maxdepth 2`) to identify the exact canonical repo(s) for capturing our W19 breakthroughs without creating unnecessary new repos (`SOP-14` Repo Sprawl Guard!):
   - Specifically inspect `Moissanite-Labs/hone`, `Moissanite-Labs/stack`, `Moissanite-Labs/kernels`, `Moissanite-Labs/train` (if it exists), `Moissanite-Labs/quant`, and `Moissanite-Labs/interp` (README headers + open PRs + Breakthrough Tracker issues).
2. Recommend the cleanest single-PR home (folder-first inside an existing canonical repo) for:
   - The `456/456` exact-rational operator verifiers (`LPI-229..235`)
   - The unified `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` & `SOP27_WHY_PEEL_W19_GRAND_BRAID.md`
   - The compiled zero-dependency C++20 Stage-1 (`dssc_stage1_cpp20`) & Stage-2 neural (`dssc_stage2_neural_cpp20`) engines!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_ORG_CAPTURE_MAP.md` (strictly `<= 16` lines: repo list, local paths, open Breakthrough Tracker issues, and exact folder-first PR target recommendation).

## Hard Constraints
- Read-only (do NOT open PRs, create repos, or edit git trees yet).
- Zero em dashes (`\u2014`) in the receipt.
- Zero writes to `/tmp`.
- Keep stdout concise (`<= 10` lines).
