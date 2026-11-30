# Worker Brief: `weaver-pass-102` — Hyperspheric Fold Pass `#102` + Rule-8 `aletheia-corpus` Archival Sync

## 0. Mandatory Profile & Strict Boundaries
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **STRICTLY CPU-ONLY (ZERO GPU, ZERO ML weight files in `expedition/` or `aletheia-corpus`, ZERO Claude).**
- **Standalone network commands (`SOP-20`):** Run `git push` / `gh` commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around pushes!).
- Keep reads bounded (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `0` `.pyc`, `0` host-path leaks in `cartography/`/`verification/`/`aletheia-corpus`). Note: for `aletheia audit-check` on `AUDIT_LOG.md`, pass `--safety-max-file-bytes 33554432` and DO NOT pass `--include-host-hygiene` on legacy `AUDIT_LOG.md` `L5496` (pass `--include-host-hygiene` on new reports/deltas!).

## 1. Mission Part A — Hyperspheric Fold Pass `#102` (`SOP-7` / `SOP-16` / `SOP-22`)
Inspect the Pass `#101` conventions (`tail -n 30` of `UNIFIED_OPERATOR_ATLAS.md`, `UNLOCK_FRONTIER.md`, `frontier_portals.md`, `AUDIT_LOG.md`, and `VALUE_CAPTURE_LEDGER.json` top/tail + `tools/` scripts that rebuild `epistemic_rag.sqlite`) and cleanly fold ALL completed Wave-28 / Flagship / `Foundation-0` deliverables into Pass `#102`:
1. **Four Published Next-Gen Flagships (Strict Order `1 -> 2 -> 3 -> 4`, All R2/R5/R6 `0C/0H/0M` Cleared, Live `trackDownloads=True`, All CI+CodeQL GREEN):**
   - **#1 `Track S232` (`Silqing-2.0`):** `AUDIT-S232-SILQING-V2-R5.md` (`PASS 0C/0H/0M`), HF `https://huggingface.co/ahrazzle/Silqing-2.0` (`a8763046`), GH PR `Moissanite-Labs/silqing#5` (`7/7` GREEN, closes `#3/#4`, supersedes `#2`), receipt `scratch/PUBLISH_FLAGSHIP_1_SILQING_RECEIPT.md`.
   - **#2 `Track S233` (`SiliGemma-3.0`):** `AUDIT-S233-SILIGEMMA-V3-R2.md` (`0C/0H/0M`), HF `https://huggingface.co/ahrazzle/SiliGemma-3.0` (`eb8dabfd`), GH PR `Moissanite-Labs/siligemma#7` (`3/3` GREEN, closes `#6`), receipt `scratch/PUBLISH_FLAGSHIP_2_SILIGEMMA_RECEIPT.md`.
   - **#3 `Track S234` (`SiliQwen-3.0`):** `AUDIT-S234-SILIQWEN-V3-R6.md` (`PASS 0C/0H/0M`), HF `https://huggingface.co/ahrazzle/SiliQwen-3.0` (`6a2b16fd`), GH PR `Moissanite-Labs/siliqwen#4` (`4/4` GREEN, closes `#3`), receipt `scratch/PUBLISH_FLAGSHIP_3_SILIQWEN_RECEIPT.md`.
   - **#4 `Track S235` (`SiliSphere-2.0` / `HoloSphere-V6 15M`):** `AUDIT-S235-SILISPHERE-V2-R2.md` (`PASS 0C/0H/0M`, honest `4/5` passed / `KG-HS6-4` missed disclosure), HF `https://huggingface.co/ahrazzle/SiliSphere-2.0` (`c9ff0dc1`), GH PR `Moissanite-Labs/holosphere#24` (`16/16` GREEN, closes `#14/#20/#22`), receipt `scratch/PUBLISH_FLAGSHIP_4_HOLOSPHERE_RECEIPT.md`.
   - Collection `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` updated with all 4 next-gen flagships!
2. **Pillar B — `Foundation-0` Tri-Cornerstone Breakthrough (`Track S236`):**
   - `AUDIT-S236-F0-TRICORN-R6.md` (`PASS 0C/0H/0M`, `83` pure-`Init` Lean `4.36.0` theorems `[Quot.sound, propext]`, `0` `Classical.choice`, `100.0%` mutation kill `15/15 + 101/101`),
   - **4/4 Non-Draft, `72/72` CI+CodeQL GREEN PRs:** `Foundation-0/aletheia#140` (`15/15`), `Foundation-0/continuum#27` (`22/22`), `Foundation-0/cave-expedition#36` (`17/17`), `Foundation-0/math0#71` (`18/18`), receipt `scratch/PR_F0_TRICORN_RECEIPT.md`.
3. **Wave-28 Portals, Deduplicated Ingestion & Opportunistic Competition Receipts:**
   - Record Wave-28 portals (`scratch/WAVE28_MATH_0THERNES_AXIOM.md`, `scratch/WAVE28_BARTLEBY_SHINMEGAMI.md`), `374` `PRE_EXPEDITION` net-new ingestion triage (`scratch/INGESTION_DEDUP_TRIAGE.md` — NO private repo URLs in public corpus!), and `lefttosolve2` Wave-1 (`7/7` CI-accepted PRs, `scratch/LEFTTOSOLVE_WAVE1_RECEIPT.md`) + Wave-2 halt receipt (`scratch/LEFTTOSOLVE_WAVE2_RECEIPT.md`) cleanly in `frontier_portals.md`, `AUDIT_LOG.md`, `VALUE_CAPTURE_LEDGER.json`, `UNIFIED_OPERATOR_ATLAS.md`, and `UNLOCK_FRONTIER.md` (`SOP-22` next depth-1/2 unlocks focusing on Pillar A `SiliStack` + Pillar B `Foundation-0` `aletheia`/`cave-expedition`/`continuum`!).
4. **Rebuild & Verify `cartography/epistemic_rag.sqlite`:**
   - Run the existing RAG builder script (`$HOME/Projects/expedition/tools/` — inspect exact command via `rg -n`!) and confirm `PRAGMA integrity_check == ok`, `0` `-wal`/`-shm` files left!

## 2. Mission Part B — Rule-8 Secret-Scrubbed Archival Sync to `Foundation-0/aletheia-corpus` (`SOP-8`)
1. Locate the existing `aletheia-corpus` compiler script & local clone (check `$HOME/Projects/expedition/publish/aletheia-corpus` or `tools/` scripts used in Pass `#101` @ `fcb5e010`).
2. Run the secret-scrubbed archival compiler cleanly, verify:
   - `3x -I --verify-only` (or exact compiler verify flags used in Pass `#101`),
   - `sha256sum -c SHA256SUMS` (`100% OK`),
   - `SECRET_SCRUB_RECEIPT.json` confirms **`0` live secrets**, **`0` private repo URLs**, **`0` host home paths**, **`0` model weight binaries** (`WEIGHTS=0`),
   - `git merge-tree` / fast-forward clean check (`RC=0`, `0` conflicts),
   - Commit with `git commit -s` and push strict-FF standalone (`git -C <dir> push origin <branch>`) to `Foundation-0/aletheia-corpus` (matching Pass `#101`'s exact branch on PR `#1`!).

## 3. Handoff
Confirm `0` `.pyc`, `0` WAL/SHM, `aletheia audit-check` PASS on updated files, and close with `post_message` (`<=8L / <=1,500 B` `[done]` with `VCL` version/track count, `ATLAS` section, `UNLOCK_FRONTIER` card count, `epistemic_rag.sqlite` node/edge count + SHA-256, and `aletheia-corpus` commit SHA + `SHA256SUMS` + `0` secrets receipt) + `swarm_wait` in the same final turn.
