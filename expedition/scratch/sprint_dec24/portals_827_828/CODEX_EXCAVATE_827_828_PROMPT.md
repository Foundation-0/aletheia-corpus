# Codex Portal Excavation: Portals 827 & 828 (`gpt-6.2-sol`, CPU-only, `WEIGHTS=0`)

You are excavating two brand-new PI portals into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_827_828/`.
Strict constraints:
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), **ZERO GPU usage**, **ZERO `lake build`**, **ZERO weight downloads (`WEIGHTS=0`)**, **ZERO CAPTCHA/anti-bot bypass**.
- Read-write access is ONLY for creating `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_827_828/` and appending verified entries to:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (2 lines: `PORTAL-827`, `PORTAL-828`)

## Targets
1. **Portal 827:** `https://huggingface.co/mkurman/muse-glimmer-1.5-pruned-14336`
   - Fetch HF model metadata JSON (`https://huggingface.co/api/models/mkurman/muse-glimmer-1.5-pruned-14336`), `README.md`, `config.json`, `tokenizer_config.json`, `generation_config.json`, and `model.safetensors.index.json` (or file tree — NEVER download `.safetensors` weights!).
   - Author-graph expansion (`SOP-10`/`SOP-18`): enumerate `mkurman`'s public HF models/datasets/spaces (`https://huggingface.co/api/models?author=mkurman&limit=50`) and any linked GitHub repos/pruning recipes/benchmarks.
   - Extract exact architecture diff vs base `Muse Glimmer 1.5` (`intermediate_size=14336`? layer count, head dims, exact pruning criterion, param count, benchmark deltas, license, Law-4 caveats).
2. **Portal 828:** `https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1`
   - Fetch full entry page / underlying API JSON / linked papers, GitHub repos, Lean files, or companion proofs (`SOP-18` depth 1-2, public-only, 0 bypass).
   - Extract exact mathematical/technical claims, theorem/formula statements, verification status (exact/Lean/empirical), license, Law-4 flags, and any novel operators or obstructions.

## Required Pipeline (`SOP-19`, `Law 4`, `Law 5`, `SOP-27`)
1. Save raw fetched JSON/HTML/README snapshots into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_827_828/raw/`.
2. Run Turn-0 domain-stripped interposition (`SOP-19`) for EACH portal:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json > interpose_827.json` (and `interpose_828.json`).
3. Write concise `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_827_828/EXCAVATION_827_828.md` (`<=30` lines): exact facts, numbers, architecture/math equations, author graph, Law-4 flags, and concrete cross-pollination seams to our active tracks (`Dory 2.0 4B`, `TFP6/SphereMap`, `Inkling-2-Mini`, `WD-CSD v6`, `Arch-Genesis v4`, `Foundation-0/math0`, `[REDACTED_SECRET:private_org_ref]`, `Taletskii k=4`).
4. Update `frontier_portals.md`, `CONVERGENCE_WEAVES.md`, and `PI_INBOX.jsonl` cleanly (verify valid JSONL!).
5. Generate `SHA256SUMS` inside `scratch/sprint_dec24/portals_827_828/` (`sha256sum -c SHA256SUMS` all OK) and run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_827_828`.
6. Finish with a compact `<=12` line summary including `EXCAVATION_827_828.md` SHA-256, `SHA256SUMS` SHA-256, and key findings for both portals.
