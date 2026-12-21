# W19-LPI233-LOG-ARCHAEOLOGY: SOP-12 Ledger/Preregistration for LPI-233 + Bounded Archive Check for "Electricity=Turbulent, Data=Laminar"

## Mission (Fast, Lightweight, Strictly Bounded RAM)
1. **SOP-12 Ledger & Preregistration for `LPI-233`:**
   - Record **`LPI-233`** ("Diffusion as Relaminarization: Turbulent-to-Laminar Fluid Operators Ported to Neural Networks & Diffusion Flows, plus Electricity=Turbulent vs Data=Laminar Operator Audit") as `ALIVE` in:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (append valid JSON line, verify all lines parse cleanly!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (strictly enforce `<= 25` open WIP rows by archiving/closing 1 stale completed row for 1 new row!)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (append SHA-256 preregistration with falsifiable Stage-1 kill gates!)
2. **Strictly Safe, Bounded Search for Prior "Electricity = Turbulent / Data = Laminar" Expositions:**
   - IMPORTANT RAM GUARD: NEVER run unbounded `rg` across large/binary files! ALWAYS pass `--max-filesize 2M -g '*.md' -g '*.txt'` and search ONLY text/markdown docs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/{cartography,docs,studies,publish}/` and `[REDACTED_SECRET:unix_home_path]/Documents/` (if readable).
   - Search for `laminar`, `turbulent`, `relaminar`, `electricity.*flow`, `turbulen.*data` with `-m 5` per file.
   - Report exact file paths and 1-2 line snippets of any recovered prior exposition (or state honestly `0 hits in local markdown archive`).
3. **SOP-19 Interposition:**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
       --title "Diffusion as Relaminarization: Turbulent to Laminar Flow Operators (LPI-233)" \
       --text "relaminarization turbulent to laminar flow Reynolds-Orr energy equation non-normal bypass transition numerical abscissa Helmholtz-Hodge irrotational curl-free projection Batchelor-Proudman contraction nozzle honeycomb transverse velocity damper spectral vanishing hyperviscosity Moretti-Kays acceleration electricity turbulent data laminar" \
       --json > "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/sop19_interpose_lpi233.json"
     ```
4. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_LPI233_LOG.md` (strictly `<= 16` lines: updated ledger SHAs, open WIP count `<=25`, recovered prior laminar/turbulent exposition paths or `0 hits`, and top SOP-19 pillar hits).

## Hard Constraints
- Zero em dashes (`\u2014`) in any generated file.
- Zero writes to `/tmp`.
- ALWAYS use `--max-filesize 2M -g '*.md' -g '*.txt'` on any `rg` command (NEVER scan `.sqlite`, `.json`, `.log`, or `node_modules`).
- Keep your final stdout reply concise (`<= 10` lines).
