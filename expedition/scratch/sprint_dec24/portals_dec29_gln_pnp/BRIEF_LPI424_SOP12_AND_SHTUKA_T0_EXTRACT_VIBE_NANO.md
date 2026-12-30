# Task: SOP-12 Registration of LPI-424 + T0 Extraction of ShtukaTheory, Maass.Legs & Live MIT Scoreboard

Execute cleanly and fast (light mechanical extraction & SOP-12 bookkeeping only — zero edits to any git repo outside `expedition/cartography` and `expedition/verification`).

## Part 1: Live MIT Scoreboard & Verbatim T0 Shtuka/Legs Extraction
Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door` (create it).
1. Fetch the live MIT verification page `https://math.mit.edu/~drew/gln/` and save to `shtuka_legs_door/mit_gln_live_snapshot.html` + parse the exact verification table status + timestamp (`Updated ...`) into `shtuka_legs_door/mit_gln_live_status.md`.
2. From the already-captured raw file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_challenge.lean`:
   - Extract verbatim slices (with exact original line numbers!) for:
     - All `Maass.Legs` blocks (around L13650–14150 and any other `Legs` occurrences) -> `shtuka_legs_door/t0_maass_legs.lean.txt`
     - All `ShtukaTheory` blocks (around L27580–28350 and any other `Shtuka` occurrences) -> `shtuka_legs_door/t0_shtuka_theory.lean.txt`
     - All `Results.*` declarations mentioning `shtuka`, `leg`, `cover`, `zero`, `riemann`, `abc`, `zilber`, `bsd`, `hodge`, `tate`, `sato`, `artin`, `functoriality`, `langlands`, `section`, `curvature` -> `shtuka_legs_door/t0_results_index.txt`
3. Query GitHub API (`gh api repos/constantterm/gln/git/trees/main?recursive=1` or default branch, saving JSON to `shtuka_legs_door/gln_repo_tree_filtered.txt` — do NOT clone the 18M-line repo onto disk!) to list all file paths in `constantterm/gln` matching `Shtuka|Legs|Cover|World|Theta|WeilBound|Seed|Cube|Hecke|Results`.

## Part 2: SOP-12 Zero-Drop Registration of LPI-424
Register **`LPI-424`** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
- **Title:** `LPI-424 — Absolute Shtukas via Modifications at Legs & Long-Closed Doors Blitz (constantterm/gln x jihaoliu 2612.0205, Codex 10h Window)`
- **Honest Law-4 Scope:** `N0` provisional pending MIT `comparator` + `Lean paranoid` completion and our independent T0 spec/trust-boundary audits; standalone finite/combinatorial engines (`Seed.claim`, `1+gamma` Hahn-Banach tariff, `Cube.hasVolumes`, toy `Shtuka` leg-modification oracle) are independently testable at T4 regardless of the 18.2M-line replay.
- **Files to update cleanly (append/minimal edit, preserving exact existing format & WIP cap `<= 25`):**
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`: append 1 valid JSON line for `LPI-424` (`id`, `kind`, `ts_utc`, `text`, `status: "ALIVE"`, `active_operators`, `pointers`).
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: add `LPI-424` (`ALIVE`) section referencing the 4 parallel frontier strikes (Opus 5.6 Shtuka/Legs pure-math audit + Astra Doors 1–3 + Astra Round 2) and exact kill gates.
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`: add `EXP-LPI424-SHTUKA-LEGS-DOORS` while strictly keeping active open rows `<= 25` (if currently at 25, close 1 oldest completed/stale row 1-for-1 and record which row was closed).
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`: append SHA-256 preregistration block for `LPI-424` with explicit falsifiable kill gates for Doors 1–3 and Opus 5.6 Shtuka audit.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/LPI424_T0_AND_SOP12_RECEIPT.md` (<= 80 lines) summarizing:
- Live MIT scoreboard table (exact statuses & timestamp!)
- Line ranges & counts of `Maass.Legs`, `ShtukaTheory`, and `constantterm/gln` matching files
- SOP-12 registration confirmation (`PI_INBOX.jsonl` valid JSON, `EXPERIMENTATION_QUEUE.md` open WIP count `<= 25`, `AUDIT_LOG.md` SHA-256)
- Final line: `# VERDICT: LPI424_REGISTERED_AND_T0_EXTRACTED`
