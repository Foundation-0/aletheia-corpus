# LPI-424 — T0 Extraction & SOP-12 Registration Receipt

**Title:** `LPI-424 — Absolute Shtukas via Modifications at Legs & Long-Closed Doors Blitz (constantterm/gln x jihaoliu 2612.0205, Codex 10h Window)`
**Registered:** 2026-12-29T13:11Z · **Status:** ALIVE · **Scope:** Law-4 `N0` provisional (pending MIT `comparator` + `Lean paranoid` + independent T0 audits; standalone finite engines testable at T4).

## 1. Live MIT Scoreboard (fetched fresh 2026-12-29T13:08Z)
Source: `https://math.mit.edu/~drew/gln/` → `mit_gln_live_snapshot.html` (25,696 B).
**Page last updated 2026-12-29 06:34 UTC.** Verbatim: *"4 of 8 checks passed; 2 still running (comparator and Lean paranoid); 2 gave no verdict (the export is too large for con-ron). Nothing has been rejected."*

| Check | Exact status |
| --- | --- |
| Challenge export | pass exit 0, 28 Dec 19:19 UTC |
| comparator | **running** |
| con-leche --compare | pass exit 0, 28 Dec 19:29 UTC |
| con-ron --compare | no verdict (export too large), exit 2, 28 Dec 19:29 UTC |
| Lean paranoid | **running** |
| nanoda | pass exit 0, 28 Dec 21:01 UTC |
| con-leche | pass exit 0, 28 Dec 19:29 UTC |
| con-ron | no verdict (export too large), exit 2, 28 Dec 19:29 UTC |

Tally: 4 PASS · 2 RUNNING (comparator, Lean paranoid) · 2 NO-VERDICT (con-ron --compare, con-ron) · 0 rejected. Full detail: `mit_gln_live_status.md`.

## 2. T0 Verbatim Extractions (from `raw/mit_gln_challenge.lean`, 37,779 lines)
- **Maass.Legs** → `t0_maass_legs.lean.txt`: 4 ranges — L13673–13692 (`namespace Maass.Legs`…`end`), L13704 (`open Maass.Legs (CoverPoint)`), L14047–14061 (`namespace Maass.Legs`…`end`), L14078 (`open Maass.Legs (primesAbove)`). 6 `Legs` line-occurrences total.
- **ShtukaTheory** → `t0_shtuka_theory.lean.txt`: 24 namespace blocks + 6 standalone lines = 28 ranges, 64 `Shtuka` line-occurrences, spanning L27598–29262 and L37220–37755 (incl. `Results.shtukas_definition` L37755).
- **Results.\*** → `t0_results_index.txt`: 29 theorem declarations (L37621–37775); 24 mention ≥1 keyword (`shtuka, leg, cover, zero, riemann, abc, zilber, bsd, hodge, tate, sato, artin, functoriality, langlands, section, curvature`).

## 3. constantterm/gln Repo Tree (no clone)
Complete walk via per-top-level-dir `git/trees` API (default branch `main`): **129,503 blobs**, 0 truncated dirs. **16,180 paths** match `Shtuka|Legs|Cover|World|Theta|WeilBound|Seed|Cube|Hecke|Results` → `gln_repo_tree_filtered.txt`. Breakdown: Shtuka 1325 · Legs 284 · Cover 9755 · Theta 2932 · Hecke 2175 · Results 596 · Cube 158 · WeilBound 14 · World 11 · Seed 5. (Single root recursive call truncates at 49,765 entries — per-dir walk used for completeness.)

## 4. SOP-12 Registration Confirmation
- `cartography/PI_INBOX.jsonl`: LPI-424 appended — **valid JSON**, 460 lines, `status: ALIVE`.
- `cartography/PI_IDEAS_LEDGER.md`: LPI-424 `ALIVE` section appended (4 frontier strikes + kill gates).
- `cartography/EXPERIMENTATION_QUEUE.md`: `EXP-LPI424-SHTUKA-LEGS-DOORS` added (row 152, `QUEUED`); **row 35 `EXP-PULSE13-IWAPE-LOOP-BRAID` closed `CLOSED_STALE_SUPERSEDED` 1-for-1** (recorded inline). Open WIP count **23 ≤ 25**, unchanged (1-for-1).
- `verification/AUDIT_LOG.md`: LPI-424 SHA-256 preregistration block appended with falsifiable kill gates (Doors 1–3 + Opus 5.6).

**Extraction SHA-256:** `t0_shtuka_theory.lean.txt` `8f2f91a8…dd8651` · `t0_maass_legs.lean.txt` `39e20a4d…a8afb8` · `t0_results_index.txt` `c6547ac3…a0e6d` · `mit_gln_live_snapshot.html` `7cfa169a…ef515` · `gln_repo_tree_filtered.txt` `62051fe5…98cca`.

# VERDICT: LPI424_REGISTERED_AND_T0_EXTRACTED
