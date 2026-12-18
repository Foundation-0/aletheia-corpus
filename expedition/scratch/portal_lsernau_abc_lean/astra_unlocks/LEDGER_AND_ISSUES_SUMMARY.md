# Ledger & Issues Summary — LPI-144/LPI-148 ABC Wave (`2026-12-18`)

## Tracker Issues (read-only `gh issue list Foundation-0/math0`)
- **Breakthrough Tracker:** `Foundation-0/math0#54` — "[Breakthrough Tracker] Active Exact-Arithmetic Witnesses, Formal Obstructions & Cross-Domain Bridges"
- **Erdős Problems Tracker:** `Foundation-0/math0#173` — "Erdős Problems — Solves, Records, and Open-Problem Progress"

## formal-conjectures #10589 / #10776 (BealConjecture.lean)
- **#10589** "BealConjecture: add OpenAI reference (claimed proof)" — `OPEN`, `BealConjecture.lean` +9 lines. Adds a reference only; does NOT prove Beal finiteness from abc.
- **#10776** "add solved variants for 21 signatures (p, p, q) linked to Palomar" — `OPEN`, `BealConjecture.lean` +23 lines. Adds solved variants; does NOT prove Beal finiteness from abc.
- **Conclusion:** Neither PR proves Beal-from-abc. `BealOfABC.lean` (local, `--wfail` clean, `[propext, Classical.choice, Quot.sound]`) remains the only abc→Beal formalization.

## 6 Live PRs (all OPEN, kernel-verified, `25/25` leanchecker v4.36.0 RC=0)
| PR | SHA | Summary | CI/CLA |
|---|---|---|---|
| `lsernau/abc-lean#1` | `d8e7713d` | Tighten abc constants `12n+89`→`⌊23n/2⌋+84`; Fermat `2^2^89`→`2^2^84`; `lake build` 19,626 jobs RC=0 | no CI, MERGEABLE |
| `Foundation-0/math0#190` | `0c55821e` | 9 ABC modules + Erdős #936/#977/#367/#935 closures + catalytic Strassen | CI mostly GREEN |
| `formal-conjectures#10793` | `78373380` | Erdős #936 variants from abc (3 theorems) | check-changes + cla/google GREEN |
| `formal-conjectures#10794` | `95faaf90` | Fermat–Catalan from abc (`rad ≤ C^41/42`, ε=1/84) | check-changes + cla/google GREEN |
| `atlas-lean#59229` | `117f2f70` | Erdős #936/#977/#364 from abc (`ErdosPowerfulFromAbc.lean` +362L) | Meta CLA fail (needs signing) |
| `atlas-lean#59231` | `eaca5677` | Erdős #367/#935/#393 from abc (`ErdosPowerfulBlocksFromAbc.lean` +730L) | Meta CLA fail (needs signing) |

## Ledger Updates (SOP-7 additive append, zero deletions)
- `cartography/UPSTREAM_PR_QUEUE.md` — appended §8 with 6 LIVE PRs (SHAs, theorems, CI/CLA)
- `verification/AUDIT_LOG.md` — appended one VERIFIED entry: 25/25 modules, 6 PRs, BealOfABC.lean
- `cartography/PI_IDEAS_LEDGER.md` — appended LPI-144 + LPI-148 status entries (VERIFIED)
