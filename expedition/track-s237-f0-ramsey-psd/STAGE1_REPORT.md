# Track S237 Stage-1 Report (`f0-ramsey-psd-s237`)

## 1. Summary
- **Overall Pass:** `True`
- **Lean 4.36.0 (`live_lean`):** `lake build` RC=0, `0` warnings, `30` theorems + `4` `Challenge.lean` bridges verified `<= {propext, Quot.sound}` (`Classical.choice = 0`).
- **Hygiene:** `16` files scanned, `0` CRLF, `0` `.pyc`, `0` ELF, `0` host leaks.
- **Cross-Repo Parity (`continuum` / `quotient-lp-bounds`):** Catalan-3 Bareiss pivots `[1, 1, 1]`, DD-3 margin `2`, core-vs-oracle match `True`.

## 2. Pure-`int` / `Fraction` Algebraic Dual-Gap Audit (`Ergodex-Labs/Ramsey-6-6-result`)
- **Ramsey Replay Mode:** `cached_snapshot` (`algebraic_dual_gap_only_conditional_on_external_mckay_census`)
| Dual Certificate (Algebraic Gap > 0) | Blocks (`DD` / `LDLT`) | Vars | Eq / Le | Exact Gap (`> 0`) | Core=Oracle |
|---|---|---|---|---|---|
| `R_5_6_le_81` (`R(5,6) <= 81` dual-gap > 0) | `87` (`87` / `0`) | `1722` | `308` / `185` | `143722635811244914991695...` | `True` |
| `R_6_6_le_144` (`R(6,6) <= 144` dual-gap > 0) | `233` (`232` / `1`) | `7194` | `280` / `624` | `140221836267300584663341...` | `True` |

## 3. Law-4 Scope & Quarantined External Dependencies
- **`README.md` vs `MANIFEST.json` SHA-256 mismatch:** `True` (disk `c648545f5d22...` vs manifest `e116bb17a218...`), explaining the `3/103` Stage-0 manifest test failure in upstream.
- **McKay Census Boundary (Theorem 4):** Pure-`int`/`Fraction` verification certifies only the algebraic `RAMSEY_DUAL_V1` Farkas gaps (`gap > 0`); unconditional Ramsey bounds (`R(5,6) <= 81`, `R(6,6) <= 144`) additionally depend on completeness of the external McKay `.g6` censuses.
