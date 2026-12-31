# ASTRA-95 · Batch 5 executive receipt
**MISSED_P0 0 · MISSED_P1 1 · SHARPENABLE_AUDIT 8 · VERDICT_CONFIRMED 1**
All ten local primary runs passed. Improvements are relative to the bundles. No fresh priority search or remote changes.

| Audit | Prior Verdict | Meta Verdict | Key finding / confirmation |
|---|---|---|---|
| classical_terwilliger | PASS_WITH_FIXES | SHARPENABLE_AUDIT | A(18,6) ≤ 680 by shortening, down from 682 |
| fh3644 | PASS_WITH_FIXES | MISSED_P1 | Both checkers accept the eight-vertex example as seven and two label swaps |
| flag_algebras | PASS_WITH_FIXES | SHARPENABLE_AUDIT | G₃ diamond penalty increases more than tenfold |
| hr3519 | PASS | VERDICT_CONFIRMED | All 594 ranks and six tail inequalities pass, gap three sharp |
| kagome_kitaev | PASS | SHARPENABLE_AUDIT | Tighter integral enclosure, 12 audit rounding discrepancies, source ceilings correct |
| magnets_3d | PASS_WITH_FIXES | SHARPENABLE_AUDIT | Optimized dimers lower 10 file-level upper endpoints |
| qec_terwilliger | PASS_WITH_FIXES | SHARPENABLE_AUDIT | All 28 swap exclusions imply quantitative purity gaps |
| quantum_codes | PASS_WITH_FIXES | SHARPENABLE_AUDIT | D = 4 lowers ceilings at 19, 21, 23, 25 to 121735, 490504, 1973810, 7934894 |
| spherical_codes | PASS_WITH_FIXES | SHARPENABLE_AUDIT | All 11 LP floors separated by stronger real obstructions, larger local cap |
| spin_liquids | PASS_WITH_FIXES | SHARPENABLE_AUDIT | Exact SS dimer crossing at 11223529618243007/15706160136742410 |

**Urgent fix for [math0 #517](https://github.com/Foundation-0/math0/pull/517)** — bind seven-point host and mask rule, panel identities and long component labels in both verifiers. Add isolated regression cases and reseal. The prism disproof stands.
[Full report](astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md) · [Verifier](astra95_opus55_batch5/verify_batch5_meta_audit.py) · [Stdout](astra95_opus55_batch5/replay/isolated.stdout)
PYTHONDONTWRITEBYTECODE=1 · -I -B / -I -O -B / -I -B -W error · 3/3 exit 0 · byte-identical stdout · stderr 0 B · PYCACHE=0
Verifier SHA-256 `3127771ff1e6f9b5bbfd796d704d9b789ebe6969dabe8edc3d4dd34e3403cab2`
Stdout SHA-256 `52afb89dca084cbc517b766eaa847d1cbcb81b0a49de9bcf4d9fb980788ba9e3`
