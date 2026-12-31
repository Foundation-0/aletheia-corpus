# ASTRA-94 · Batch 4 second look
**13 archived runs** · ERROR_FOUND 5 · MISSED_LEAP 4 · SHARPENABLE 4 · SOLID_NO_UPGRADE 0

| Run | Verdict | Sharpest finding / counterexample / leap |
|---|---|---|
| V22 | ERROR_FOUND | m=0 singular for all n. Rank-generic C₂ lift has every cofactor zero. |
| I1/I2 | SHARPENABLE | Slot 4 alone can fake ledger presence. Two probe statements and six recorded catches match. |
| SOP-27 | MISSED_LEAP | Binary circuit splitting proves proposed (C) in all ranks. |
| GR-QC | SHARPENABLE | Exact 14-variable Glennie polynomial isolates the four transverse octonion coordinates. |
| OPUS43 | MISSED_LEAP | Direct G1 compression proves all 81 dual blocks and permits qutrit averaging. |
| OPUS46 | SHARPENABLE | H04 ≤ 1/3. H06 recursive optimum 2√3−3 by an exact square. |
| OPUS50 | SHARPENABLE | One commuting-Eve operator identity covers the full sharp CHSH guessing curve. |
| OPUS51 | ERROR_FOUND | Sheet and dominance caveats. Contour proof gives positivity exactly for t≥α. |
| OPUS52 | MISSED_LEAP | Sharp log decay with leading constant κ^(1/3)/(1−j/3). |
| OPUS54 | ERROR_FOUND | Triple boundary and coupling corrections. On failure a positive ray exists iff Q is eventually positive. |
| OPUS55 | ERROR_FOUND | Tetrahedron breaks Lemma 1 inference. Repaired n=8 via seven-cover equality and exhaustive search. |
| OPUS58 | ERROR_FOUND | Residual dimension equals joint minus initial rank. Zero-dimensional radial factor needs an atom. |
| OPUS60 | MISSED_LEAP | Pair, triple and star tests plus Maxwell classify through d=16. All-d triple theorem. |

**Release triage** · Local receipts show fixes or replacements in math0 #511, #514, #515 and #516. No uncorrected emergency identified. Correct V22 before reuse.
1. **math0 #518 follow-up** · Extend rigidity to d=16 with the subset formula and grouped certificates.
2. **math0 #511 follow-up** · Add the full positivity interval and unique modulus crossover.

**3-mode PASS** · PYTHONDONTWRITEBYTECODE=1 · -I -B, -I -O -B, -I -B -W error · rc=0 each · identical stdout · stderr 0 B · PYCACHE=0
Verifier SHA-256 `5d840b5e37ba572526d152f2cdbc3a3d72cd26552b1fd5d9f68d8d128f36796f`
Stdout SHA-256 `05842dfa8dc2f00009f1f911689c9e3f3bdb7f6cdc73e1dd4693eb6a9254924f`
[Full report](astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md) · [Verifier](astra94_opus55_batch4/verify_batch4_secondlook.py) · Exact finite checks accompany written proofs.
