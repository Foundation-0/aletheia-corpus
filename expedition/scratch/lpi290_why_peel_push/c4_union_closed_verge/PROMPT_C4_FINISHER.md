You are completing **Cluster 4: Union-Closed 3-Set Fibres × Verge Circuit Decomposition & Solved-Block Retention** (`./PROMPT_C4_UNION_CLOSED.md`).

In the previous turn, you already wrote `./bridge5_fibre_pricing.py` and ran your exact classifications, ablations, and Lean proofs inside `./scratch/` (`A.lean`, `B.lean`, `C.lean`, `D.lean`, `out.txt`, `abl.txt`, `q_4.txt`, etc.), hitting the wall-clock timeout right before writing the final report, verifier, and receipt.

### Strict Scope & Budget (<= 8 minutes total)
Stay strictly inside `./` (`./inputs/`, `./scratch/`, and `./bridge5_fibre_pricing.py`). Do NOT browse outside it, and do NOT re-run slow enumerations already saved in `./scratch/`!
1. Inspect `./bridge5_fibre_pricing.py` and your saved outputs/Lean files in `./scratch/` to recover EVERY exact control calibration (`27/55`, `23/47`, speedup & active-fibre counts), EVERY solved non-isomorphic triple of 3-sets (exact rational bounds, any `>= 1/2` winners, exact extremal $F_m$ families, strictness), and your Lean 4 compilation results (`A.lean`..`D.lean`, `#print axioms`, `0 sorry`).
2. Finish and verify ALL required deliverables cleanly inside `./`:
   - `./verify_cluster4_union_closed.py` (standalone exact rational `Fraction` verifier checking the control calibrations, the new solved triple theorems + extremal families, and tamper rejections in 3-mode R4: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, bit-identical stdout SHA-256, zero `__pycache__`).
   - Confirm Lean 4 compilation (`rc=0`, `0 sorry`, `#print axioms`) for any new Lean certificate files you promote to `./` (e.g. `./UnionClosedTriplesBounds.lean` or keeping the verified `.lean` files cleanly named in `./`).
   - `./WHY_PEEL_UNION_CLOSED_BRIDGE5.md` (full recursive Why-Peel with T1–T4 table + complete classification table of all solved triples of 3-sets + pricing speedup & ablation numbers + honest prior-art check vs Poonen/Vaughan/Morris/Marković/Bruhn–Schaudt; zero em/en dashes, zero host paths).
   - `./RECEIPT_CLUSTER4.md` (`<= 18 lines`: SHA-256s, control calibration speedup on `27/55` & `23/47`, complete table of solved triples & exact rational bounds, any `>= 1/2` winners, Lean results, 3-mode R4 hash).
3. Do NOT leave any `__pycache__` directories behind.
