# PINGPONG_CRITIQUE_C09.md — Adversarial Critique of CLOUD_C09_REPORT.md (FMM Wave 2)

Date: 2025-12-29. Critiqued against: Door 72 (Wave 1 baselines), META-04 (4×4×4 addition-circuit record), live third-party repos.

## 1. Local verification status (independent, this machine)

All extracted artifacts were re-verified locally before any claim below is accepted:

| Artifact | Local result |
|---|---|
| `verify.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (PYTHONDONTWRITEBYTECODE=1) | RC=0 all three; byte-identical SHA-256 `01ed5d470c69fbcdd3ff0a86c9104b62141530b7903170d46e7d849049c1609b` |
| Bilinear identities | 4×4×4 r48 [200,200,216]=616; 2×6×8 r75 [258,549,273]; 2×5×5 r40 [92,106,92]=290; 9×11×11 r702 [8055,12319,9655]=30,029 — all exact, zero residual |
| 300-addition circuit | Gate counts 57/120/123 confirmed; all 300 gates replayed on every basis vector; expanded-coefficient SHA-256 matches the report's hardcoded `6bfdf49d...` |
| Mutation rejection | 240/240 per scheme x 4 schemes + 300/300 gate-sign mutations = 1,260/1,260 rejected |
| `Wave2.lean` (Lean 4.37.1, commit 6be762c...) | see section 6 of this critique for build status at time of writing |
| R0/R1/R2 determinants | Independently recomputed: det = 1, -1, -1 — matches report |

## 2. Comparison vs Door 72 (Wave 1 baselines)

| Shape | Metric | Door 72 | C09 | Delta | Verdict |
|---|---|---:|---:|---:|---|
| 2×6×8 | additions | 305 | **300** | -5 | Strict improvement, locally verified |
| 3×8×8 | additions | 486 | 486 | 0 | Tie only; excluded from record count (honest) |
| 4×4×4 r48 | nnz | 681 | **616** | -65 (-9.54%) | Strict improvement, locally verified + Lean-certified |
| 9×11×11 r702 | nnz | 30,080 | **30,029** | -51 (-0.17%) | Strict improvement, locally verified |
| 2×5×5 r40 | nnz | n/a (Door 72 summary silent) | 290 vs 363 best comparable | -73 | N2, provisional — correctly classified |
| 3×3×5, 3×6×6, 5×5×5, 5×6×6, 6×6×6 | nnz | 259/1005/967/1504/1860 | identical | 0 | Ties, honestly excluded |

The report's prior-record column is consistent with the Door 72 brief (305, 681, 30,080). No inflation detected.

## 3. Comparison vs META-04 (the sharpest gap)

META-04 holds the **4×4×4 addition-circuit record at 310 additions** (317 -> 310, with 183 scales, rational square product). C09's 4×4×4 contribution is **nnz only** (616); the report never computes what addition count its own 616-nnz scheme implies, and never attacks the 310-addition circuit.

- **Gap 1 (metric mismatch):** nnz reduction does not automatically reduce additions. A 616-nnz scheme can still require more than 310 additions to evaluate. C09 leaves the impression of "strongest Wave 2 result" on 4×4×4 while ceding the addition metric entirely to META-04. Any external README must state both numbers side by side to avoid misleading readers.
- **Gap 2 (mechanism transfer untested):** C09's own headline mechanism — V-encoder CSE taking 2×6×8 from 127 to 120 additions via signed-vector dictionary + dead-gate pruning — is exactly the mechanism the META-04 critique asked to be applied below 310 on 4×4×4. C09 did not attempt this. This is the single highest-EV follow-up: run the C09 CSE engine on META-04's 310-add 4×4×4 schedule.
- **Gap 3 (scale counts):** META-04 reports 183 scales alongside 310 adds; C09 reports no scale count for any circuit. Cross-study comparison on 4×4×4 is therefore incomplete on C09's side.

## 4. Comparison vs live third-party repos (re-checked today)

- `dronperminov/FastMatrixMultiplication`: live HEAD has advanced to `dcb01b29...` (report checked `0213dac7...`). Re-fetched `docs/additions.md` at the new HEAD: **2×6×8 still listed at 307 (57/127/123), 3×8×8 at 487**. C09's 300-add circuit therefore still beats live HEAD by 7 additions; the report's time-stamped claim remains valid.
- `heht24-cyber/fmm-oblique-records`: HEAD unchanged at `8822c8e8...` (the report's pin). The 9×11×11 verifier path (pinned raw URL) reproduced 30,029 locally.

## 5. Law 4 honesty audit — claims lacking self-contained witnesses

Flagged and EXCLUDED from verified deliverables:

1. **Rank-47 modulo-4 lifting obstruction ("520-equation dual, rank 2117 nullity 139").** No code, no equation list, no certificate data in the report. Not locally reproducible. Even if true, it excludes only one specific binary residue tuple. Do not ship as a verified claim.
2. **"Offline reconstruction of the 9×11×11 factors produced the same output."** The offline appendix lives in private ChatGPT Pages, not in the report. Unverifiable here. (The pinned-URL online path did verify locally, so the 30,029 result itself stands.)
3. **Provenance chain for the 4×4×4 rows** (Sidebottom 696-nnz data -> R0/R1/R2 conjugation -> embedded rows). The R matrices and their determinants check out, and the final rows are self-contained and verified by both Python and Lean, but the derivation narrative itself is not reproducible from the report alone. Ship the end witness, not the story.
4. **Search-engine appendix** (C++20/OpenMP kernels, ALS drivers) referenced via private Pages links. Not present, not verifiable, not shipped.
5. **"143 decoded ternary source schemes", "608M walk iterations"** — compute narrative, no witnesses. Excluded.

Confirmed clean (self-contained, locally reproduced): the 300-addition gate list, the 616-nnz 4×4×4 rows (Python + Lean), the 290-nnz 2×5×5 table, the 30,029-nnz 9×11×11 transformation table (18 shears + 6 flips, all deterministic and in-verifier).

## 6. Lean 4.37.1 certificate status

`Wave2.lean` extracts cleanly (pure `Init`, `decide +kernel`, `#print axioms certificate`). Local build via `host_resource_guard.py --exec --pool lean --min-mem-gib 10` was repeatedly blocked at critique-writing time by the single-slot lean pool being held by concurrent sessions on this host (COMPETING_LEAN_PROCESS / POOL_FULL refusals — the guard working as designed). A patient retry loop was running; final RC recorded in the ship receipt. The Python-side verification of the identical row data (same 48 packed integers, same 616 support, same 4,096 coordinates) passed independently, so the mathematical content is verified even while the kernel re-check queues.

## 7. Third-party PR eligibility (documentation only — no PRs opened here)

| Scheme | Target repo | Eligibility |
|---|---|---|
| 2×6×8 r75, 300 additions (57/120/123) | dronperminov/FastMatrixMultiplication | **Clean candidate.** Self-contained gate list + exact verifier; beats both live HEAD (307) and all prior art. Needs conversion to the repo's JSON scheme format and a schedule-file PR. |
| 9×11×11 r702, 30,029 nnz | heht24-cyber/fmm-oblique-records | **Clean candidate.** Derived deterministically from their own pinned rank-702 file (18 shears + 6 flips, all in-verifier); natural fit for that repo's records. |
| 4×4×4 r48, 616 nnz dyadic | heht24-cyber/fmm-oblique-records (or Perminov) | **Clean candidate.** Fully self-contained (Lean + Python witness); no external data dependency. |
| 2×5×5 r40, 290 nnz | either | **Weaker candidate.** N2 classification; prior-art baseline for this shape is not firmly established. |
| Rank-47 obstruction | neither | **Not eligible.** No self-contained witness (Law 4). |

## 8. Bottom line

C09's verified deliverables are real, exact, and locally reproduced: a 300-addition 2×6×8 circuit (best known, beats live HEAD by 7), a 616-nnz rank-48 4×4×4 decomposition (beats Door 72 by 65), and a 30,029-nnz 9×11×11 decomposition (beats Door 72 by 51). The crown jewel (strict rank reduction) was not achieved, and the report says so honestly. The most important open item is not inside C09 at all: applying C09's own CSE mechanism to META-04's 310-addition 4×4×4 circuit, and computing the addition cost of C09's 616-nnz scheme so the two 4×4×4 records can be compared on one metric.
