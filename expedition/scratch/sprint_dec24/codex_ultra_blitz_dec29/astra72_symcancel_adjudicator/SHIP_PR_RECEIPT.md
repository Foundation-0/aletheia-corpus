# Ship PR Receipt: Symmetry-Cancellation Provenance-Graph Adjudication

## PR

- **URL:** https://github.com/Moissanite-Labs/kernels/pull/112
- **Branch:** `feat/symcancel-prov-graph`
- **Commit:** `3b38387cd9fb17be59e1dd8d173ec639f70bd688`
- **Directory:** `studies/symcancel-prov-graph/` (15 files)

## Issue Comment

- **URL:** https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8241037620

## Forensic Summary (5 questions, <= 25 lines)

1. **edit_stress 0-1/216, T1-T3 193-199/648:** Cyclic operator diluted true write signals. On edit-stress, 345/418 edge disagreements were S1 classifying nonbinding where single-row correctly identified write. Failure stages: 113 chain-breaks-to-NONE, 57 retract-clears-final, 45 wrong-target (S1 edit_stress). Not a retriever bug or prompt mismatch; BFS and prompts identical across arms.

2. **S2 72/72 isolated to 50/72 end-to-end:** All 22 misses are isolated_correct_but_upstream_NONE. The K4 pairwise contrast correctly picks the target at the competing key, but upstream edges misclassified as nonbinding by C3 break the multi-hop chain before reaching it.

3. **S1 +7 on DOC vs -33 on OOD:** OOD losses (49 edges): single-row margin mean 1.393 vs cyclic 0.633 (6.18x ratio), all 49 transitions NONBINDING->WRITE. OOD gains (14 edges): cyclic margin 0.596 vs single-row 0.404, transitions WRITE->RETRACT. DOC inverts the frequency: more false-write bias (gains dominate 18 vs 11), OOD has more true-write signal (losses dominate 47 vs 14).

4. **NVML board power:** Full run 20,858.96 J (5.794 Wh) over 271.9 s at 76.96 W mean. 512K original: 670.80 J, 37.7M tokens, 0.0000178 J/tok, 56,275 tok/J, 116.93 ms mean latency. Board-only disclaimer applies.

5. **Next-unlock prescription:** Margin-confidence gate. Trust single-row classification when identity-row margin > tau (~1.0), apply cyclic cancellation below. Catches 38/49 OOD losses, leaves 14/14 gains untouched. Zero extra forward passes, zero extra memory. Does not affect K4 pairwise operator (G2) or memory profile (G4).

## Gate Results

| Check | Staged | Live |
| --- | --- | --- |
| apros gate (--dupes --strict) PR body | 0/0 | 0/0 |
| apros gate (--dupes --strict) #103 comment | 0/0 | 0/0 |
| apros gate README + 9 JSON receipts | 0/0 | n/a |
| Leak scan (rg banned patterns) | 0 hits | 0 hits (fresh clone) |
| sha256sum -c SHA256SUMS.txt | RC=0 | RC=0 (fresh clone) |
| verify.py (standalone CPU) | RC=0 | RC=0 (fresh clone) |
| mutate.py (35/35 killed) | RC=0 | RC=0 (fresh clone) |
| R4 parity (3 interpreter modes) | byte-identical | n/a |

## Cleanup

- Staging directory `~/.cache/pr_stage/kernels_symcancel_prov_graph/` deleted.
- Temp forensic scripts in `/tmp/` deleted.
- Fresh-clone test directories deleted.

## Files Shipped (15)

```
adjudicator.py       Core symmetry operators and graph replay engine
verify.py            Standalone CPU verifier (algebra + state + data replay)
mutate.py            Mutation testing (35 single-site mutants)
README.md            Study description and results
PREREGISTRATION.json Gates, arms, prompts, protocol
SUMMARY.json         All group accuracies and statistics
VERDICT.json         Gate outcomes (G1-G4)
GPU_TEARDOWN.json    Worker exit and memory teardown record
TEST_OPEN.json       Test-open seal
R4_PARITY.json       Three-mode interpreter parity record
VERIFICATION.json    CPU algebra and oracle verification record
MUTATIONS.json       Mutation kill record
QUERIES.csv          4,680 output rows
NVML_SUMMARY.json    Compact board-power and energy summary
SHA256SUMS.txt       File integrity manifest
```
