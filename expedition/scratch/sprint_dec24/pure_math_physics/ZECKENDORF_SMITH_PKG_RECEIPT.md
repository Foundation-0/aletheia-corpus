# Zeckendorf and Smith bundle receipt

- Sealed inventory of 9 regular files. All manifest entries match. The bytecode entry count is zero.
- Both engines agree on 32 size regions, 70 prefix cutoffs, and 5,152 Smith cases.
- Smith determinant costs include 1,840 within capacity and 3,312 above capacity.
- 34 source mutations rejected in 17 pairs. 32 altered certificates rejected in 16 pairs.

- 28 stage-specific crashes observed. Crash-as-kill count 0. Deliberately miscounting crashes produced 28 and failed.
- Rejected 49 scanner controls, 6 manifest controls, 20 path controls, and 12 temporary-path controls.
- Temporary guard created 0 entries. Both timeout controls reaped their child.
- Strict prose gate with duplicate checks reported zero failures and zero warnings on both documents.

- Normal, optimized, and warnings-as-errors runs exited zero with empty stderr and identical stdout.
- Sealed runtimes in mode order were 8032, 7545, 6803 ms.
- Fresh read-only copy used 0555 directories and 0444 files. Its runtimes were 7420, 7245, 7784 ms. The copy was removed.
- Stdout SHA-256 for all six runs `fada405bb83af18deb057013b0d9dc2e11897ebdf3541ba79954dc9b14bfca56`.

- Manifest SHA-256 `4c4e617253a49b780c7005537628b06356c65a14e8d3eaaa2a0372d10054063f`.
- The prefix cutoff bounds summands. The full window bounds sums and has one fixed zero position.
- Positive Smith determinant cost uses independent primitive frames. Rank one only admits cost zero.
