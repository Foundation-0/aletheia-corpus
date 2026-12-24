# Hone streaming-state findings · 2026-12-12

[PR #12](https://github.com/Moissanite-Labs/hone/pull/12) updated in place on `feat/non-language-latent-core-deepmem`.
[Head 32a2cf6](https://github.com/Moissanite-Labs/hone/commit/32a2cf619abd130bb634c0c7f181405aae62143d) · [study and raw counts](https://github.com/Moissanite-Labs/hone/tree/32a2cf619abd130bb634c0c7f181405aae62143d/studies/gt_expander_state).

- Exact rational rounding and integer walks give bias ≤1/4 for S4, A5, S5, PSL(2,7), A6 and the full A8 regular action.
- A12 has point-action bias ≤1/4 and full Gram gap ≥11/2621440 from all 220 triple supports.
- The identity-free 24-byte PSL state loses 89/32,640 substitutions. Including identity permits 88.
- The 26-byte A8 and 28-byte A12 states lose 0/32,640 swaps and 0/32,640 substitutions each.
- Both survive every sampled CRC and MSB differential. Each targeted CRC loses 1,024/1,024.
- FNV loses 2,048/2,048 at matching token widths. Byte-wise FNV16/32 lose 0/2,048 on the serialized cases.
- A8 measured 3.7651 median and 4.1275 p95 ns/byte over 64 interleaved 4,096-byte streams. Shared table uses 72,512 bytes.
- Equal-length search found PSL `00=a7` at 168 keys, A8 `0d05=0a07` at 521 and A12 `1f16=1638` at 4,945.
- These are no substitute for authentication or protected spill when four-valued stacks outgrow the group.
- At 30,012 parameters, seeds 17/29/43 scored 144/144 B+ and 142/144 D+ at lengths 64, 256 and 1,024.
- Pooled 99.31% led CRC16 by 57.64 points and Slots-8 by 37.50. Slots-8 ties the learned graph scan on B+.
- Two D+ cells scored 15/16. The shuffled D+ control scored 58/144. All 144 OOD queries had a unique A8 match.
- The adapted model retained 59,136/59,136 original answers. Legacy results and Lean sources are unchanged.
- Trained A8 retrieval compiled as one CPU Inductor graph with zero breaks and max error 1.1921 × 10⁻⁷.
- All 38 tests passed in three isolated modes. Strict C11, ASan, UBSan, 103/103 axiom checks and host audit passed.
- CPU only, WEIGHTS=0. Training took 92.84 s at 1,002,200 KiB peak. Final verification took 88.94 s at 887,060 KiB peak.
- An earlier monitor stopped on an aggregate 1,607,196 KiB RSS sample. The completed runs tracked individual and tree usage separately.
- [CPU CI](https://github.com/Moissanite-Labs/hone/actions/runs/49031170476) and [Lean CI](https://github.com/Moissanite-Labs/hone/actions/runs/49031170659) passed at the linked head.
