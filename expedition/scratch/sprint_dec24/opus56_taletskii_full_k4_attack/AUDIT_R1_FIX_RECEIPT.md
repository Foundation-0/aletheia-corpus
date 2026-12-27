# Audit R1 fix receipt

P = `PROOF_FULL_K4_TALETSKII.md`, F = `FINDINGS.md`, V = `verify_taletskii_k4_full.py`. All nine defects accepted and fixed.

| ID | Fix | Where |
|---|---|---|
| D1 | False invariance removed. Lemma A gives the exact effect of a leaf on D4, i, S; exact product for Phi from the core G[V4]; D and A kept apart. Theorems 2, 3, 6, 8 do not depend on the old claim. Checked on 1,167 (graph, vertex) pairs, K_{1,3} to K_{1,4}, and G61 minus a leaf | P:186-215; V:706-773 |
| D2 | Global extremal claim removed. Only n <= 8 [V] and n = 9 (separate run) are stated; isolated K6-e is 14/8 | P:289-291; V:423-426, 666 |
| D3 | v defined on the outside graph alone, cluster deleted; both leaf steps tabulated. G61: first factor below 2^(3/4), second above | P:217-231; V:744-773 |
| D4 | K8 entry exact; base 16940891/15523600 = 1.09129...; every "..." decimal is checked to be a truncation | P:174, 303; V:873-876, 894, 920-948 |
| D5 | Same window in P, F, V: [425/157, beta], with beta = 2.8264811342... This is stronger than the 78-vertex bound, which is quoted too: longer chains keep improving it, beta is their limit (proved) | P:258-281; F:23-25; V:804-849, 912-918 |
| D6 | 4-regular graphs give exactly 1 (K5: 6/6); other graphs separated; 108-vertex row and limit 0.957061108... added | P:303-324; F:12-13; V:409-425, 678-690, 834-843 |
| D7 | Four kinds of assertion counted apart; calls inside faults tallied separately | F:27-28; P:343; V:15-31, 952-961, 1039-1045 |
| D8 | Embedded table deleted. V parses the table, edge lists and result tables from P. Duplicate K6-e removed: 33 distinct graphs | P:100, 341; V:474-499, 523-542, 879-911, 977, 1006-1027 |
| D9 | Attribution without priority claims; companion note, 9-vertex run and searches marked as outside the package | P:19-28, 56, 102, 182, 324, 345-349, 355; F:16, 30-35 |

**New in this round, please audit:** Lemma A, the limit beta (Proposition 7) and the S = 0 limit (P:316-320).
**Evaluated assertions:** 29607 mathematical (82 sites), 296 document (24 sites), 3 source, 17 fault controls.
**3x R4** (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, empty stderr, no bare assert, identical stdout, SHA-256
`14a9d9c3850c67bbea2de5eff8186a934a064a3e9ec7efa9dcef6331c16792d7`
Six corrupted copies of P or F were each rejected. `SHA256SUMS` passes; it covers P, V, F, not this receipt.
V now needs P and F in its own directory. Nine-vertex extremes: `r2/ex9_extremes.py`, `r2/ex9_extremes.out`.
