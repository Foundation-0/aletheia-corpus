# ASTRA92 · Batch 2 executive receipt

**A nonzero Witt carry class exists at every prime.** The binary Fano example has 28 terms in 3×7×7, tangent rank 146/147 and dual pairing 1. Both global loci are full there.
For odd p the construction uses 10p+2 terms in 3×(2p+2)×(2p+2), pairing −1. All three-factor classes vanish through length seven and at any length with a mode of size ≤2.
Thus the binary first separating length lies in [8,28]. Global separation at other parameters remains open.

| Run | Verdict | Result |
|---|---|---|
| v23 | ERROR_FOUND | Common matching already pairs the middle self-product. CLOUD17 gives 8d−O(d^(4/5)) ≤ m_d ≤ 8d+14. |
| v24 | SHARPENABLE | Restricted cost equals minimum CP rank in the defect coset. Both Ramsey witnesses replay. |
| v25 | SHARPENABLE | At most five blocks, both sectors, exact 24 at P=61 and [25,36] at P=127. Full distances open. |
| v26 | SHARPENABLE | Unrestricted correction agrees with degree-one correction through Δ=7. |
| v28 | ERROR_FOUND | c3 mode-1 planes have minimum weights 5,6,6. Rank two survives. Dual rank cannot infer coordinate weight. |
| v29 | SHARPENABLE | Irreducible 2×2×2 exclusions count GL₂-order squared times (p²−p)/(2(p²−1)), with ambient plane factors. |
| v31 | MISSED_LEAP | 2×3×3 criterion accepts singular pencils or split cubics with triple-root slice rank ≤1. Ternary reachable 225,949,257. |
| v32 | MISSED_LEAP | All-prime fiber separation. Binary example has complementary affine fibers. |
| v34 | ERROR_FOUND | Nonzero class does not imply different unions. The same example disproves the converse in FINDINGS. |
| Strike 01 | SOLID_NO_UPGRADE | 35 mixed covering certificates pass, 19 strict against recorded baselines. |
| Strike 04 | MISSED_LEAP | No bordered group-developed BH(15,12) or BH(17,12) core over any group. General existence unresolved. |
| Strike 05 | SHARPENABLE | Conditional K10 envelope floor 34.488122110440701212 at 18 decimals. Draft Lean build remains open. |
| Strike 06 | SHARPENABLE | Exact odd fraction (1−(−1/2)^m)/2, sharp ≤9/16 for Hermitian rank m≥2. |

**Round 4.** For odd n, every (S³)ᵢᵢ ≡ n tr(S³) mod 8. The signed D₄ lift is a mod-4 Jacobian obstruction with ranks 102/103 and the 16-row XOR (0,1).
**First PR.** Formalize the Fano tuple and its dual, correct the v34 converse, and include the all-prime construction and thin-mode proof.
[Full proofs](astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md) · [Exact verifier](astra92_fallback_witt_mod4/verify_fallback_batch2.py)
All three requested Python modes passed with identical stdout, empty stderr and PYCACHE=0. No bare assertions or floats. No fresh Lean build.
Verifier SHA-256 `ee3dd02f72eac1c430519929a174cc82f802470ba7fab49c494bf4ee516fca75`
Stdout SHA-256 `c6dc73a8fbb60b2dd79066b1c2535fcf4cd45a1479521e64645571f4d13ceae5`
