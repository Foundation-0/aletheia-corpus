# W15-B: matmul and Budnitz portals — partial audit

Observed 2026-12-20. **Incomplete:** 46/1,245 schemes verified, five Budnitz pages and linked papers inspected, and two public author repositories enumerated. Other schemes, papers, links, author graph and the second repository's code remain unexamined. GitHub was read-only; no CAPTCHA bypass. A raw GitHub request returned 429; no circumvention was attempted. The full-corpus verification was interrupted after six files; `all_q.jsonl` is not a completed run. Git metadata was removed from the locally created clone to recover disk quota; source files remain and API snapshot records the head.

## GitHub inventory

[matmul-explicit-schemes](https://github.com/aviv-stack/matmul-explicit-schemes): observed main commit `8fdaf94097`. API snapshot: 1 branch, 0 non-main branches, 0 PRs (open or closed), 0 issues, 15 commits; no pagination link on these results. Ten releases contain 1,245 JSONs: r01 8, r02 228, r03 65, r04 9, r05 9, r06 33, r07 29, r08 3, r09 205, r10 656. Authors' r10 README reports 590 rational and 66 integer files, 391 new formats and 265 replacements and describes pair packings, block recombinations, rational shears, vanishing and merged factors. These are source claims, not an independent priority audit.

Two public repos: the target and [open-math-agents](https://github.com/aviv-stack/open-math-agents), a fork whose metadata describes a mathematical-problem registry. Its code and history were not inspected; its README request returned 429. The target credits Aviv Orly and prior scheme authors. The broader author graph and collaborator count were not established. The requested full SOP-9/SOP-10 inspection is not complete.

## Exact verifier and results

The independent Python verifier reads coefficient data without importing repository code. It checks dimensions and sparse indices, builds each output's exact rational coefficient residual with `fractions.Fraction`, and checks every potentially nonzero tensor entry. U and V are row-major, W column-major. Optional `--prime` checks the rational identity modulo a prime only if every denominator is invertible. Valid and corrupted scalar controls test both outcomes; no bare `assert`. The script's identity establishes a rank upper bound, not optimality. Z denotes integral coefficients, not an optimal rank.

The 40 smallest listed ranks passed under each of `-I -B`, `-I -O -B`, `-I -B -W error`; output files are byte-identical. Six other release-1 files passed the interrupted normal run. **46 distinct Q PASS, 0 FAIL, 1,199 untested.** `<2,8,11>:137` additionally passes F2 and F3, 1/1 each. The latter two field checks are not added to the Q total. Complete per-file output resides in `small40.jsonl` and `all_q.jsonl`.

Direct additions are Σ(nnz−1) for U,V forms plus output recombinations, clamped at zero, with no sharing, scalar multiplications or scheduling. `G=Σ ||U_r||F ||V_r||F ||W_r||F` is a floating approximation. `E=max_output Σ |w_output,r| ||u_r||1 ||v_r||1` is exact. E is a component of standard error bounds, not the complete Bini–Lotti/Ballard constant, which also depends on addition depths, recursion and rounding model. Neither is a measured error.

| release/file | R | ring | max | direct additions | G | E | Q |
|---|---:|---|---:|---:|---:|---:|---|
| r10/orly_2026-2x6x9_m85.json | 85 | Q | 620 | 1396 | 5605.224 | 50498/3 | PASS |
| r09/orly_2026-2x7x9_m98.json | 98 | Q | 96 | 1201 | 1431.439 | 45165/16 | PASS |
| r09/orly_2026-2x8x8_m99.json | 99 | Q | 3 | 1068 | 788.237 | 880 | PASS |
| r09/orly_2026-2x7x10_m109.json | 109 | Q | 288 | 1524 | 6576.228 | 13827 | PASS |
| r09/orly_2026-2x7x11_m120.json | 120 | Q | 4680 | 1824 | 4149.165 | 34299/4 | PASS |
| r09/orly_2026-2x8x10_m124.json | 124 | Q | 12 | 1613 | 1856.901 | 4531 | PASS |
| r09/orly_2026-2x9x9_m125.json | 125 | Q | 4 | 1300 | 1047.432 | 927 | PASS |
| r10/orly_2026-2x7x12_m130.json | 130 | Q | 6864 | 2485 | 5212.467 | 122489/18 | PASS |
| r10/orly_2026-2x8x11_m137.json | 137 | Z | 5 | 1817 | 1425.911 | 886 | PASS |
| r10/orly_2026-2x7x13_m141.json | 141 | Q | 62982150 | 2976 | 7070.868 | 194192473/15211 | PASS |
| r10/orly_2026-2x8x12_m148.json | 148 | Q | 132 | 2895 | 5165.739 | 32332/3 | PASS |
| r09/orly_2026-2x8x12_m149.json | 149 | Q | 28560 | 2435 | 7228.745 | 1288159/105 | PASS |
| r09/orly_2026-2x9x11_m153.json | 153 | Q | 90 | 1959 | 2849.917 | 66278/9 | PASS |
| r09/orly_2026-2x10x10_m154.json | 154 | Q | 5 | 1558 | 1429.340 | 970 | PASS |
| r10/orly_2026-2x8x13_m161.json | 161 | Q | 2283807240 | 3879 | 21886.156 | 144756811436317/3679467220 | PASS |
| r10/orly_2026-2x7x15_m163.json | 163 | Q | 10849922102448 | 3905 | 19879.520 | 6578746/105 | PASS |
| r10/orly_2026-2x9x12_m166.json | 166 | Q | 420 | 2926 | 3350.119 | 34851/10 | PASS |
| r09/orly_2026-2x9x12_m167.json | 167 | Q | 5040 | 2645 | 9170.131 | 73415/3 | PASS |
| r10/orly_2026-2x10x11_m170.json | 170 | Q | 100 | 2493 | 5946.966 | 83135/6 | PASS |
| r10/orly_2026-2x8x14_m173.json | 173 | Q | 1823435124 | 4254 | 168641.164 | 196273212889/706104 | PASS |
| r10/orly_2026-2x9x13_m180.json | 180 | Q | 81900 | 3716 | 5409.701 | 156992887/24570 | PASS |
| r10/orly_2026-2x10x12_m184.json | 184 | Z | 2 | 1968 | 1243.747 | 696 | PASS |
| r10/orly_2026-2x11x11_m185.json | 185 | Z[1/2] | 8 | 2302 | 1970.044 | 2715 | PASS |
| r10/orly_2026-4x7x9_m185.json | 185 | Z[1/2] | 4 | 3720 | 1393.677 | 5081/2 | PASS |
| r09/orly_2026-2x11x11_m186.json | 186 | Q | 6 | 1842 | 1973.795 | 5053/5 | PASS |
| r10/orly_2026-2x8x15_m186.json | 186 | Q | 1751818395600 | 4723 | 55065.506 | 13042832581/119232 | PASS |
| r10/orly_2026-2x9x14_m194.json | 194 | Q | 119350 | 4704 | 8483.442 | 257911486/9405 | PASS |
| r10/orly_2026-2x7x18_m195.json | 195 | Q | 10630236558240 | 5263 | 69067.619 | 5404110012876651/38258873965 | PASS |
| r10/orly_2026-2x10x13_m200.json | 200 | Z | 3 | 2380 | 1535.169 | 984 | PASS |
| r10/orly_2026-2x11x12_m202.json | 202 | Q | 540 | 3909 | 18089.653 | 330593/5 | PASS |
| r09/orly_2026-2x11x12_m203.json | 203 | Q | 60 | 3014 | 9765.826 | 198571/6 | PASS |
| r10/orly_2026-2x9x15_m208.json | 208 | Q | 35702481060675 | 5373 | 217281.477 | 66797455261517/99144045 | PASS |
| r10/orly_2026-2x8x17_m210.json | 210 | Q | 2928649421884140 | 5900 | 73074.488 | 1642271002343446668343/7255211802020784 | PASS |
| r10/orly_2026-2x10x14_m215.json | 215 | Z | 4 | 2896 | 1984.341 | 1300 | PASS |
| r10/orly_2026-2x11x13_m219.json | 219 | Q | 4900896 | 4736 | 9821.063 | 182740585/11781 | PASS |
| r09/orly_2026-2x11x13_m220.json | 220 | Q | 307020 | 3814 | 19385.443 | 67281003/1505 | PASS |
| r09/orly_2026-2x12x12_m220.json | 220 | Q | 3 | 2819 | 3320.209 | 5156 | PASS |
| r10/orly_2026-2x8x18_m222.json | 222 | Q | 25676715836448539584470 | 6686 | 396168.712 | 1976624446744540326133/1562352488851500 | PASS |
| r10/orly_2026-2x9x16_m222.json | 222 | Q | 3332438278400 | 5906 | 48488.319 | 198749731289/1555950 | PASS |
| r09/orly_2026-2x10x15_m231.json | 231 | Q | 17472 | 5079 | 24699.208 | 4796167/42 | PASS |
| r01/orly_2026-10x18x29_m3100.json | 3100 | Z | 1 | 173236 | 164055.347 | 238534 | PASS |
| r01/orly_2026-10x18x31_m3300.json | 3300 | Z | 1 | 199999 | 191860.731 | 274878 | PASS |
| r01/orly_2026-10x19x23_m2654.json | 2654 | Z | 1 | 144747 | 131198.146 | 170429 | PASS |
| r01/orly_2026-10x21x23_m2885.json | 2885 | Z | 1 | 164881 | 151535.548 | 260861 | PASS |
| r01/orly_2026-10x22x22_m2918.json | 2918 | Z | 1 | 158826 | 146787.687 | 169604 | PASS |
| r01/orly_2026-10x27x19_m3075.json | 3075 | Z | 1 | 177225 | 162580.043 | 296055 | PASS |

## Inference, stability, and comparison

Schoolbook has rank and G equal to mnp, E=n and mp(n−1) additions. Standard 2×2 Strassen has R=7, G=12+2√2≈14.828 and E=12 versus schoolbook 8, 8 and 2. Different dimensions make raw G comparisons misleading.

`<2,8,11>:137` is integral with maximum coefficient 5 (4 signed bits), G≈1425.911, E=886, 1817 direct additions; schoolbook uses 176 products, G=176, E=8, 154 additions. The scheme saves 22.2% products but its direct addition count is 11.8 times higher; shared additions could change that. `<2,10,12>:184` has integer coefficients ≤2, G≈1243.747, E=696, 1968 additions, versus schoolbook 240 products, G=240, E=10 and 216 additions. `<2,6,9>:85` uses magnitude up to 620 (11 signed bits) with non-dyadic denominators, G≈5605.224 and E=50498/3. Six of the 40 smallest checked schemes have only power-of-two denominators, including integers.

Scaling by powers of two is exact in binary arithmetic only when the result is representable; additions, overflow and subnormal handling still matter. Integer right shifts can lose bits and INT4/INT8 intermediate sums may need wider accumulators. Mod p reduction requires invertible denominators. Gauge transformations can change coefficient size without changing the tensor; no gauge optimization was certified. Exact identity makes the weight-only perturbation AΔW for both methods; extra error comes from evaluation rounding, intermediate quantization, saturation, and transformed-weight storage. No quantized-weight experiment, kernel benchmark or model accuracy test was run. Transfer to SiliKernels/lxe remains unproven.

[Lille's 4×4 catalogue](https://fmm.univ-lille.fr/4x4x4.html) describes AlphaEvolve's complex 48-product scheme; [Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.13242) give 48 non-complex/rational products. Strassen squared gives a 49-product integer upper bound, not an optimality proof and not the best rational upper bound. No complete Fawzi/Smirnov/Kauers–Moosbauer comparison or per-format novelty classification was completed; novelty is unresolved.

The local `repos/math0/studies/strassen-positivstellensatz-converse/README.md` limits its converse to finite profile/move cones; it does not prove a general tensor-preorder converse. An exact decomposition supplies a rank upper bound, while a profile inequality alone does not construct a matrix-multiplication restriction or catalyst. No new PQ-07 transfer or theorem is established.

## Budnitz portal: sampled primary sources

[Directory](https://jacobbudnitz.com/mathematics/) returned 200, 385,821 bytes and 556 links. The parser recorded 526 local mathematics link occurrences and 516 distinct URLs, including navigation; these are link counts, not verified manuscript counts. The index, extracted links, five pages and PDFs and extracted text are local. The remainder and most depth-2 links were not examined. Following descriptions are source claims, not independently replayed proofs.

1. [Third-deck depth](https://jacobbudnitz.com/mathematics/third-deck-depth), [PDF](https://jacobbudnitz.com/manuscripts/third-deck-depth.pdf): cyclic-group translations, triple correlations and Fourier products, with reconstruction subject to exact occupancy-period hypotheses. No demonstrated local Fourier-operator transfer.
2. [Arbor cap](https://jacobbudnitz.com/mathematics/arbor-cap), [PDF](https://jacobbudnitz.com/manuscripts/arbor-cap.pdf): rooted unary-binary trees, descendant-subtree inequalities, polar facets, generating functions. No explicit map to local models checked.
3. [Coherent paths](https://jacobbudnitz.com/mathematics/coherent-paths), [PDF](https://jacobbudnitz.com/manuscripts/coherent-paths.pdf): second-hypersimplex path polynomial recurrence and normalized log-concavity. No same-operator model bridge identified.
4. [Typed memory](https://jacobbudnitz.com/mathematics/typed-memory), [PDF](https://jacobbudnitz.com/manuscripts/typed-memory.pdf): prescribed state-to-symbol transition counts, adversarial Hamming errors and nested codes. Robust coding is an analogy, not a demonstrated quantization equivalence.
5. [Conway 99 obstructions](https://jacobbudnitz.com/mathematics/conway-99-obstructions), [PDF](https://jacobbudnitz.com/manuscripts/conway-99-obstructions.pdf): graph spectral traces, rational dual LP certificates, local relaxation barrier and partial automorphism exclusions; existence remains open. Exact dual certificates resemble the local finite Farkas interface, but no constraint mapping or independent certificate replay was completed.

## SOP-19 and T1–T4 ledger

Turn-0 interposition ran without `--rag-db` using bare matmul operators before reading Budnitz papers: 2/7 candidate hits, optimization/quantization and architecture/silicon. The tool's default internal RAG behavior was not disabled. A separate observed-Budnitz-operator run returned 3/7: architecture/silicon, optimization/quantization, pure math/formal. These are retrieval matches, not proofs. The remaining pillars have no keyword hit; an operator transfer is not ruled out.

| Claim | T1 coverage/instrument | T2 confound | T3 control | T4 bounded conclusion/falsifier |
|---|---|---|---|---|
| Exact identities | independent exact arithmetic on 46/1245 | index layout and field | valid/corrupt scalar, three modes on 40 | 46 identities valid over Q; any exact residual falsifies the relevant file. |
| Inference speed | no measured kernel | packing, saturation, sharing, tensor-core utilization | schoolbook counts only | unproven; compare matched hardware latency, errors and memory. |
| Budnitz→math0 | five papers | shared duality language does not equate feasible cones | no replayed dual witness | analogy only; explicit sign-preserving map and replay required. |
| Other pillars | keyword retrieval only | corpus sampling and keyword recall | no domain-specific audit | no transfer established; targeted operator match could change this. |

## Ranked falsifiable next strikes

1. Complete all-file exact checks under all three modes and add corrupted full-size controls; any nonzero residual refutes that file.
2. Implement `<2,10,12>:184` and schoolbook as matched fused kernels; compare calibrated INT4/INT8/BF16 speed, saturation, error and model quality under a declared budget. Reject a practical win if the baseline is faster or accuracy fails the budget.
3. Reconstruct the Conway-99 LP and replay its dual exactly, then exhibit a constraint-preserving map to the local Farkas interface. Reject if residuals or map fail.
4. Read remaining Budnitz pages and code and compare exact operators across all seven pillars; check repository novelty against dated per-format public tables and finite-field restrictions.
