import json
from pathlib import Path
b=Path('scratch/lpi206_ml_campaign'); p=b/'w15b_portals'
a=[json.loads(s) for s in (p/'small40.jsonl').read_text().splitlines()][:-1]
c=[json.loads(s) for s in (p/'all_q.jsonl').read_text().splitlines()]
rows=[]
for d in a+c:
 f=d['file'].split('/matmul-explicit-schemes/')[-1]
 ring='Z' if d['denominators']==[1] else ('Z[1/2]' if d['dyadic'] else 'Q')
 rows.append(f"| {f} | {d['rank']} | {ring} | {d['max_abs_coefficient']} | {d['direct_additions']} | {d['frobenius_growth']:.3f} | {d['E_max_output_l1']} | {'PASS' if d['pass'] else 'FAIL'} |")
head='''# W15-B: matmul and Budnitz portals — partial audit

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
'''
tail='''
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
'''
(b/'REPORT_W15B_MATMUL_BUDNITZ_PORTALS.md').write_text(head+'\n'.join(rows)+'\n'+tail)
(b/'RECEIPT_W15B_MATMUL_BUDNITZ.md').write_text('''# W15-B receipt — PARTIAL (2026-12-20)
- Read-only GitHub; no CAPTCHA bypass; a later raw request returned HTTP 429.
- Author: 2 public repos (1 target, 1 fork); author-neighborhood graph not enumerated.
- Target: 1 branch (main), 0 non-main branches, 0 PRs, 0 issues, 15 commits; head `8fdaf94097`.
- 10 releases, 1,245 JSON schemes. Q: 46/1,245 checked, 46 PASS, 0 FAIL; 1,199 unchecked.
- 40/40 passed each of three Python modes; outputs identical; corrupted scalar control fails.
- Integer `<2,8,11>:137`: F2 1/1 and F3 1/1; G≈1425.911, E=886; max |c|=5.
- Integer `<2,10,12>:184`: G≈1243.747, E=696; max |c|=2; direct additions 1968.
- Rational `<2,6,9>:85`: G≈5605.224, E=50498/3; not all denominators dyadic.
- Budnitz: 556 links; 526 math-link occurrences/516 distinct URLs including navigation; 5 pages and PDFs inspected.
- Turn-0 SOP-19: 2/7 candidate pillars; observed-operator rerun 3/7. No transfer certified.
- Math: decomposition gives rank upper bounds; finite-profile converse does not supply a tensor morphism.
- ML: count and stability proxies raise concerns; quantized error and speed remain unmeasured.
- Next: finish corpus checks; benchmark kernels; replay graph LP dual and construct Farkas map.
''')
