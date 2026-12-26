# W15-B3 · Exact matrix multiplication and Budnitz inertia audit

**Status: partial, not a certificate of the requested full corpus.** This report certifies the 60-file, size-ordered sample in the linked JSON. A larger run and three separate full-corpus parity runs have been started, but no complete output or corpus-wide frontier is claimed here. The three parity logs are `w15b3_work/full_normal.log`, `full_optimized.log`, and `full_werror.log`; the corresponding JSON output is written only after integer verification, independent checks and controls complete. This report is a snapshot and does not update itself. The sample contains 60 PASS, 0 FAIL, 0 SKIP within its selected files; the other 1,185 files are outside that completed sample. Full-corpus parity, corpus-wide top 25, and corpus-wide precision selection remain unverified. In particular, the requested under-60-second full sweep was not achieved.

## Corpus and exact check

The local release folders contain 1,245 JSON files. The schema calls the three dimensions `n`, the rank `m`, and uses `u_sparse`, `v_sparse`, `w_sparse` indexed by rank, with `i` indices and `c` integer or rational-string coefficients. `U` and `V` use row-major indices; output `W` uses column-major indices. [Verifier](w15b3_work/verify_all_1245_exact.py) parses `Fraction` coefficients, takes an LCM per factor, and verifies integer residuals of all tensor entries, treating absent sparse entries as zero. It fails rather than skipping malformed or incorrect files. No network calls are used by the verifier. The initial multiprocessing runs used Python’s default `/var/tmp` for forkserver socket bookkeeping; the script now directs future multiprocessing temporary files into the requested work directory. The earlier runs did not meet the requested working-file placement constraint.

For each completed scheme the machine-readable result records `G = Σ_r ||u_r||_1 ||v_r||_1 ||w_r||_1` exactly, which is deliberately **different** from the earlier report's Frobenius-norm G. It records direct additions `Σ_r max(nnz(u_r)−1,0) + Σ_r max(nnz(v_r)−1,0) + Σ_z max(nnz(w_z)−1,0)`, without common-subexpression sharing or scalar multiplication cost. Schoolbook uses `mnp` products and `mp(n−1)` additions. Classification uses reduced denominators; pure integers are listed separately from other dyadics. Omega is `3 ln(R)/ln(mnp)` and is only a proxy for repeatedly applying a compatible rectangular construction, not a benchmark result.

The completed sample parity used the earlier independent [Fraction verifier](w15b_portals/verify_matmul_schemes.py) which has separate verification code and no shared verification functions. The current standalone script also includes a separately implemented Fraction checker; its three sample parity runs produced the same hash as the earlier reference-based runs; the final revision adds an output-path option. Within the 60-file sample, 25 selected from four interleaved rankings passed this checker; 60 single-coefficient perturbations were rejected by both checkers. The sample-only three modes `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` produced identical SHA-256 `34506efeb9282a6dee34d116b6f906e95229442947f023a295d9dc24769abbf4`. AST inspection found zero bare asserts in the new verifier. These checks do not establish full-corpus parity.

The three lowest omega values **within this sample** are:

| File | Shape; rank | omega_eff |
|---|---:|---:|
| r10/orly_2026-7x7x8_m274.json | 7×7×8; 274 | 2.820071330142026 |
| r10/orly_2026-7x7x7_m246.json | 7×7×7; 246 | 2.8291807505115547 |
| r10/orly_2026-4x7x9_m185.json | 4×7×9; 185 | 2.8323118404043766 |

The sample's three-objective nondominated eligible set is `2x10x12_m184`, `4x7x9_m185`, `7x7x8_m274` (all r10); see [sample output](w15b3_work/sample60_normal.json) for exact metrics and filenames. This is not the corpus frontier.

**Universal L1 result.** For any exact decomposition, sum the absolute values of all entries of the multiplication tensor. It has exactly `mnp` unit entries, so by the triangle inequality `mnp ≤ Σ_r ||u_r||_1 ||v_r||_1 ||w_r||_1 = G`. Thus no exact scheme in this corpus or elsewhere can beat schoolbook on this specific G; schoolbook attains equality. This does not assert a comparison for the prior Frobenius G or for actual rounding error.

## Illustrative finite-precision simulation

[Simulation](w15b3_work/simulate_precision.py), [results](w15b3_work/precision_simulation.json): the five lowest normalized-G eligible schemes **in the 60-file sample**, one deterministic input draw per shape with seed 20261220. Inputs are uniform on [−0.75,0.75], then rounded in the tested arithmetic. Reference products use those rounded inputs with ordinary high-precision accumulation. BF16 is simulated by float32 then round-to-nearest-even to BF16 at each scalar operation; INT8/INT4 use signed saturating fixed point with scale `2^(bits−2)` and nearest-even rounding at each operation. Each method uses matching input, products and accumulation quantization. This fixed-point model is intentionally specified and is not a model of typical wide-accumulator kernels, nor does one draw determine practical stability.

| Scheme (r10) | BF16 relative L2 school / scheme | INT8 school / scheme | INT4 school / scheme |
|---|---:|---:|---:|
| 2x10x12_m184 | .0040 / .0179 | .0187 / .8692 | .3257 / .9027 |
| 2x10x13_m200 | .0034 / .0389 | .0161 / 1.2912 | .3207 / 1.0384 |
| 2x10x14_m215 | .0059 / .0417 | .0170 / 1.3387 | .2656 / 1.4004 |
| 4x7x9_m185 | .0043 / .0343 | .0207 / 1.6743 | .4002 / 1.6349 |
| 7x7x8_m274 | .0039 / .0590 | .0212 / 1.3049 | .3283 / 1.4575 |

Many integer scheme intermediates saturated in this particular model; raw counts and max errors are in the JSON. No corpus-wide lowest-five claim, learned-model accuracy, multi-seed error distribution, gauge optimization, or kernel latency has been established.

## Budnitz: own terms first

Source: [article page](https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/) and [paper PDF](https://jacobbudnitz.com/manuscripts/reduced-graphs-attaining-inertia-equality.pdf), locally preserved as [HTML](w15b3_work/budnitz_reduced_graphs.html), [PDF](w15b3_work/budnitz_reduced_graphs.pdf), and [extracted text](w15b3_work/budnitz_reduced_graphs.txt). The paper uses the **unsigned simple-graph adjacency matrix**, not a graph Laplacian. Its inertia `(p,z,q)` counts positive, zero and negative adjacency eigenvalues. In its own wording, “A graph is reduced if it has neither isolated vertices nor two vertices with identical open neighborhoods.” The equality is `2p=q(q+1)`.

The paper considers k≥6 clique points, a family F of distinct point pairs, one pair vertex adjacent to its two points, pair-pair edges exactly for disjoint pairs, then deletes selected pair-pair edges. D is the graph of deletions, on the retained pair vertices. Theorem 1 states, under at least three isolated vertices in D, that equality holds exactly when either one pair is absent and at most one edge is removed, or every pair is present and the deleted edges form a matching of size two. The former graphs are nonsingular, the latter have nullity one. The isolation assumption matters: the theorem does not classify all possible deletions.

Let C be point-pair incidence and `a=(k−5)/(k−1)`. Its adjacency block matrix is `[[J−I,C],[Cᵀ,J+I−CᵀC−A(D)]]`. The point block inverse is `J/(k−1)−I`, with inertia `(1,0,k−1)` in the paper's `(positive,zero,negative)` order. Congruence gives the actual Schur complement `S=I−A(D)+aJ`. The proof shows equality forces S positive semidefinite and at least `binom(k,2)−1` pair vertices. Explicit negative-form witnesses rule out degree ≥5 and then intersecting deletion edges under the stated isolation hypothesis. Thus D must be a matching; computing the kernel of `I−A(D)+aJ` and the resulting inertia yields the classification. This combinatorial argument is not supplied by Haynsworth alone.

The local Conway-99 HTML and text were searched for GitHub or Zenodo URLs; none was found. This observation does not establish that companion data do not exist elsewhere.

## Four-step bare-form transfer

1. **Source object and hypotheses:** the block adjacency matrix and its nonsingular point block `J−I`; source target is the graph-specific equality `2p=q(q+1)` under the paper's deletion and isolation conditions.
2. **Exact structural alignment:** Haynsworth applies directly, without modifying its formula, to this symmetric rational block matrix. The paper itself performs that congruence; `(p,z,q)(M)=(p,z,q)(J−I)+(p,z,q)(S)`.
3. **Obstruction and countercheck:** ordinary Kron reduction starts from a Laplacian with nonpositive off-diagonal entries and zero row sums and (under grounded connectivity) a positive-definite eliminated block. Here the eliminated adjacency block has five negative eigenvalues for k=6; its Schur complement has positive off-diagonal entries and nonzero row sums. Identifying S unchanged as the standard Laplacian Dirichlet-to-Neumann operator fails. Both formulas are instances of algebraic Schur complementation; a different, justified construction could still relate them.
4. **Bounded verdict:** PASS for Haynsworth as an identity on the paper's matrices, with its invertibility hypothesis; FAIL for unchanged standard Laplacian Kron/DtN semantics on those matrices. Neither implies the classification without the separate combinatorial proof.

[Exact rational test](w15b3_work/test_budnitz_inertia_exact.py) implements symmetric rational congruence, including a 2×2 pivot fallback. It constructs all five k=6 examples in the paper, computes the actual Schur complement and checks its closed form, and compares inertias. [Results](w15b3_work/budnitz_exact_results.json): all-pair deletion counts 0,1,2 give `(16,0,5)`, `(16,0,5)`, `(15,1,5)`; omitting 56 with 0 or 1 deletion gives `(15,0,5)` twice. The two-deletion case uses edges 12–34 and 13–24. For the first example, S has positive off-diagonal entries and first row sum 4. These finite tests check the examples, not the general theorem's proof.

## SOP-25 × SOP-27 false-bedrock sieve

| Claim | T1 baseline / scope | T2 alternative | T3 negative control or discriminator | T4 bounded result |
|---|---|---|---|---|
| All schemes exact | 60 completed sample files of 1,245 | independent Fraction method | 60 corruptions rejected by both | Sample verified; full run and full parity not certified |
| Practical ML benefit | one seeded draw, five sample schemes | three finite arithmetic models, same input | schoolbook comparison; saturation recorded | Model-specific finite observations only; benefit FALSE_BEDROCK_SUSPECT |
| G beats schoolbook | exact L1 definition and multiplication tensor | earlier report uses a different Frobenius quantity | triangle-inequality proof | Impossible for this G; says nothing by itself about runtime or empirical stability |
| Haynsworth transfer | rational adjacency and invertible point block | explicit Schur construction | five exact example checks | identity PASS under stated hypotheses; classification needs additional proof |
| Kron transfer | actual adjacency block and S | ordinary Laplacian requirements | indefinite eliminated block, positive off-diagonal and nonzero row sums | unchanged Laplacian/DtN identification FAIL |
| Whole theorem | source hypotheses and published argument | examples are not proof of all k | unresolved cases outside isolation assumption | bounded to paper's theorem and assumptions, not independently formal-verified here |

## Artifact hashes (SHA-256)

| Artifact | SHA-256 |
|---|---|
| 60-file sample | `34506efeb9282a6dee34d116b6f906e95229442947f023a295d9dc24769abbf4` |
| integer verifier | `28101b9eba0c6e79b3a3a9945e6e4038bc4e01874203f0af227202f26a19d26c` |
| precision results | `5564f85dce140d71705fbe574a0799172180b777bdc0274aed8856309639ec7a` |
| Budnitz PDF | `75c189829e582db9b8e68d5d2ea55db6b965acf9e0ca946d05f99e5ac1aec217` |
| exact-Q results | `5047b974bb8f63c6adab0639a3234326be7975162261e558509eded0f62fd271` |
| exact-Q test | `c7ced44b04db6f1133bcbcf9bdf0e6cf915ca5cf21f3fa79bbfaa734f06b3a44` |
