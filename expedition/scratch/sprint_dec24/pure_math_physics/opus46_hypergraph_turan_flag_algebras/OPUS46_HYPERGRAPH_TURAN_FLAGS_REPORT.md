# OPUS-46: Exact-rational flag-algebra certificates for 3-graph Turán problems, inducibility and K4 Ramsey multiplicity

**Research record, 30 December 2026.** CPU only. All certificates were checked by the stdlib-only system `python3` (3.14.8).

## 0. Verdict in one paragraph

16 exact-rational plain flag-algebra certificates were produced. Six are graph certificates (r=2) and ten are 3-graph certificates (r=3).

- Each was independently re-verified from first principles by `verify_hypergraph_flags.py`. That checker is pure stdlib, uses only `int`/`Fraction`, has no floats, no `/` operator and no `assert`, and audits its own source for these properties.
- Each is sandwiched by an explicit construction whose forbidden-freeness and exact limit density the checker recomputes.
- **6 certificates are sharp**: lower bound = upper bound exactly. They are Mantel, Turán K4, Goodman, C5-in-triangle-free, **π(F5) = 2/9**, and **max induced K4⁻ density in K4⁽³⁾-free 3-graphs = 16/27**.
- **All 16 are tagged N0.** The 2026 literature already contains exact certificates that are at least as strong for every non-sharp target attempted here:
  - K4⁽³⁾: Jeong et al. < 0.557789 at n=7, exact and in Lean.
  - K4⁻: Baber–Talbot 0.2871, exact.
  - C5⁽³⁾: solved exactly as 2√3−3, Graham and Dvořák–Lidický–Pfender–Volec.
  - c(K4): Grzesik–Lee–Lidický–Volec 1/33.77 at n=9.
- **No N1 or N2 claim is made.**

Hygiene:

- The mutation suite kills **259/259** mutants across **88** distinct mutation kinds, with 0 survivors and 0 crashes.
- 3× R4 parity holds for both scripts; see `R4.json`.
- An independent second-method recheck reproduces every model count. It also recomputes all slacks with different algorithms; see §5 for the exact coverage.

## 1. Results

Upper decimals are rounded toward +∞ and lower decimals toward −∞, both to 9 places. "Gap" is (upper − lower), rounded up. For `min` problems (Goodman, Ramsey) the flag certificate is the lower bound and the construction is the upper bound.

| Certificate | n | models | Flag bound (exact) | Flag bound ≈ | Construction (exact) | Constr. ≈ | Gap ≤ | Tight models | Tag |
|---|---:|---:|---|---|---|---|---|---:|---|
| [G01_mantel_n4](certificates/G01_mantel_n4.json): π(K3) ≤ | 4 | 7 | 1/2 | 0.500000000 | 1/2 (K_{n/2,n/2}) | 0.500000000 | **0** | 3 | N0 |
| [G02_turan_K4_n5](certificates/G02_turan_K4_n5.json): π(K4) ≤ | 5 | 29 | 2/3 | 0.666666667 | 2/3 (T₃(n)) | 0.666666666 | **0** | 5 | N0 |
| [G03_goodman_n3](certificates/G03_goodman_n3.json): c(K3) ≥ | 3 | 4 | 1/4 | 0.250000000 | 1/4 (two red cliques) | 0.250000000 | **0** | 4 | N0 |
| [G04_C5_in_triangle_free_n5](certificates/G04_C5_in_triangle_free_n5.json): max C5 density in K3-free | 5 | 14 | 24/625 | 0.038400000 | 24/625 (C5 blow-up) | 0.038400000 | **0** | 10 | N0 |
| [G05_ramsey_K4_n6](certificates/G05_ramsey_K4_n6.json): c(K4) ≥ | 6 | 156 | 35938641/1250000000 | 0.028750912 | 3769/124416 (Thomason 1997) | 0.030293532 | 0.001542619 | 0 | N0 |
| [G06_ramsey_K4_n7](certificates/G06_ramsey_K4_n7.json): c(K4) ≥ | 7 | 1044 | 145864159/5000000000 | 0.029172831 | 3769/124416 | 0.030293532 | 0.001120700 | 0 | N0 |
| [H01_F5_n6](certificates/H01_F5_n6.json): π(F5) ≤ | 6 | 55 | **2/9** | 0.222222223 | 2/9 (balanced complete 3-partite) | 0.222222222 | **0** | 4 | N0 |
| [H02_K4_n5](certificates/H02_K4_n5.json): π(K4⁽³⁾) ≤ | 5 | 23 | 2865381099/5000000000 | 0.573076220 | 5/9 (Turán) | 0.555555555 | 0.017520665 | 1 | N0 |
| [H03_K4_n6](certificates/H03_K4_n6.json): π(K4⁽³⁾) ≤ | 6 | 964 | 5616656611/10000000000 | 0.561665662 | 5/9 (Turán) | 0.555555555 | 0.006110106 | 0 | N0 |
| [H04_K4minus_n5](certificates/H04_K4minus_n5.json): π(K4⁻) ≤ | 5 | 11 | 1666666677/5000000000 | 0.333333336 | 2/7 (iterated Frankl–Füredi) | 0.285714285 | 0.047619050 | 1 | N0 |
| [H05_K4minus_n6](certificates/H05_K4minus_n6.json): π(K4⁻) ≤ | 6 | 106 | 1488975167/5000000000 | 0.297795034 | 2/7 | 0.285714285 | 0.012080748 | 1 | N0 |
| [H06_C5tight_n6](certificates/H06_C5tight_n6.json): π(C5⁽³⁾) ≤ | 6 | 835 | 4682872413/10000000000 | 0.468287242 | 118973869476/256353060613 (Mubayi–Rödl type) | 0.464101615 | 0.004185627 | 1 | N0 |
| [H07_C5minus_n6](certificates/H07_C5minus_n6.json): π(C5⁽³⁾⁻) ≤ | 6 | 145 | 1266923751/5000000000 | 0.253384751 | 1/4 (iterated edge) | 0.250000000 | 0.003384751 | 1 | N0 |
| [H08_K4minus_F32_n6](certificates/H08_K4minus_F32_n6.json): π(K4⁻, F3,2) ≤ | 6 | 91 | 1481481497/5000000000 | 0.296296300 | 5/18 (H6 blow-up) | 0.277777777 | 0.018518522 | 1 | N0 |
| [I01_induced_K4minus_n6](certificates/I01_induced_K4minus_n6.json): ind. density of K4⁻ ≤ | 6 | 2136 | 1629779251/2500000000 | 0.651911701 | 16/27 (Turán) | 0.592592592 | 0.059319108 | 0 | N0 |
| [I02_induced_K4minus_in_K4free_n6](certificates/I02_induced_K4minus_in_K4free_n6.json): ind. K4⁻ in K4⁽³⁾-free ≤ | 6 | 964 | **16/27** | 0.592592593 | 16/27 (Turán) | 0.592592592 | **0** | 8 | N0 |

### Comparison with the literature

Details and sources are in [PRIOR_ART_HYPERGRAPH_FLAGS.md](PRIOR_ART_HYPERGRAPH_FLAGS.md).

- **H03 (K4⁽³⁾, n=6): 0.5616656611.** This reproduces Razborov's 2010 floating-point n=6 value 0.561666, with the same 964 admissible 3-graphs.
  - Exact versions already existed: Baber–Talbot 2011 (integer-checked) and Falgas-Ravry–Vaughan 2013 (rational).
  - The best exact bound is Jeong–Park–Im–Lee–Yang 2026, **< 0.557789** (n=7, Lean 4). It beats this certificate by 0.0039.
  - The best numerical bound is Lidický–Volec 2026, 0.557522 (float).
- **H05 (K4⁻, n=6): 0.2977950334.** This reproduces Razborov's floating-point n=6 value 0.2978, with the same 106 models.
  - Literally, this fits the brief's N1 wording: an exact confirmation of a floating-point published bound.
  - It is **dominated** by Baber–Talbot's exact 0.2871 (n=7) and Falgas-Ravry–Vaughan's rational 0.286889, so it is tagged N0.
  - The best numerical bound is Lidický–Volec 2026, 0.286504 (n=8, float only).
- **H06 (C5⁽³⁾, n=6): 0.4682872413.** Razborov reports 0.4683 (835 models, float); Falgas-Ravry–Vaughan report 0.468287 (rational). The plain n=6 optimum reported by Dvořák–Lidický–Pfender–Volec is 0.46828664.
  - Our Clarabel solve ended "optimal_inaccurate", so our rational bound is 6·10⁻⁷ above that optimum.
  - The problem is now **solved exactly**: π(C5⁽³⁾) = 2√3−3 (Graham, Nov 2026, unreviewed; Dvořák–Lidický–Pfender–Volec, Dec 2026, exact + Lean). Our lower side is a rational-weight version of the Mubayi–Rödl construction, 0.4641016151 < 2√3−3.
- **H07 (C5⁻, n=6): 0.2533848.** The true value 1/4 was proved by Lidický–Mattes–Pfender (2024) and Bodnár–León–Liu–Pikhurko (2024) using larger flags plus stability. Plain n=6 is not sharp.
- **H08 (K4⁻ and F3,2, n=6): 0.29629630** (the numerical optimum looks like 8/27). Falgas-Ravry–Vaughan prove 5/18 with larger flags, so plain n=6 is not sharp.
- **I01: 0.6519117004.** This matches Falgas-Ravry–Vaughan 2012, π_{K4⁻}(∅) < 0.651912.
- **I02: sharp 16/27.** This is a certificate for Falgas-Ravry–Vaughan's theorem π_{K4⁻}(K4) = 16/27 at n=6.
- **H01: sharp 2/9.** This is a flag-algebra proof of the Frankl–Füredi theorem π(F5) = 2/9 at n=6. The literature search found no earlier n=6 flag certificate for F5, but the theorem itself is classical (N0).
- **G05/G06 (c(K4)): 0.0287509 (n=6) and 0.0291728 (n=7).**
  - n=7 beats Sperfeld (1/35 ≈ 0.028571) and Nieß (204603019/7112448000 ≈ 0.028767).
  - Both are below Vaughan/Flagmatic (0.0294343) and Grzesik–Lee–Lidický–Volec (1/33.77 ≈ 0.0296, 9-vertex flags).
  - The upper side is Thomason's 1997 core M4⊗K4⊗((K3⊗K3)⊙K2) on 288 vertices, recomputed exactly as **3769/124416** ≈ 0.0302935. This matches Even-Zohar–Linial's value; "1/33" in the brief is a rounding of Thomason's 1989 bound.
  - The best known upper bound is Parczyk–Pokutta–Spiegel–Szabó, < 0.030145. It was not reproduced here.
- **Model counts as an independent sanity check.** 964 (K4-free), 106 (K4⁻-free) and 835 (C5-free) on 6 vertices coincide with the numbers printed by Razborov 2010.

## 2. What exactly is certified

A model is an admissible r-graph on n vertices: it contains no forbidden configuration as a (not necessarily induced) subgraph. For a type τ (a labelled admissible k-graph) and flags F₁,…,F_s of order m with 2m−k ≤ n, the checker counts, for each model G, the following integer:

c_τ(i,j; G) = #{(θ, A, B) : θ an injective k-tuple with G[θ] = τ exactly, A, B disjoint (m−k)-subsets of V∖θ, (θ,A) ≅_τ F_i, (θ,B) ≅_τ F_j}

It normalises by N = (n)_k · C(n−k, m−k) · C(n−m, m−k). For a positive semidefinite rational Q_τ, the slack is checked for every model G:

- `max` problems: slack(G) = B − Σ_H w_H d(H,G) − Σ_τ ⟨Q_τ, c_τ(·,·;G)⟩/N_τ ≥ 0
- `min` problems: the sign is reversed.

Here d(H,G) is the induced density of the h-vertex graph H in G.

The standard averaging argument then gives lim d_obj ≤ B (or ≥ B). The argument is: induced densities are averages over n-subsets, products of flag densities converge to the counts above, and Σ⟨Q, v vᵀ⟩ ≥ 0.

**What is machine-checked** is the finite inequality system. The asymptotic flag-algebra lemma is the standard theorem of Razborov (2007). It is used, not re-proved.

The checker recomputes all of the following from scratch:

1. **Models, by one-vertex augmentation.**
   - Canonical form: iterated colour refinement, then minimisation over all refinement-respecting placements. |Aut| is the number of minimising placements.
   - **Completeness check at every order:** Σ_{classes} n!/|Aut| = Σ_{(n−1)-classes} (n−1)!/|Aut| · #admissible links.
   - Built-in self-tests reproduce the known class counts: graphs 1,2,4,11,34,156; 3-graphs 1,1,2,5,34; triangle-free graphs 1,2,3,7,14,38; and the labelled count 2¹⁰ for 3-graphs on 5 vertices.
2. **Flags.** All labelled extensions of the type are enumerated, filtered for admissibility, and canonicalised with the labels fixed. Every certificate flag must be admissible, extend τ exactly, be in canonical form and be distinct.
3. **Products,** counted as defined above.
4. **PSD.** Each Q_τ is stored as an integer upper triangle over a common denominator, in lowest terms. PSD is checked by exact rational LDLᵀ: all pivots must be ≥ 0, and a zero pivot forces a zero row. Ranks are reported.
5. **Slacks and claims.** All slacks are computed exactly. The following claims must match the recomputation exactly: B, minimum slack, number of tight models, model and labelled-model counts, PSD ranks, and a SHA-256 digest of all (model, slack) pairs.
6. **Construction sandwich.** Every certificate carries a weighted pattern blow-up. Pattern edges are r-multisets of parts, and parts may be recursive (iterated blow-up).
   - **H-freeness** is decided exhaustively. A copy of H with ≥ 2 vertices has a top level at which it is not inside one recursive part. So it embeds iff some φ: V(H) → parts, not constant onto a recursive part, sends every edge either inside one recursive part or onto an allowed multiset, with every recursive fibre embedding recursively. Fibres are strictly smaller, so the recursion terminates.
   - **Densities are exact:** Σ over φ ∈ parts^h of weight × [the induced pattern graph ≅ H]. For iterated constructions with the edge objective, the density is P/(1 − Σ_rec x_p^r). For complete/empty-graph objectives (Ramsey), a bitset clique-homomorphism count is used.
   - The checker requires construction ≤ B for max problems and ≥ B for min problems, so a sign error or over-claim cannot pass.

## 3. Constructions used (all verified H-free by the checker)

| Target | Construction | Exact limit |
|---|---|---|
| K3, K4 (graphs) | balanced complete bipartite / tripartite | 1/2, 2/3 |
| c(K3) | two equal red cliques, blue between | 1/4 |
| C5 in K3-free | balanced C5 blow-up | 24/625 |
| c(K4) | Thomason 1997: M4⊗K4⊗((K3⊗K3)⊙K2), 288 parts, XOR products, independent parts | 3769/124416 |
| F5 | balanced complete 3-partite | 2/9 |
| K4⁽³⁾, induced K4⁻ | Turán: 3 parts, triples {0,1,2}, {0,0,1}, {1,1,2}, {0,2,2} | 5/9 edges; 16/27 induced K4⁻ |
| K4⁻ | Frankl–Füredi: iterated balanced blow-up of the 2-(6,3,2) design {∞,i,i+1}, {i,i+1,i+3} (mod 5) | 2/7 |
| K4⁻ ∧ F3,2 | balanced (non-iterated) blow-up of the same design | 5/18 |
| C5⁽³⁾ | parts A, B with \|A\| = 262087/413403 ≈ (3−√3)/2; all AAB triples; iterate in B | 118973869476/256353060613 ≈ 0.4641016151 |
| C5⁽³⁾⁻ | iterated balanced blow-up of one edge | 1/4 |

## 4. How the certificates were found (untrusted path)

`generate_hypergraph_flags.py` ran in `~/.venvs/aletheia-gpu` with `CUDA_VISIBLE_DEVICES=""`. It builds the SDP from the checker's indexing and solves it with cvxpy + Clarabel. Then it rounds:

- **Non-sharp targets.** Each block is eigen-clipped, shifted by 10⁻⁹·I, and rounded to denominator 10¹⁰. B is then the exact maximum (or minimum) over all models, rounded outward to 10 decimal places. The rounding cost is ≤ 10⁻⁸ in every case.
- **Sharp targets.** The kernel vectors forced by the extremal construction (flag densities at every root embedding) are computed exactly. Q_τ = P R Pᵀ is parametrised on their orthogonal complement. R is rounded, then projected exactly onto the affine space where every numerically tight model has slack 0.
- **Goodman** at n=4 has every model tight and extra kernel, so this snapping failed there. The classical argument is a type-1 inequality, so Goodman is certified at n=3.

All SDPs took < 5 min CPU. The largest was G06: 1044 models and 39 blocks of size ≤ 72, in 254 s. Peak RAM was far below 4 GiB.

The certificates directory is 1.4 MB, so < 4 MiB. G05 and G06 each embed the 288-part Thomason pattern (20736 pattern edges). No `.npy`/`.npz` scratch files exist.

**Environment change made during this work:** cvxpy 1.10, clarabel and scs were not installed in the venv. I installed them with `uv pip install --python ~/.venvs/aletheia-gpu/bin/python3 clarabel scs cvxpy`. No other system state was changed.

## 5. Verification, mutation, parity

- **`verify_hypergraph_flags.py`:** all 16 PASS in about 67 s per run (`verification_report.json`). It self-audits its own source for float literals, `/`, `**`, `assert`, `float`, `eval`, `exec`, `__import__` and non-allowlisted imports.
  - Strict JSON parsing: duplicate keys, float literals, NaN/Infinity, BOM and non-UTF-8 are all rejected.
  - Rationals must be canonical (`-?(0|[1-9]\d*)(/[1-9]\d*)?`, lowest terms, denominator > 1, no `-0`).
  - Booleans are rejected where integers are expected, and unknown or missing keys are rejected.
  - A resource cap fails closed on infeasible enumerations.
- **`mutate_hypergraph_flags.py`:** baseline 16/16 pass, then **259 mutants over 88 kinds: 259 killed, 0 survivors, 0 crashes** (`mutation_report.json`). Every kind's kill reason was inspected and is the intended one.
  - The kinds cover bound shifts, including B − minslack − 10⁻⁴⁰ and B beyond the construction; Gram negation, indefinite rank-one perturbations, zeroing, permutation, non-lowest terms and malformed entries; flag swaps, duplicates, non-canonical or inadmissible flags, and flags not extending the type; type, block, objective, theory, n and uniformity changes; every claim field; every construction field, including weights, H-containing patterns, recursion toggles and the claimed density; and schema and raw-JSON attacks.
  - Two early "survivors" were semantically equivalent mutants. One swapped two flags under which the Goodman Gram matrix is invariant. The other added a forbidden graph already excluded by K3-freeness. Those mutators were fixed to always change semantics.
- **3× R4** for both scripts, under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C` with `python3 -I -B`, `-I -O -B` and `-I -B -W error`: exit 0, empty stderr, byte-identical stdout. Recorded in `R4.json` and sealed in `SHA256SUMS`.
- **`independent_recheck.py`** is a second method that shares no code with the checker (`independent_recheck_report.json`).
  - Labelled admissible graphs are counted by backtracking over lexicographic r-subsets with incremental copy pruning.
  - Models are regenerated by a different canonical form (minimisation over degree-sorted relabellings, no refinement); for small cases it is cross-checked against full n! automorphism counts.
  - It checks Σ n!/|Aut| = labelled count, and model and labelled counts against the claims: **16/16 PASS**.
  - For the 11 certificates with ≤ 400 models, it also recomputes every slack with a different algorithm. Flags are identified by explicit isomorphism tests against the listed flags (no canonical forms). Products are counted over ordered tuples with the matching normaliser. PSD is checked by LDLᵀ in reversed index order. Objective densities use explicit isomorphism. Result: **11/11 PASS**. The `--full` mode covers the 5 large certificates; see §7.

## 6. Limits and honest caveats

1. **No novelty beyond N0.** Every non-sharp bound here is weaker than an existing exact certificate, and every sharp one certifies a known theorem. The brief anticipated N1 for exact n=6 K4⁽³⁾, K4⁻ and c(K4). Exact versions of the K4⁽³⁾ and K4⁻ n=6 values (or stronger ones) already exist, and our c(K4) bounds are below published exact or rounded ones.
2. **Not attempted or not feasible within budget:**
   - **Fano plane** needs order ≥ 7 with essentially all 3-graphs on 7 vertices admissible.
   - **K4⁻ at n=7.** There are 8157 models, which is enumerable in 22 s. But the 5-vertex types have flag spaces of a few hundred, so the certificate would exceed the 4 MiB budget, and pure-Python exact LDLᵀ on ~300×300 blocks is too slow for 3× R4. No symmetry reduction was implemented.
   - **π(K4⁻, F3,2) = 5/18** likewise needs n=7.
3. **H06 SDP accuracy.** Clarabel reported `optimal_inaccurate`. The exact certificate is valid but sits 6·10⁻⁷ above the known plain n=6 optimum.
4. **Shared indexing.** The generator imports the checker's combinatorics, so a hypothetical engine bug would affect both. This is mitigated by (a) the checker's internal orbit-stabiliser completeness identity and self-tests, and (b) the independent second-method recheck.
5. **Trusted mathematics.** These arguments are documented above but not formalised:
   - the asymptotic flag-algebra inequality;
   - the iterated-construction density formula and the top-level embedding argument used for H-freeness of iterated blow-ups.
   The construction densities for G05/G06 rely on the standard fact that the limit densities of a blow-up are homomorphism densities with independent parts.

## 7. Files

- `verify_hypergraph_flags.py`: standalone checker.
- `mutate_hypergraph_flags.py`: mutation suite.
- `independent_recheck.py`: second-method recheck. Run with `--full` for slacks of all certificates.
- `generate_hypergraph_flags.py`: untrusted numerical search and rounding (venv only).
- `run_r4.sh`: parity harness and sealing.
- `certificates/*.json`: 16 certificates (schema `hypergraph-flag-cert/1`).
- `verification_report.json`, `mutation_report.json`, `independent_recheck_report.json`, `R4.json`, `SHA256SUMS`.
- `PRIOR_ART_HYPERGRAPH_FLAGS.md`: literature ledger with arithmetic types.
