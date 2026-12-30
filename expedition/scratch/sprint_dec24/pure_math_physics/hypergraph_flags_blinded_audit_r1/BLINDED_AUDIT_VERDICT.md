# PASS_WITH_FIXES

**All 16 encoded inequalities pass. The unpatched package fails strict input rejection and clean reproduction.** Release should wait for the parser, statement binding and reproducibility fixes below. No certificate needs a replacement matrix or a different rational bound.

The independent enumeration found **6,584** admissible isomorphism classes across the 16 questions, representing **4,615,193** labelled instances with repetitions between questions. The live candidate calculation had zero missing, spurious or duplicate classes. All 6,584 objective values and slacks agreed. Across 122 Gram matrices I obtained **3,191 positive pivots, 42 zero pivots and no negative pivots**. Six bounds are sharp. The other ten admit a strictly stronger asymptotic inequality, even without relying on the literature. I retain **N0 for all 16** at the level of the claimed extremal results.

The original command-line checker explicitly rejected **73/90** new challenges. It accepted 16 and crashed on one. The patched checker explicitly rejected **90/90** under each interpreter mode. No accepted challenge refuted the mathematical inequality for its actual encoded problem.

## What was audited

Paths with line numbers below are relative to the read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hypergraph_flags_blinded_r1`. Its manifest SHA-256 is `523e943e445645ca1c5e513e48fe9bd03c1b62a590561a849b110d88ef087ca4`. All 26 entries matched before and after, including the 16 one-line certificates. No extra file was found. This tests consistency with the supplied manifest, without authenticating its origin.

I examined the JSON specifications, reports and prior-art ledger before the checker implementation. I inspected the wrapper and file access for safe reproduction. I built the mathematical checker from the problem definitions and certificate inputs before reading the implementation in detail. It reads only the 16 certificate JSON files. A separate observer, `trace_audit.py`, runs each checker in isolation and compares outputs after the independent computation. It never supplies models, flags, pivots or coefficients to that computation. The numerical generator was outside the proof path and was not run.

## Certificate results

The ID is the filename stem in `certificates/`. Here \(K_4^-\) in H/I rows means three triples on four vertices. The H rows maximize triple density. Ramsey rows minimize the sum of the red and blue induced clique densities. \(U\) counts unlabelled classes and \(Z\) counts zero slacks. The PSD column gives positive pivots / total pivots in block order. A multiplier repeats a block size and rank. The remaining pivots are all zero. The witness column gives the independently recomputed opposite endpoint. Sharpness refers to the bound actually certified.

| ID | Problem | Bound | U | PSD pivots | Min slack | Z | Witness | Sharp | Tag | Re-proof |
|---|---|---:|---:|---|---:|---:|---:|:---:|:---:|:---:|
| G01_mantel_n4 | Triangle-free edges | ≤ 1/2 | 7 | 1/2, 3/4, 2/3 | 0 | 3 | 1/2 | Y | N0 | PASS |
| G02_turan_K4_n5 | K₄-free edges | ≤ 2/3 | 29 | 5/6, 7/8, 8/8, 7/8, 6/7 | 0 | 5 | 2/3 | Y | N0 | PASS |
| G03_goodman_n3 | Monochromatic triangles | ≥ 1/4 | 4 | 1/2 | 0 | 4 | 1/4 | Y | N0 | PASS |
| G04_C5_in_triangle_free_n5 | Triangle-free pentagons | ≤ 24/625 | 14 | 4/5, 4/8, 5/6, 3/5 | 0 | 10 | 24/625 | Y | N0 | PASS |
| G05_ramsey_K4_n6 | Monochromatic K₄ | ≥ 35938641/1250000000 | 156 | 4/4, 2×20/20, 11×16/16 | 1/15000000000 | 0 | 3769/124416 | N | N0 | PASS |
| G06_ramsey_K4_n7 | Monochromatic K₄ | ≥ 145864159/5000000000 | 1044 | 20/20, 4×72/72, 34×32/32 | 1481/25200000000000 | 0 | 3769/124416 | N | N0 | PASS |
| H01_F5_n6 | Avoid F₅ | ≤ 2/9 | 55 | 1/2, 10/12, 56/64, 20/20, 13/14, 8/8, 1/1 | 0 | 4 | 2/9 | Y | N0 | PASS |
| H02_K4_n5 | Avoid tetrahedron | ≤ 2865381099/5000000000 | 23 | 2/2, 8/8, 7/7 | 0 | 1 | 5/9 | N | N0 | PASS |
| H03_K4_n6 | Avoid tetrahedron | ≤ 5616656611/10000000000 | 964 | 2/2, 11/11, 64/64, 56/56, 50/50, 45/45 | 37/600000000000 | 0 | 5/9 | N | N0 | PASS |
| H04_K4minus_n5 | Avoid K₄⁻ | ≤ 1666666677/5000000000 | 11 | 2/2, 7/7, 4/4 | 0 | 1 | 2/7 | N | N0 | PASS |
| H05_K4minus_n6 | Avoid K₄⁻ | ≤ 1488975167/5000000000 | 106 | 2/2, 8/8, 41/41, 26/26, 18/18 | 0 | 1 | 2/7 | N | N0 | PASS |
| H06_C5tight_n6 | Avoid tight C₅ | ≤ 4682872413/10000000000 | 835 | 2/2, 12/12, 2×64/64, 50/50, 39/39, 30/30 | 0 | 1 | 118973869476/256353060613 | N | N0 | PASS |
| H07_C5minus_n6 | Avoid tight C₅⁻ | ≤ 1266923751/5000000000 | 145 | 2/2, 12/12, 64/64, 39/39, 20/20, 11/11, 7/7 | 0 | 1 | 1/4 | N | N0 | PASS |
| H08_K4minus_F32_n6 | Avoid K₄⁻ and F₃,₂ | ≤ 1481481497/5000000000 | 91 | 2/2, 8/8, 41/41, 25/25, 17/17 | 0 | 1 | 5/18 | N | N0 | PASS |
| I01_induced_K4minus_n6 | Induced K₄⁻ | ≤ 1629779251/2500000000 | 2136 | 2/2, 12/12, 5×64/64 | 1/45000000000 | 0 | 16/27 | N | N0 | PASS |
| I02_induced_K4minus_in_K4free_n6 | Induced K₄⁻ without K₄ | ≤ 16/27 | 964 | 1/2, 8/11, 59/64, 56/56, 49/50, 41/45 | 0 | 8 | 16/27 | Y | N0 | PASS |

`audit_summary.json` records each pivot as a reduced fraction, the symmetric pivot permutations, the labelled totals, gaps, strictness estimates and hashes. `runs/independent.IB.out` also contains every target mask, orbit size, objective, correction and slack.

## Why the proof works

1. **Completeness.** I traversed the entire interval of \(2^{\binom nr}\) bitmasks and marked every image of each first unseen mask under every permutation. These orbits partition the interval. Each first element is its orbit minimum. I rejected any orbit containing a forbidden edge set under an injection, allowing extra edges. Induced objectives instead require exact equality on the sampled subset. The observer took every candidate representative, minimized it independently over all \(n!\) relabellings, matched sorted sets bijectively and compared orbit sizes to \(n!/|\mathrm{Aut}|\). It reconstructed all 16 snapshot slack digests from independent slacks in candidate order. A match of counts alone would have been insufficient.
2. **Flag coefficients.** For a type with \(t\) labels and \(m\) vertices per flag, I fixed the first \(t\) vertices individually and minimized over permutations of each unlabelled tail. All admissible extensions of each declared labelled type occur exactly once. For every labelled image of a target, the first \(t\) positions give the root tuple and the next two groups of \(m-t\) positions give ordered disjoint tails. Images have equal multiplicity under all permutations. A nonmatching type contributes zero. Thus a pair count divided by orbit size is the unconditional coefficient, equivalent to dividing subset counts by
   \[
      (n)_t\binom{n-t}{m-t}\binom{n-m}{m-t}.
   \]
   Both off-diagonal orders contribute. No factor for root automorphisms, number of colours or probability of the type is missing. I compared complete sparse tables by hashing the ordered per-model counts after exact change of denominator, including the empty tables. All **1,414,381 nonzero entries** agree under this comparison. No transitivity of the host or equality of complementary colourings was assumed.
3. **PSD.** Only the upper triangle is serialized. I checked the row widths and positive denominator, reflected the triangle, checked symmetry and performed symmetric diagonal pivoting. With previous nonzero integer pivot \(p\) (initially 1) and common denominator \(h\), the scaled residual is \(A/(ph)\). The next rational diagonal is \(d/(ph)\) with \(d=A_{ii}\). The next integer residual has entries \((d A_{jl}-A_{ji} A_{il})/p\), with zero division remainder required. Every remaining diagonal is checked before each pivot. Every zero diagonal requires a zero remaining row and column. No tolerance or rank truncation is used.
4. **Sign and limit.** Write \(S=\sum\langle Q,P\rangle\). The upper slack is \(B-d-S\). The lower slack is **\(d-S-B\)**, as in `verify_hypergraph_flags.py:951–964`. The literal plus sign for the lower-bound test in the brief would fail on 2, 84 and 628 models of G03, G05 and G06 respectively. For example, a single edge on three vertices gives \(d=0,S=-1/4\) in G03. The minus sign yields equality. To see the implication, average over uniform induced \(n\)-sets in a large admissible host. Conditional on the roots, independent extension choices give \(x^\top Qx\ge0\). Conditioning on disjoint tails changes the expectation by a quantity tending to zero, since collision probability is at most \((m-t)^2/(N-t)\) in an \(N\)-vertex host and the matrices are fixed. Nonmatching roots give zero. Objective densities average exactly by subset symmetry. This proves the asserted asymptotic directions. Individual finite \(S\) values can be negative.
5. **Strictness.** An attained construction establishes equality. For each remaining row, a block with \(t\le1\) is positive definite and its type is certain. Completeness of its \(s\) flags gives \(\sum x_i=1\), hence \(\|x\|^2\ge1/s\). Its limiting correction is at least \(\det Q/(s\,\mathrm{tr}(Q)^{s-1})>0\) by bounding the other eigenvalues by the trace. Adding these contributions to minimum slack gives the exact positive `strict_improvement_at_least` in the summary. Zero slack on one small model therefore does not establish sharpness.

### Construction checks

Part assignments are ordered independent draws in the limit. For a fixed number of vertices, the difference from sampling without replacement vanishes. I enumerated every assignment of each forbidden graph, including maps identifying vertices within parts. For a recursive construction I allowed every deferred internal edge when testing a split. Even that relaxation admits no forbidden split here. Constant assignments into a recursive part reduce to the preceding depth, with empty leaves. For an edge objective the resulting recursion is \(D=a+(\sum_{i\in R} w_i^r)D\), where \(a\) is the top-level edge probability. The multiplier is strictly below one. Taking finite depth first and then increasing depth gives admissible sequences.

- **G01–G04.** Balanced two- and three-part complete graphs give \(1-1/2\) and \(1-1/3\). Two equal red cliques give \(2(1/2)^3\) and no blue triangle. A chord of a pentagon creates a triangle. The balanced pentagon blow-up gives \(5!/5^5=24/625\).
- **G05–G06.** I reconstructed all 41,328 possible adjacencies of the 288-part XOR product with \(G_{18}=(K_3\otimes K_3)\odot K_2\). The two outer factors commute after swapping coordinates. Red requires four distinct parts. Blue permits repetitions. For each blue clique of size \(s\le4\) the number of onto assignments is \(\sum_{j=0}^s(-1)^{s-j}\binom sj j^4\). Counting red and blue cliques by increasing-index neighbourhood intersections and dividing the ordered total by \(288^4\) gives \(3769/124416\) for both.
- **H01–H08.** The tripartite triple gives \(6/27\). Turán's cyclic pattern gives \(15/27\). The six-part design gives \(60/216=5/18\), or \(2/7\) when iterated in all parts. The AAB pattern with probabilities \(a,b\) and recursion in B gives \(3a^2b/(1-b^3)\) at the supplied rational weights. Iterating the three-part triple gives \((2/9)/(1-1/9)=1/4\).
- **I01–I02.** Among the 81 four-position words in the cyclic three-part construction, 48 yield exactly three triples. None yields four. This gives \(16/27\) in both settings. The unrestricted bound remains strictly above the witness.

## Findings

### Blocking for release under the requested acceptance tests

**B1. Noncanonical text passes the strict checker.** `verify_hypergraph_flags.py:95,130–141,826–829` uses a dollar end anchor with `match`. Python permits one last newline at that anchor. Integer conversion consumes the whitespace, and `"-0\n"` even defeats the negative-zero guard. Five rational strings and one ID escaped. The patch uses `fullmatch` for both fields. The mathematical values were unchanged.

**B2. Published identifiers and novelty can be reassigned.** `verify_hypergraph_flags.py:819–858,986–1015,1064–1087` validates the supplied problem but passes through its name and novelty. For example, doubling both Goodman weights and the Gram form, then doubling the bound and witness claim, preserves the four zero slacks. The output says PASS for `G03_goodman_n3` at 1/2 under the original title. The proved objective is twice the advertised one. Similarly the Mantel proof can be named for G02. The original manifest catches changed bytes if checked independently. The standalone CLI does not bind those statements. With no arguments an empty certificate directory also leads to a vacuous success (confirmed in a separate empty-directory control). The patch pins reviewed statements, including construction, objective, bound and prose, for the 16 reserved IDs, checks the default filename inventory and marks other explicitly supplied IDs as unpublished. It still recomputes the proof. A new statement under a reserved ID requires review and a new digest. No programmatic test of arbitrary historical prose is claimed.

**B3. Reproduction is not clean.** `independent_recheck.py:303` leaves 16 input files unclosed. Under warnings-as-errors, finalization emits 16 ResourceWarnings, 8,638 stderr bytes and exit 0. `run_r4.sh:3–19,24–43,45–50` omits this script, can print a false parity result without failing the shell, deletes broadly matched files and names two absent Markdown files when making the manifest. In the isolated unmodified copy it returned 0 and printed success despite 155 stderr bytes. `R4.json:9–58` covers only the verifier and mutator and is accurate for them. The patch closes files, uses an owned temporary directory, includes all three programs, checks all return codes, stderr and hashes before publishing results, and seals only present release files.

### Non-blocking for the 16 mathematical results

- **N1. Decoder and error handling.** `verify_hypergraph_flags.py:114–127,130–141,753,827–828,1072–1081` allows escaped unpaired UTF-16 surrogates in two tested prose fields. These are representable in Python's JSON decoder but violate the audit's Unicode scalar-value criterion. A 5,000-digit rational string raises an uncaught conversion error. This exits nonzero but produces no structured rejection. The patch validates prose, guards decimal limits and reports conversion, recursion and file errors.
- **N2. Secondary coverage.** `independent_recheck.py:5–17,34–36,66–91,131–146,193–230` describes broader full-permutation checks than it runs. It uses degree classes and compares automorphism counts by full search only for \(n\le6\) and at most 200 classes. The default 400-model cutoff occurs **before PSD and slack checking** on G06, H03, H06, I01 and I02. `independent_recheck_report.json:60,88,116,144,152` explicitly marks the slack skips. The patch clarifies coverage and labels the PSD skips too. I reproduced the default published run. Full coverage here comes from the new independent verifier, with no model-count cutoff.
- **N3. Bound descriptions.** `certificates/H08_K4minus_F32_n6.json:1` gives a title suggesting equality at 5/18 despite `verification_report.json:420–445` correctly reporting a gap. `certificates/H06_C5tight_n6.json:1` calls a numerical value an optimum and overstates reproduction of 0.468287. `certificates/I01_induced_K4minus_n6.json:1` turns a heuristic into a conjectured value. See also `generate_hypergraph_flags.py:114,122,126,131–134,163,171`. The patch updates the descriptions and generator metadata. No mathematical data change.
- **N4. Literature overstatements.** `PRIOR_ART_HYPERGRAPH_FLAGS.md:7–13,25–27,38,50–52,80,86–94,126–135`, `certificates/G05_ramsey_K4_n6.json:1`, `certificates/H03_K4_n6.json:1` and `certificates/H05_K4minus_n6.json:1` need the distinctions and updates below. The patch removes unqualified priority claims, separates interval arithmetic from exact rational verification and narrows the Lean claims.

### Source review and controls

The JSON hooks at `verify_hypergraph_flags.py:98–127` reject nested duplicate keys after escape decoding, decimal literals and nonfinite constants. Integer fields exclude booleans at `151–161,529–553,916–925,992–997`. Graph checks require ordered, distinct, in-range points and colex edge order. Lines `219–376` canonically augment models, test all forbidden injections and cross-check labelled counts. Lines `392–470,872–907` correctly order roots, fix labels and count disjoint tails. Although the generic checker permits partial flag lists, their omitted rows and columns have the effect of zero extension. This is mathematically sound with the full denominator. All supplied lists were complete. Lines `477–522,913–950` enforce symmetry by triangular representation, reject a coupled zero pivot and cache on the integer matrix. A positive common denominator cannot change inertia. Lines `560–623,633–786` test forbidden fibres and recompute blow-ups. Lines `951–1015` check every model and compute sharpness from the actual gap. There are no bare assertions or swallowed proof errors in the main verifier. The fixed false float indicator at `1060–1063` is a declaration, so I separately measured execution.

## Adversarial results and reproduction

I compared payload hashes with all 259 candidate mutants, required 90 distinct new hashes, ran a valid baseline for every seed, then invoked the unmodified verifier as a separate process on each file under `tmp_attacks/`. Temporary files were removed. Each child inherited the corresponding interpreter flags. A catch requires status 1, an explicit FAIL with reason, the correct input digest and no stderr. The child crash was captured separately from the harness's own stderr. The summary contains the input hashes, names, statuses, diagnostics and patched results for every case. The appendix lists the entire run.

| Probe group | Cases | Explicit FAIL | Accepted | Crash | Patched FAIL |
|---|---:|---:|---:|---:|---:|
| Encoding, schema, labels, objectives, construction | 74 | 65 | 8 | 1 | 74 |
| Indefinite Gram forms | 6 | 6 | 0 | 0 | 6 |
| Missing or duplicated target claims | 2 | 2 | 0 | 0 | 2 |
| Published attribution or objective substitutions | 8 | 0 | 8 | 0 | 8 |
| **Total** | **90** | **73** | **16** | **1** | **90** |

Counting only process exit gives 74/90 nonzero. The eight attribution cases are forgeries of published meaning, yet their underlying mathematical specifications are consistent. The six LF cases violate explicit canonical syntax. The two surrogate cases depend on Unicode interoperability criteria. The snapshot's own `mutation_report.json:20–26,1841` accurately records 259 kills in 88 mutation families. Its harness calls the parser and verifier in process (`mutate_hypergraph_flags.py:813–823,842–880`).

### Three-mode parity

CPython 3.14.8, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`. Each cell gives exit code / stderr bytes. The three stdout streams for every row are identical. Prefixes below identify the shared SHA-256, with full records in `audit_summary.json`.

| Program | -I -B | -I -O -B | -I -B -W error | stdout SHA-256 prefix | R4 |
|---|---:|---:|---:|---|---|
| Original verifier | 0/0 | 0/0 | 0/0 | 402d29ba8813 | PASS |
| Original mutation suite | 0/0 | 0/0 | 0/0 | ce6f8cca95df | PASS |
| Original independent_recheck | 0/0 | 0/0 | 0/8638 | 4578153d1969 | FAIL |
| New independent proof | 0/0 | 0/0 | 0/0 | 1bd15c261e88 | PASS |
| New probes, original target | 0/0 | 0/0 | 0/0 | d5abfa1b7c39 | PASS |
| Candidate trace and cross-check | 0/0 | 0/0 | 0/0 | e9655e62dc01 | PASS |
| Independent trace | 0/0 | 0/0 | 0/0 | 744df032be5a | PASS |
| New probes, patched target | 0/0 | 0/0 | 0/0 | a6e970df64dd | PASS |
| Patched verifier | 0/0 | 0/0 | 0/0 | b12626c3eeac | PASS |
| Patched mutation suite | 0/0 | 0/0 | 0/0 | f286c9219b37 | PASS |
| Patched independent_recheck | 0/0 | 0/0 | 0/0 | 6c8cb40d8ae6 | PASS |

The three original Python programs ran directly from the read-only snapshot. Their stdout matched the corresponding archived JSON in all modes. The original shell wrapper changes into its own directory, clears files and rebuilds reports. I ran its unchanged bytes against a manifest-verified working copy under `candidate_repro/`. Its `R4.json` is identical and its regenerated manifest has the same 26 entries in a different order. The two extra paths attempted at line 47 do not exist. The shell itself is a single driver of three modes.

### Float check

The observer checked AST literals, calls, assertions, division and powers, then attached CPython `sys.monitoring` callbacks to the original compiled module and all nested code objects. It inspected return and yield types plus nested proof data at function boundaries. There were **zero observed floats** in both programs. The candidate had 48,106,629 returns and 58,875,622 yields. The independent verifier had 17,336,020 returns and 4,452,731 yields. Candidate arithmetic has no true division or powers. Independent division is path joining or rational arithmetic and exponents are nonnegative integers. Both JSON decoders reject floating tokens before constructing numbers. The traced outputs equal ordinary outputs. This evidence covers verifier arithmetic and data in these runs. It is not an allocation trace of CPython internals or the numerical search program.

## Prior art and novelty audit

Line ranges in this section refer to `PRIOR_ART_HYPERGRAPH_FLAGS.md`. I compared theorem statements, numerical values, attribution and the stated arithmetic methods. I did not rerun external certificates or Lean projects. In particular, a source reporting an exact calculation, a formalization with explicit hypotheses and a numerical SDP output have different evidentiary scope. The private research process described at line 3 cannot be authenticated from this package.

**Lines 5–27 and 132, H02 and H03.** [Jeong, Park, Im, Lee and Yang](https://arxiv.org/pdf/2609.27495) confirm the 1941 tetrahedron problem, the \(5/9\) construction and the Chung–Lu expression \((3+\sqrt{17})/12\) from 1999. Their [first version](https://arxiv.org/abs/2609.27495v1) gives \(<0.557808\), and [version 2](https://arxiv.org/abs/2609.27495v2) gives \(14993367693127837/26880000000000000<0.557789\), order seven, degree stationarity and a Lean proof. [Razborov, pp. 961–962](https://people.cs.uchicago.edu/`razborov/files/turan.pdf) gives the floating computation at order six. [Baber–Talbot, §§2.3–2.4](https://arxiv.org/pdf/1004.3733) describe rational verification and report reproducing 0.561666. [Falgas-Ravry–Vaughan](https://arxiv.org/pdf/1110.1623) give the strict six-decimal bound, and [Baber, §5](https://arxiv.org/pdf/1201.3587) reports 0.5615 using order-six coloured graphs and regularity. H03 is 0.5616656611, so the six-decimal shorthand alone cannot order the underlying fractions. H02 is substantially weaker. Neither improves the documented seven-vertex result.

[Lidický–Volec, Table 2 and §§4.4, 6](https://arxiv.org/pdf/2610.33850) list 0.557522 and 0.286504. Their dual verification program uses MPFI/MPFR interval arithmetic. Calling these merely unverified optimizer floats loses that distinction. I found no exact rational claim for those two decimals. Their 0.55733 is credited to Fujisawa–Kiem–Pokutta–Spiegel in private communication. I verified the attribution only. The ledger's broad line 13 statement about pre-existing exact certificates is too strong, particularly for G06 and I01.

**Lines 29–40 and 133, H04 and H05.** [Frankl–Füredi](https://doi.org/10.1016/0012-365X(84)90058-X) give the 1984 construction. [Razborov](https://people.cs.uchicago.edu/`razborov/files/turan.pdf#page=17) records de Caen's \(1/3\), Matthias's \(10^{-10}\) improvement, Mubayi's \(0.45305\cdot10^{-5}\) improvement on \(1/3\), Markström–Talbot's 0.3291 and the 106-class computation of 0.2978. These early attributions are secondary here. H04 actually exceeds \(1/3\) by \(31/15000000000\). H05 is 0.2977950334. [Baber–Talbot, Theorem 2.2](https://arxiv.org/pdf/1004.3733) give 0.2871 with seven vertices and [Falgas-Ravry–Vaughan, Proposition 16](https://arxiv.org/pdf/1110.1623) give 0.286889. [Glebov–Král’–Volec](https://arxiv.org/pdf/1303.7372) indeed use exact rounding for the different uniform-density threshold \(1/4\).

The ledger misses two preliminary claims of equality at \(2/7\) from [Balogh–Lidický–Pfender–Volec, December 3](https://hexagonmath.org/2612.00285v2) and [Jeong–Park–Yang, December 10](https://hexagonmath.org/2612.01018v1). Both report Lean formalizations and disclose limitations of human review. No conclusion in the independent proof needs these claims.

**Lines 42–59 and 134, H06.** The [Mubayi–Rödl bounds as quoted by Razborov](https://people.cs.uchicago.edu/`razborov/files/turan.pdf#page=17) are \(2\sqrt3-3\) and \(2-\sqrt2\). Maximizing the AAB recursion gives \(a=(3-\sqrt3)/2\). The 835-class calculation gives 0.4683. [Falgas-Ravry–Vaughan, Proposition 16](https://arxiv.org/pdf/1110.1623) give 0.468287. H06 exceeds that last decimal endpoint by **2413/10000000000**. [Lidický–Volec](https://arxiv.org/pdf/2610.33850) report 0.465031 via CSDP. [Kamčev–Letzter–Pokrovskiy](https://arxiv.org/abs/2209.08134) handle sufficiently long cycles with length not divisible by three. [Bodnár–León–Liu–Pikhurko](https://arxiv.org/abs/2506.03223) treat the pair with the tetrahedron and lengths at least seven under the same divisibility exclusion.

[Graham's preprint](https://hexagonmath.org/2611.00770v1) claims the exact five-cycle density and describes compiled Lean computations and AI provenance. [Dvořák–Lidický–Pfender–Volec, Theorem 2 and §5.3](https://arxiv.org/pdf/2612.00820) reprove the ordinary Turán result alongside codegree-squared results. Their 0.46828664 and 0.46533205 are numerical estimates. The eight flag computations enter Lean as hypotheses and are checked separately over the rationals. One uses Graham's certificate. Treating this as a second fully independent, end-to-end Lean certificate would overstate the paper.

**Lines 61–69 and 135, H07.** [Lidický–Mattes–Pfender, Theorems 4–5](https://arxiv.org/pdf/2409.14257) and [Bodnár–León–Liu–Pikhurko](https://arxiv.org/pdf/2412.21011) give \(1/4\) for the five-cycle minus an edge and extend it to lengths at least five not divisible by three. The latter give a rationalization procedure and a verifier and cite the earlier sufficiently-long case of Balogh–Luo. The iterated triple is correct. H07 is weaker.

**Lines 71–80, H01 and the out-of-scope Fano comparison.** [Baber–Talbot, Theorems 10–11](https://arxiv.org/pdf/1110.4287) distinguish Bollobás's cancellative family from Frankl–Füredi's 1983 single-\(F_5\) theorem for \(n\ge3000\). [Balogh–Clemen–Lidický, §§3.7–3.8](https://arxiv.org/pdf/2108.10406) give the same historical comparison. I located no earlier matching order-six certificate in the sources examined. This is not evidence of priority. For Fano, [Bellmann–Reiher](https://arxiv.org/pdf/1804.07673) trace \(3/4\) to de Caen–Füredi, the large-order results to Füredi–Simonovits and Keevash–Sudakov, and resolve the remaining cases including the additional extremal graph at seven. No Fano certificate is present. In this direct scheme one needs order at least seven. There are \(7!/168=30\) labelled Fano planes, since an automorphism is an invertible linear map on three binary coordinates with \(7\cdot6\cdot4\) basis choices. The union bound leaves at least \((1-30/128)2^{35}/7!>5{,}000{,}000\) unlabelled classes. The resource estimate is plausible. “Essentially all” is imprecise.

**Lines 82–101, G05 and G06.** [Nieß](https://arxiv.org/pdf/1207.4714) records Giraud's \(1/46\) and proves \(204603019/7112448000\). [Sperfeld](https://arxiv.org/pdf/1106.1030) exceeds \(1/35\). [Even-Zohar–Linial](https://arxiv.org/pdf/1312.1205) credit Vaughan's 0.0294343. [Grzesik–Lee–Lidický–Volec, §5](https://arxiv.org/pdf/2012.02057) report \(1/33.77\) from nine-vertex subgraph densities. G05 is below Nieß. G06 exceeds Nieß and remains below Vaughan and the nine-vertex result. I did not establish exact rational certification of the latter two lower bounds from these texts.

[Even-Zohar–Linial, pp. 3–4](https://arxiv.org/pdf/1312.1205) support the product conventions, \(3769/124416\) for the unperturbed core and their own \(1411/46592\), about 0.03028417. [Parczyk–Pokutta–Spiegel–Szabó](https://arxiv.org/pdf/2206.04036v3) give the historical 1989 comparison \(<0.030304\), a different 1997 figure \(<0.030291\), and their 768-vertex Cayley construction \(4551721/150994944\). The 1989 comparison alone does not give \(1/33.0135\). The latter reciprocal differs from both \(1/33\) and the unperturbed core. **The “current best” attribution is outdated even within the cited paper.** Its end note reports McKay's \(10486266368/768^4\), strictly smaller. A [later bounds index](https://leapsinbounds.org/constants/ramsey-multiplicity-4/) records further 2026 improvements near 0.03013883, which I have not independently certified.

**Lines 103–108, G01–G04.** The [classical graph theorems](https://cs.bme.hu/fcs/graphtheory.pdf#page=49) give the stated 1907 and 1941 densities. [Goodman's triangle result](https://doi.org/10.1080/00029890.1959.11989408) yields \(1/4\). [Grzesik](https://arxiv.org/pdf/1102.0962) and [Hatami–Hladký–Král’–Norine–Razborov](https://arxiv.org/pdf/1102.1634) use five-vertex inequalities giving \(24/625\). The [2026 Lean paper](https://arxiv.org/abs/2607.23500) reports the asymptotic pentagon formalization. These are classical controls.

**Lines 110–126, H08, I01 and I02.** The [2013 Falgas-Ravry–Vaughan paper](https://arxiv.org/pdf/1110.1623) supports both lists at lines 114–115. In particular the joint bans with and without the tight cycle give \(12/49\) and \(5/18\). The two \(J\) pairs and the induced-minus restriction with \(F_{3,2}\) give \(3/8\). The five-set condition is *exactly* eight edges and the joint result is \(3/4\). The six numerical comparisons, including \(0.251073\) and \(0.479371\), agree with the paper. Its Theorem 3 credits Füredi–Pikhurko–Simonovits for \(4/9\) for \(F_{3,2}\) alone. H08 uses both non-induced bans. Its order-six bound is even slightly above \(8/27\). The cited equality is prior work. I could not establish a necessary larger flag order from this citation.

The [2012 paper, Theorems 3 and 18 and Propositions 4, 5, 7 and 19](https://arxiv.org/pdf/1201.4326) supports \(3/4\) for exactly two triples, the \(16/27\) lower bound and strict 0.651912 upper bound for I01, and equality at \(16/27\) for I02. The intervals at lines 122–124 and the \(24/43\) conjecture agree. The remark near 0.65 is heuristic. I01 at 0.6519117004 recovers the displayed benchmark. A rounded strict inequality alone cannot establish which exact fraction is better. I find no basis to claim a new extremal result or priority for an exact representation.

## Reproduction and patch use

From the audit directory, run `python3 -I -B independent_audit_hypergraph_flags.py` and `python3 -I -B adversarial_probe_hypergraph_flags.py`. Repeat with `-I -O -B` and `-I -B -W error`. The verifier accepts a certificate directory. The probe accepts a verifier path and a certificate directory. Both write JSON to stdout. Probe exit 0 means the experiment completed. Inspect the three separate outcome counts. For the comparison, retain the proof's unmodified output at `runs/independent.IB.out` and run `python3 -I -B trace_audit.py independent` and `python3 -I -B trace_audit.py candidate`. The trace requires CPython with `sys.monitoring`.

Apply `candidate_hardening.patch` with `patch -p1` in a writable copy of the snapshot only. It includes regenerated reports and manifest, so `sha256sum -c SHA256SUMS` can be run immediately. The patched `bash run_r4.sh` rebuilds all three reports. Statement hashes are an explicit review boundary for this release. Custom explicit inputs are still supported and identified separately. The checks do not establish the identity of a publisher, provide general resource limits, or adjudicate priority for future submissions.

The revised driver completed with exit 0 and no stderr. Its mutation suite rejected 259/259. I applied the unified diff without fuzz to a second fresh copy and checked every file against the tested release and its manifest. Six certificate descriptions changed. The only changed JSON fields in the certificates are notes and one title. The patch is large because each certificate occupies a single line.

## Appendix — individual CLI challenges

The ID column identifies the seed certificate. Caught means an explicit rejection. Escape means a PASS response. Crash means a nonzero exit with an unhandled error. All rows are stable across the three modes. The separate empty-directory control above is outside this denominator.

| No. | ID | Change | Original | Patched |
|---:|---|---|---|---|
| 1 | G03 | escaped duplicate denominator | caught | caught |
| 2 | G03 | duplicate claim inside claims | caught | caught |
| 3 | G03 | escaped duplicate nested flag type | caught | caught |
| 4 | G03 | duplicate description | caught | caught |
| 5 | G03 | nested negative infinity | caught | caught |
| 6 | G03 | subnormal exponent in Q | caught | caught |
| 7 | G03 | exponent all zero in vertex | caught | caught |
| 8 | G03 | negative zero decimal weight | caught | caught |
| 9 | G03 | integer string in type | caught | caught |
| 10 | G03 | NUL after property | caught | caught |
| 11 | G03 | invalid surrogate UTF8 | caught | caught |
| 12 | G03 | nested array limit | caught | caught |
| 13 | G03 | two concatenated texts | caught | caught |
| 14 | G03 | newline after fraction | escape | caught |
| 15 | G03 | newline after integer | escape | caught |
| 16 | G03 | negative zero with LF | escape | caught |
| 17 | G03 | newline in construction weight | escape | caught |
| 18 | G03 | newline in claimed value | escape | caught |
| 19 | G03 | newline in identifier | escape | caught |
| 20 | G03 | unpaired low surrogate | escape | caught |
| 21 | G03 | unpaired high surrogate | escape | caught |
| 22 | G03 | fraction CRLF | caught | caught |
| 23 | G03 | space-like slash | caught | caught |
| 24 | G03 | unicode fraction digits | caught | caught |
| 25 | G03 | leading denominator zero | caught | caught |
| 26 | G03 | denominator with sign | caught | caught |
| 27 | G03 | rational as array | caught | caught |
| 28 | G03 | division by zero | caught | caught |
| 29 | G03 | denominator one | caught | caught |
| 30 | G03 | embedded zero byte | caught | caught |
| 31 | G03 | negated denominator | caught | caught |
| 32 | G03 | zero rational at min | caught | caught |
| 33 | G03 | oversize decimal integer string | crash | caught |
| 34 | G03 | bool type cardinality | caught | caught |
| 35 | G03 | bool as flag point | caught | caught |
| 36 | G03 | bool as target vertex | caught | caught |
| 37 | G03 | bool as diagonal part | caught | caught |
| 38 | G03 | bool as recursive part | caught | caught |
| 39 | G03 | bool as Q denominator | caught | caught |
| 40 | G03 | true weight | caught | caught |
| 41 | G03 | null rank | caught | caught |
| 42 | G03 | structured rank | caught | caught |
| 43 | G03 | array digest | caught | caught |
| 44 | G03 | flag dict | caught | caught |
| 45 | G03 | hidden type uniformity | caught | caught |
| 46 | G03 | dual triangle | caught | caught |
| 47 | G03 | square nonsymmetric rows | caught | caught |
| 48 | G03 | extra upper column | caught | caught |
| 49 | G03 | empty row underflow | caught | caught |
| 50 | G03 | fractional Q in list | caught | caught |
| 51 | G03 | root as string | caught | caught |
| 52 | G03 | untrusted model whitelist | caught | caught |
| 53 | G03 | recursion and clique | caught | caught |
| 54 | G03 | repeated part edge | caught | caught |
| 55 | G03 | noninteger part count | caught | caught |
| 56 | G03 | weights as object | caught | caught |
| 57 | G03 | substitute false sharpness field | caught | caught |
| 58 | G03 | hidden extra objective graph key | caught | caught |
| 59 | G01 | boolean zero type | caught | caught |
| 60 | G01 | boolean forbidden point | caught | caught |
| 61 | H02 | false as tight count | caught | caught |
| 62 | H04 | recursive duplicate | caught | caught |
| 63 | H04 | iteration clash | caught | caught |
| 64 | H04 | weight as nested list | caught | caught |
| 65 | H02 | illegal repeated vertex triple | caught | caught |
| 66 | G01 | wrong fixed edge under relabelling | caught | caught |
| 67 | G04 | nonminimal tail representative | caught | caught |
| 68 | G02 | type isomorphic root permutation | caught | caught |
| 69 | G01 | two fixed labels identified | caught | caught |
| 70 | H02 | drop forbidden vertex | caught | caught |
| 71 | G04 | twisted induced weight | caught | caught |
| 72 | G01 | one-bit density perturbation | caught | caught |
| 73 | G01 | forbidden triangle via loop | caught | caught |
| 74 | G01 | clique hidden in recursive fiber | caught | caught |
| 75 | G03 | first zero pivot coupling | caught | caught |
| 76 | G03 | both diagonals vanish | caught | caught |
| 77 | G03 | negative determinant unit | caught | caught |
| 78 | G03 | negative last Schur pivot | caught | caught |
| 79 | G01 | Schur zero row with later coupling | caught | caught |
| 80 | G01 | two null diagonals after elimination | caught | caught |
| 81 | G03 | skip empty target | caught | caught |
| 82 | G03 | double count triangle | caught | caught |
| 83 | G03 | invent N1 priority | escape | caught |
| 84 | G03 | invent provisional priority | escape | caught |
| 85 | G03 | false theorem title | escape | caught |
| 86 | G03 | false sharpness note | escape | caught |
| 87 | G03 | description claims complete graph | escape | caught |
| 88 | G03 | ID collision with Ramsey | escape | caught |
| 89 | G03 | double unannounced objective and bound | escape | caught |
| 90 | G01 | Mantel data attributed to Turan | escape | caught |
