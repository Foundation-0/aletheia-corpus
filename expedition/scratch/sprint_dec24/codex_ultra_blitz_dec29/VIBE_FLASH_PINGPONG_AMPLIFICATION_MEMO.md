# VIBE-FLASH Ping-Pong Amplification Memo — Wave-2 Doors 69–75 + CLOUD-U16

**Critic: `vibe mistral-5-0-flash` · Date: 2026-12-29 · Scope: 8 completed reports, adversarial gap analysis + Round-2 strike specs**

All numbers below are read directly from the cited report files. Root: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`.

---

## DOOR 69 — Subspace & Covering Codes, Wave 2

**Source:** `door69_subspace_covering_wave2/DOOR69_SUBSPACE_COVERING_WAVE2_REPORT.md`

**1. Verified exact frontier.**
- 48 direct subspace N1 + 156 Johnson consequences + 3 covering N1. All four Door-60 endpoints improved again: A₃(10,6;4) ≤ 558,370 (−361 vs Door 60), A₄(10,6;4) ≤ 17,108,359 (−1,900), A₅(10,6;4) ≤ 246,497,039 (−6,689), K₂(27,2) ≥ 380,750 (+77).
- Two infinite families: (a) A_q(10,6;4) ≤ U − 2q⁴(q−1) + 1 for **every** prime power q ≥ 3, U = q¹²+q⁹+q⁸+q⁶+q⁵+q⁴+1; (b) A_q(3k−2, 2k−2; k) point-section bound for all q ≥ 2, k ≥ 4, with bivariate certificate in (q−2, z−1), z = q^(k−4).
- Covering: K₄(8,1) ≥ 2,737 (+6), K₄(10,1) ≥ 35,031 (+78) via 19 Krawtchouk rows + 5 local-slack products + noncenter aggregation row.

**2. Barriers that stopped the solver.**
- Regular uncovered-line argument requires (k−1) | (n−1); **fails at n = 2k+2 for k > 4**. No strict (12,8;5) cut found.
- OBSTRUCTION is only at the scalar-relaxation level: "This leaves realizability open" — the 440 primal/dual plane checks pass but no code-level exclusion.
- Covering construction sweep: 114 cells verified, 59 ties, **zero strict upper-bound improvements**; a 72-word trial at K₃(6,1) missed two vectors (73 works; 72 not excluded).
- **Zero ternary covering N1.** K₃(13,1) = 59,049 only reproduced.
- Lean file is `uncompiled_source` (only `import Init`, no toolchain run).

**3. Low-hanging amplifications.**
- The k=3 hyperplane exclusion family (n ≡ 5 mod 6, n ≥ 11) is proved but only finitely tested — extend the conditional method (1,857 max-variance + 1,593 cubic + 1,030 pair exclusions already banked) to remaining k=3 lengths 8–14 and k=4 lengths 10–16 that "retain their comparison ceilings."
- (14,10;6) improved at only **8 of 10 fields** — two fields left on the table.
- Covering upper-bound side is the weakest flank (0 strict improvements): syndrome-orbit local search at K₃(6,1) = 72 is one word away.

**4. Cross-door transfers.**
- **CLOUD-U16 → Door 69 (highest-value transfer, see Strike 1):** U16's mod-3 Hamming-weight residue constraints (line bound N_r ≤ 2M/3; 3-dim bound N_r ≤ 4M/9, N_* ≤ 7M/9) are exactly the kind of extra rows Door 69's covering duals lack. Door 69's ternary covering cells got **zero** N1 — prime target for residue-tightened Krawtchouk duals.
- Door 73's exact rational Farkas/dual-interval machinery (`dual_affine`, `weak_duality`, `dual_interval`) is the same proof technology as Door 69's integer dual verifier — shared certificate tooling.

---

## DOOR 70 — Spherical t-Designs & Algebraic SICs, Wave 2

**Source:** `door70_spherical_tdesigns_wave2/DOOR70_SPHERICAL_TDESIGNS_WAVE2_REPORT.md`

**1. Verified exact frontier.**
- 51 strict N1 reductions: 41 on S², 7 on S³, 3 on S⁴ (+5 inherited S³ comparisons counted separately). SIC identities verified in dimensions 39, 52, 67, 103, 199 (all N0).
- **All seven odd strengths reach N = t(t+1)/2 exactly** — the invariant-theory floor. Even strengths: largest saving 14 (at t = 144, 154, 174); most even rows save only 2.
- S³ gains are large: t=47 saves 240 (11,760 → 11,520), t=31 saves 96, all via Gräf quaternion lifts. S⁴: t=13 saves 20 (916 → 896).
- OBSTRUCTION (two): (a) full-rank invariant moment systems on free orbits need ≥ t(t+1)/2 nodes for all strengths 49–180 (cyclic, dihedral, polyhedral + T_h/O_h/I_h); (b) Legendre kernel bound excludes N ≤ t(t+1)/2 + 3 for order-m ≥ 8 rotations with inversion or D_m, strengths 14–181 (needs ≥ 68 squared heights at t=43, 1,125 at t=180).

**2. Barriers.**
- Obstruction (a) "leaves singular solutions and exceptional orbits open" — the gap between t(t+1)/2 and certified N at even strengths is not closed.
- Inversion doubling "is less effective here" — orbit structure saturates for the screened groups.
- 397/397 mutations rejected; Lean 4.37.1 compiled clean (58-theorem index) — this door is the most formally complete of the eight.

**3. Low-hanging amplifications.**
- Even strengths with saving exactly 2 (t = 24, 34, 51, 55, 59, 63, 71, 75, 79, 96, 102, 106, 108, 112, 118, 120, 130, 138, 148, 150, 160, 168, 178, 180) — roughly two dozen rows sitting one orbit-merge away from a bigger cut.
- Icosahedral rotations alone supply 26 improvements; the I-orbit family at t = 182–200 is unsearched (table stops at 180).
- S³ Gräf-lift gains (24–240 per row) dwarf S² gains (2–14) — S³ strengths 49+ and S⁵ are unexplored.

**4. Cross-door transfers.**
- **Door 75 → Door 70 (Strike 3):** the corrected Kharaghani aggregate-amicability criterion (D = 0 necessary *and sufficient*) yields new orthogonal designs; orthogonal designs and weighing matrices W(n,k) feed quaternion-lift constructions of S³ designs and ETFs.
- **Door 74 → Door 70:** PSL(2,q), A₇, S₆ group actions with certified transitivity supply new symmetry groups for orbit-based design search beyond the screened D5/C3i/C5i/I/O/T families — directly attacks the "exceptional orbits left open" barrier.

---

## DOOR 71 — Fault-Tolerant qLDPC Circuits

**Source:** `door71_fault_tolerant_qldpc_circuits/DOOR71_FAULT_TOLERANT_QLDPC_REPORT.md`

**1. Verified exact frontier.**
- 15 CSS memories, all with certified minimum CNOT depth; 32 circuit-sector distances with matching lower bounds + explicit witnesses; 179,303 elementary events bound.
- Headline: **[144,18,10] encodes 18 logical in 6 CNOT layers, exact circuit distance 8** (vs Gross [144,12,12]: 12 logical, 7 layers, distance 10) — +50% capacity, 16 fewer ancillas, 96 fewer gates. Strongest distance: **[132,2,14] distance 12 in 5 CNOT layers**, thickness exactly 2.
- Benchmark (131,072 shots/cell, preregistered): at p=0.005 the 132-qubit code wins both measures (7.629 ppm block vs Gross 808.7); the 144-qubit candidate loses at high noise despite capacity gain.

**2. Barriers.**
- Three open intervals: 144-qubit best 6-tick distance ∈ **[8,9]** (560 weight-10 logical supports/sector; hook formula UNSAT); 132-qubit 5-tick ∈ **[12,13]** (1,144 weight-14 supports); full distance at 6 ticks open.
- Thickness unresolved ∈ [2,3] at 150, 63, 118, 136 qubits (12 others certified exactly 2). Every graph violates the bipartite one-layer bound E ≤ 2V−4.
- "Global distance optimization across all minimum-depth orders remains open"; "No selected circuit preserves its full data distance."
- Quotient argument excludes only bilayers preserving the full order-15 translation.

**3. Low-hanging amplifications.**
- Closing [8,9] → 9 and [12,13] → 13 are single-integer gains with fully specified obstruction machinery already built (DEPTH.md, OBSTRUCTION.md, OBSTRUCTION132.md).
- Four thickness-[2,3] codes: one better rotation system each flips them to certified 2.

**4. Cross-door transfers.**
- **Door 74 → Door 71 (Strike 2):** Door 74's verified high-girth Cayley graphs (AGL(2,3) order 432 girth 3; PSL(2,31)×C₃ order 44,640 girth 5; A₇×C₅ order 12,600 girth 5; undirected witnesses girth 4–7) plus exact Sturm-chain spectral certificates (λ₂ intervals, e.g. cage λ₂ ∈ (6.69760281, 6.69760282)) are ready-made Tanner-graph candidates and expansion lower bounds for bilayer qLDPC construction.
- **Door 72 → Door 71:** the CSE addition-circuit optimizer (graph reversal costs g+m−n; shared signed-pair synthesis) applies to CNOT schedule synthesis — Door 71's `synthesize.py` assigns one time per incidence under matching constraints, the same linear-circuit problem.

---

## DOOR 72 — FMM Oblique Records

**Source:** `door72_fmm_oblique_records/DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md`

**1. Verified exact frontier.**
- 20 strict improvements at fixed multiplication count: 14 ternary (ZT) + 4 rational (Q) support reductions + 2 addition-circuit shortenings (2×6×8: 307→**305**; 3×8×8: 487→**486**).
- Flagship: 9×11×11 oblique length 702 — 18 paired elementary shears remove 9,207 nonzeros (39,287 → **30,080**), circuit additions 9,710 → **8,219**. ZT support savings sum to 1,144 naive additions across the 14 formats; biggest single cut 6×6×6: 2,215 → 1,860 nonzeros (1,873 → 1,518 additions).
- 35 complex-rank intervals, nine with gap 0 (2×2×2 through 2×3×6 all exact). Exponent checks: oblique 702 gives ω ∈ [2.8116, 2.8117]; best one-block 3×3×6 length 40 gives [2.7742, 2.7743].

**2. Barriers.**
- "No lower multiplication rank or improved asymptotic exponent was found." Global circuit optimality open. 4×4×4 complex interval [36,48] gap 12; 6×6×6 gap 74.
- Oblique table: of 10 rows overlapping Perminov, **two were subsequently surpassed there** (9×11×15: 949→948; 12×13×13: 1,270→1,265) — only 9×11×11 used for strict comparison.
- Structured 4×4 block lift: 49-term restriction led to 40-term lift, *above* standard length 38 — structured track underperforms.

**3. Low-hanging amplifications.**
- The reversal identity (live linear graph, n inputs, m outputs, g gates → reversal costs g+m−n) was applied to only two formats; the full **196-file inventory** with all three linear circuits is banked and unswept systematically.
- Shear-based sparsification at constant length succeeded at 9×11×11 — apply to the two re-surpassed oblique rows (948, 1,265 targets).
- 2×2×3 example improved seed 54→52 nonzeros vs public minimum 48 — gap of 4 in the smallest format.

**4. Cross-door transfers.**
- **Door 72 → Door 71:** CSE circuit synthesis shrinks CNOT encoder/decoder linear layers (Strike 5 component).
- **Door 72 → Door 73:** addition-chain optimization evaluates Door 73's degree-156 cosine certificates (sum of two squared moduli) with fewer multiplications — certificate *verification* cost drops.
- Door 72's exact Hensel sign-lifting (mod 4 first step + parity/cardinality constraints) is portable to Door 75's sign-constraint search.

---

## DOOR 73 — Explicit Zeta / L-Function Polynomials

**Source:** `door73_explicit_zeta_lfunc_polys/DOOR73_EXPLICIT_ZETA_LFUNC_REPORT.md`

**1. Verified exact frontier.**
- **W_* ∈ [34.488120000, 34.488145977)** — upper witness degree 156 (sum of two squared moduli, integer weights); lower bound holds over **all degrees** via 10 adjacent intervals on 1 ≤ a₁/a₀ ≤ 2 plus convolution with nonnegative kernels of degree ≤ 540 killing every higher moment. Gap < 10⁻⁶.
- Beats Mossinghoff–Trudgian (34.468305 < W_* < 34.4889920009) and Kim's degree-126 preprint (W < 34.488157). inf V = 6+4√2 exactly (first-harmonic cap a₁/a₀ ≤ 2cos(π/(d+2))).
- Vinogradov–Korobov asymptotic: degree-60 witness gives **48.158308** (beats 48.1588 at degree 46, B=4.45); strictly between 48.158307610 and 48.158307611. Dedekind leading pair N1: degree 60 gives (12.211082857, 9.541694995) vs Das et al. (12.21124, 9.54177).
- One-sided majorants: semicircle optimum exactly 1/(2⌊N/2⌋+2) with rational excess < 2⁻¹⁹⁰; Poisson kernel r=1/2 exact errors 2/(2^(N+1)∓1); cyclic large sieve below 125.936 vs Montgomery–Vaughan 127.
- Prime sieve audited for all integers 1 ≤ x ≤ 10⁸: π(10⁸) = 5,761,455, M(10⁸) = 1,928; largest gap 220 after 47,326,693 (N0).

**2. Barriers.**
- Sub-10⁻⁶ W_* gap persists at degree 156; classical all-height constant unchanged (5.558691; Bellotti et al. 4.896 N0); **no computed onset** for the VK asymptotic method.
- Dirichlet order-h discounted objective searched only orders 2, 3, 4, 6.
- RH zero-counting (Carneiro–Chandee–Milinovich leading 1/4) unchanged — periodic witnesses lack line decay.

**3. Low-hanging amplifications.**
- Degree cap 156 → 200/256: the cap table shows monotone convergence (34.492475 → 34.488146 across caps 20→156); each doubling historically buys ~2×10⁻⁶.
- Dirichlet orders 5, 7, 8, 12 unsearched; order-6 upper endpoint 34.486808967 already below the zeta W_* — the discounted objective is productive.
- Dedekind separate extrema (12.205876377, 9.532289106) beat the joint degree-60 pair — a joint witness at those separate optima is unsearched.

**4. Cross-door transfers.**
- Door 72's addition-circuit optimizer → cheaper evaluation of degree-156+ certificates (above).
- Door 73's dual-interval + kernel-convolution all-degree proof pattern ("no extrapolation needed") is a template for Door 69's infinite-family certificates and U16's LP bounds — all three are exact rational dual-feasibility arguments.

---

## DOOR 74 — Degree/Diameter & Cages, Wave 2

**Source:** `door74_degree_diameter_cages_wave2/DOOR74_DEGREE_DIAMETER_CAGES_WAVE2_REPORT.md`

**1. Verified exact frontier.**
- 25 N1 rows / 21 distinct witnesses. Directed gains: **AGL(2,3) order 432 at (d,D)=(3,6), +72** over 360; **PSL(2,31)×C₃ order 44,640 at (4,9), +2,136** over 42,504; A₇×C₅ order 12,600 at (3,10), +420; S₆×C₂ order 1,440 at (4,6), +62. All four generating sets published in-report.
- Undirected Cayley N1: orders 648 (d5,D5), 1,518 (6,5), 300 (9,3), 1,640 (9,4), 420 (10,3), 2,485 (10,4), 506 (11,3), 657 (12,3), 756 (13,3), 1,053 (14,3) — diameter-3 orders from metacyclic families C_b ⋊ C_m with triples (b,m,r) = (6,70,9), (22,23,5), (9,73,8), (6,126,65).
- **Cage: n(20,7) ≤ 14,204**, −28 vs House of Graphs 14,232; from W(19) minus 40 coordinate points + 144 grid lines in four crosses + 92 further deleted cells (up from 64 published). Diameter 6, girth 7, λ₂ ∈ (6.69760281, 6.69760282), bisection ≥ 47,237 edges. 2,411,860,424 ordered pairs BFS-checked.

**2. Barriers.**
- The 14,204-vertex cage has **different distance distributions** (vertices 0 and 200 have 6,392 vs 6,581 vertices at distance 4) — transitive witness provably impossible; qualifies only for unrestricted comparison.
- "Six directed orders already appear in a separate public list, so the search falls short of ten directed gains."
- OBSTRUCTIONs are family-restricted: two-cross inversion on W(11) bounded at 37 deletions (order ≥ 2,823); 3,279,855 one/two-vertex deletions fail on 29 graph6 entries; voltage audit excludes only abelian/generalized-dihedral covers of K₄ for 9 cubic cells (64,806,721 orbit reps enumerated).
- Grid audit sampled 488,933 split-extension trials across 358 cells — sampling, not exhaustion.

**3. Low-hanging amplifications.**
- Cage deletion count 92 vs published 64 — the −28 gain came from raising deletions; 93+ is the immediate next strike. Also (19,7) table value 12,920 and (20,7) neighbors.
- Directed cells where N1 order **equals** comparison (660 at (2,10), 2,184 at (3,8), 6,072 at (3,9)) are one increment from strict gain.
- Metacyclic triple search (b,m,r) produced five diameter-3 records — the parameter space is far from exhausted (only 4 triples listed).

**4. Cross-door transfers.**
- **Door 74 → Door 71 (Strike 2):** girth-5/7 Cayley graphs + exact spectral certificates as qLDPC Tanner graphs (above).
- **Door 74 → Door 70:** certified-transitive group actions (PSL(2,23) coset recovery of order 1,518 independently reproduced) as design symmetry groups (above).
- Door 74's double-coset machinery (33,680,702 directed + 101,387,108 inverse-closed sets scored) is reusable for Door 75's group-developed weighing matrices.

---

## DOOR 75 — Weighing / Butson / Legendre, Wave 2

**Source:** `door75_weighing_butson_legendre_wave2/DOOR75_WEIGHING_BUTSON_LEGENDRE_WAVE2_REPORT.md`

**1. Verified exact frontier.**
- 158 verified weighing matrices; **11 N1** (target was 15 — missed): order 180 weights {167, 173, 175, 177}; order 184 weights {155, 157, 165, 171, 173, 175, 179}. Full weight coverage achieved at orders **180, 184, 216, 232, 248**.
- **Mathematical correction (the door's deepest result):** the Kharaghani eight-block array requires **aggregate amicability D = Σ(A_{2r−1}A_{2r}ᵀ − A_{2r}A_{2r−1}ᵀ) = 0** — necessary *and sufficient*; commutation + complementary periodic autocorrelation alone are insufficient (explicit counterexample: order-3 identity + cyclic P gives off-diagonal block P − Pᵀ). The nonsymmetric trick U(1)=V(−1)=0, U(−1)=V(1)=±1 yields the four dense weights 171/173/175/179 at order 184 beyond the stated symmetric obstruction.
- Butson: p-adic valuation exclusions at (51,9), (55,6), (55,12) via Frobenius-power conjugation (reduced cyclotomic ring has no nonzero nilpotents ⇒ even p-adic valuation of norm); cocyclic exclusions; projective monomial automorphism groups at (15,12),(17,12) restricted to order 2^a3^b. Disputed zero at (45,5) flagged.
- Legendre pairs: residual lengths {115, 145, 159, 161, 169, 175, 177, 185, 187}; 232,501,244 lift proposals, no solution; multiplier obstructions (order 11 at 115, order 7 at 145) hold only within symmetry classes.

**2. Barriers.**
- Order 188: 92 initial gaps, 46 archived, **39 remaining** — largest open block. Orders 164 (6 remaining), 172 (1), 188 (39); 46 residual candidates total at 164–200.
- Legendre: "None excludes an unrestricted pair." Butson symmetry conclusions "leave unrestricted existence undecided."
- 87 archived parameters beyond order 200 are **unrated** (no complete public comparison located).

**3. Low-hanging amplifications.**
- Port the U/V nonsymmetric trick from order 184 to order 188's 39 remaining weights and order 164's 6 — same eight-block machinery, fresh parameter block.
- Settle the disputed Butson zero at (45,5) — a single cell with explicit dispute status.
- Padding argument already gives 50 cyclic arrays at 164/172/188; block orders 41, 43, 47 prime, 45 odd — common-signed-multiplier obstructions proved only for weight 4m−5 and 4m−4 classes.

**4. Cross-door transfers.**
- **Door 75 → Door 70 (Strike 3):** corrected amicable Kharaghani arrays → orthogonal designs → S³ quaternion-lift designs and ETFs (above).
- **Door 75 → Door 66 lineage / max-det:** new W(180,k) and W(184,k) at previously missing weights feed Hadamard max-det and conference-matrix bounds (door66_maxdet_legendre_labs is the natural recipient).
- Door 75's meet-in-the-middle pair-correlation join + mod-4 linear sign constraints transfer to Door 69's covering construction search (which found 0 strict upper improvements).

---

## CLOUD-U16 — Ternary Linear Code Bounds via Mod-3 Weight Residues

**Source:** `cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`

**1. Verified exact frontier.**
- **7 N1 candidate upper bounds**, all dimension 8–9, all via integer Farkas certificates strengthened by Hamming-weight-mod-3 constraints: d₃(192,8) ≤ **123**, d₃(193,8) ≤ **124**, d₃(232,8) ≤ **150**, d₃(233,8) ≤ **151**, d₃(241,8) ≤ **156**, d₃(242,8) ≤ **157**, d₃(241,9) ≤ **154** (each −1 vs Grassl/MinT).
- Two new mathematical lemmas: **Line bound** N_r ≤ 2M/3 (cosets of ⟨v⟩, quadratic in t ∈ F₃ has ≤ 2 solutions); **3-dimensional bound** N_r ≤ 4M/9, N_* ≤ 7M/9 (orthogonal basis v,w,z of nondegenerate 3-space; coset residue counts are a permutation of (6,9,12) out of 27).
- **Proven necessity of the new constraints:** explicit fractional feasible solutions of the *ordinary* Delsarte LP for all seven exclusions (mass on weights d, w, w+1 in exact integer ratios) — ordinary LP provably cannot reach these bounds. 646 exact dual inequalities + 1,581 ordinary Delsarte inequalities verified; worked example [193,8,125]₃: f(x) = 27(126−x)(139−x)(140−x), contradiction margin exactly 561,816.
- R4 3/3 PASS, 25/25 corruptions rejected, Lean 4.33.0 PASS with 0 sorry/0 axioms.

**2. Barriers.**
- Only the **first three** MacWilliams inequalities (K₁, K₂, K₃) used — K₄+ moments untouched.
- Dependency chain: each 3-dim-bound exclusion requires a certified longer-code exclusion ([192,8,124] needs [193,8,125], etc.) — no circularity, but the chain caps how far bounds can be pushed.
- **None of the seven closes its lower–upper gap.**
- Lean **4.37.1 compilation unverified** (requested compiler unavailable; 4.33.0 was used).
- Novelty provisional: "An unpublished result or an unindexed recent publication remains possible."

**3. Low-hanging amplifications.**
- Add K₄, K₅ moment rows to the Farkas system — the dual vectors y = (a,b,c₂,e,p,q) have zero slack structure suggesting higher moments bind.
- Generalize the coset-counting lemma from dim 3 (counts (6,9,12)/27) to dim 4, 5 — finer fractions (denominators 81, 243) tighten B, D further.
- All seven targets sit at k ∈ {8,9}, n ∈ [192,242] — the neighboring (n,k) grid is unswept with this method.
- Extend mod-q residue constraints to q = 4, 5 (wt(c) ≡ Q(c) mod q generalizes; q=4 needs care since nonzero squares are not all 1).

**4. Cross-door transfers.**
- **U16 → Door 69 (Strike 1):** the residue-row Farkas tightening ports directly into Door 69's covering-code Krawtchouk duals — Door 69 banked 153 lower duals for binary lengths 14–38 and ternary/quaternary lengths 6–18 but found **zero ternary N1**; residue constraints are the missing row type. Same for q-ary subspace-code LP bounds.
- U16 → Door 75: Legendre-pair correlation targets are aggregate-correlation LPs; mod-3 residue rows apply to ternary weighing matrices.

---

# TOP 5 ROUND-2 PING-PONG STRIKES (surgical specs)

## STRIKE 1 — U16 residue rows → Door 69 ternary covering duals (Highest EV)
```
TARGET:    New N1 lower bounds for ternary covering codes K_3(n,R), n in 6..18, R in 1..3
           (Door 69 banked 153 duals here but scored ZERO ternary N1; K_3(13,1)=59,049 only reproduced)
METHOD:    Augment Door 69's covering LP dual (19 Krawtchouk rows + 5 local-slack products
           + noncenter aggregation row, search/cover_lower.md:15-112) with U16's mod-3
           residue rows: line bound N_r <= 2M/3 and 3-dim bound N_r <= 4M/9, N_* <= 7M/9
           (CLOUD_U16_REPORT.md sec 3.2), applied to the covering LP's weight variables.
BARRIER:   Door 69's ternary duals use only unrestricted Krawtchouk rows; U16 proved
           ordinary Delsarte LP is strictly weaker (explicit fractional witnesses, sec 5).
PRIOR ART: Keri ternary tables (old.sztaki.hu/~keri/codes/3_tables.pdf); Gijswijt-Polak
           Tables 1-3,5,7,8 (arXiv 2504.01932); Door 69 results/covering_all_table.csv.
KILL GATE: Exact rational Farkas certificate y >= 0, A^T y >= 0, c^T y < 0 with all-integer
           arithmetic, independently replayed (verify_cover.py pattern); mutation-tested
           (Door 69 standard: 51,518 mutations rejected). Reject if only N0/weaker.
EV NOTE:   One new row type unlocks an entire zero-yield table; cost is one LP re-solve
           per cell with rows already derived and Lean-indexed in CloudU16.lean.
```

## STRIKE 2 — Door 74 girth/spectral witnesses → Door 71 bilayer qLDPC Tanner graphs
```
TARGET:    Beat [144,18,10] circuit distance 8 in 6 CNOT layers, OR close the 132-qubit
           5-tick interval [12,13] to 13, OR flip any of thickness-[2,3] codes
           (150, 63, 118, 136 qubits) to certified thickness 2.
METHOD:    Build bilayer Tanner graphs from Door 74's verified Cayley witnesses:
           AGL(2,3) order 432 (d3,D6), PSL(2,31)xC_3 order 44,640 (d4,D9, girth 5),
           A_7 x C_5 order 12,600 (d3,D10, girth 5); use Door 74's exact Sturm-chain
           lambda_2 certificates as expansion priors for distance lower bounds.
BARRIER:   Door 71's obstruction proofs (OBSTRUCTION.md: 560 weight-10 supports;
           OBSTRUCTION132.md: 1,144 weight-14 supports) are graph-specific; new graphs
           need fresh hook-formula UNSAT checks, not reuse.
PRIOR ART: Gross [144,12,12] distance 10 in 7 layers (Bravyi et al. Table 5);
           Door 71 results/distances/*.json (15 certified schedules).
KILL GATE: Certified minimum CNOT depth D = max(w,q) retained; exact circuit distance
           with matching lower bound + physical witness in BOTH X and Z sectors
           (Door 71 PROOF.md standard: W - r <= 2 projected-logical argument);
           zero parity violations; full Clifford transfer matrix reproduction.
```

## STRIKE 3 — Door 75 corrected Kharaghani arrays → Door 70 S^3/S^4 designs & ETFs
```
TARGET:    New N1 reductions at S^2 even strengths currently saving only 2 points
           (24 rows: t = 24,34,51,55,59,63,71,75,79,96,102,106,108,112,118,120,130,
           138,148,150,160,168,178,180), and S^3 strengths 49+ (untouched; t=47 saved 240).
METHOD:    Use Door 75's aggregate-amicability criterion D = 0 (necessary AND sufficient,
           KharaghaniWeighing.lean kharaghani_iff) to build orthogonal designs from the
           158 verified weighing matrices (11 N1 at orders 180/184); feed quaternion-lift
           (Graef) constructions on S^3 and ETF frame constructions.
BARRIER:   Door 70's obstruction (a) leaves singular solutions and exceptional orbits
           open; new algebraic designs may live exactly there. Door 75's arrays are
           real {0,+-1}; complex phase units need Door 70's SIC.md displacement machinery.
PRIOR ART: Womersley symmetric/general tables; Graef Chebyshev rules; Elzenaar-Waldron
           doubled equal-norm column; Door 70 results/s2_*.json, results/higher.json.
KILL GATE: Interval-box certification with rational bounds on residual, Jacobian error
           and Hessian (Door 70 standard: strict inclusion test, q+eta/r <= 129034384/10^12
           at t=180); integer/rational arithmetic only; 397-mutation-style rejection suite.
```

## STRIKE 4 — Door 73 degree escalation + unsearched Dirichlet orders
```
TARGET:    (a) Close W_* gap below 10^-6: current [34.488120000, 34.488145977) at cap 156;
           push cap to 256. (b) Dirichlet order-h discounted objective for h in {5,7,8,12}
           (only 2,3,4,6 searched; order-6 upper endpoint 34.486808967 already < W_*).
METHOD:    Extend results/landau.json witness search degree 156 -> 256 (sum of two squared
           moduli, integer weights); extend all-degree lower bound past 10 intervals if
           needed (kernel convolution deg <= 540 pattern in results/dual_0.json).
BARRIER:   Cap table converges slowly: 34.492475 (d20) -> 34.488146 (d156); each doubling
           historically buys ~2x10^-6, so d256 may still leave a ~10^-7 gap. The classical
           all-height constant (5.558691) is explicitly out of scope - do not claim it.
PRIOR ART: Mossinghoff-Trudgian 34.4889920009; Kim deg-126 W < 34.488157;
           Mossinghoff-Trudgian-Yang VK asymptotic 48.1588 (Door 73 already at 48.158308).
KILL GATE: Exact coefficient expansion replay (verify_zeta_polys_exact.py pattern,
           25 certificates, 225/225 mutations rejected); rational endpoints only;
           upper witness must be an explicit sum of squares with integer weights;
           lower bound must cover ALL degrees (no extrapolation) via dual intervals.
```

## STRIKE 5 — Door 72 reversal/sweep amplification across the full 196-file inventory
```
TARGET:    (a) Re-surpass the two oblique rows lost to Perminov: 9x11x15 (current 948)
           and 12x13x13 (current 1,265) via paired-shear sparsification at constant length.
           (b) Systematic graph-reversal pass (cost g+m-n) over all 196 inventory files
           with three linear circuits - only 2 formats (2x6x8, 3x8x8) were shortened.
METHOD:    Apply the 18-paired-elementary-shear playbook (results/oblique_steps.json:
           39,287 -> 30,080 nonzeros at 9x11x11) to the two re-surpassed rows; run
           cse_search/exchange.py in both orientations across results/inventory.csv.
BARRIER:   "A failed fixed-support lift leaves other decompositions open"; global circuit
           optimality is open - gains are per-format, not systemic. Shears preserve
           length, so rank records are untouched; only support/additions move.
PRIOR ART: Perminov ranks.md/additions.md @ 28f5876c; heht24-cyber oblique @ 8822c8e8
           (9x11x15 = 948, 12x13x13 = 1,265 as of 2026-12-29 21:04 UTC retrieval).
KILL GATE: Independent checker verify_fmm_schemes_exact.py standard: exact denominator
           clearing, 4,303,356-coordinate check, factor alphabet/height/gate-index
           validation; 2,619,812/2,619,812 mutation rejection; Lean FastMatMulCert.lean
           rank/cost/identity triple for any new witness.
```

---

## CROSS-DOOR TRANSFER MATRIX (verified tool → bottleneck unlocked)

| From → To | Tool | Bottleneck addressed |
|---|---|---|
| U16 → D69 | Mod-3 residue Farkas rows (N_r ≤ 2M/3, 4M/9, 7M/9) | D69's zero-yield ternary covering table |
| D74 → D71 | Girth-5/7 Cayley graphs + Sturm λ₂ certificates | Tanner-graph quality; open [8,9], [12,13] intervals |
| D75 → D70 | Aggregate-amicability D=0 arrays → orthogonal designs | Even-strength S² rows saving only 2; S³ t≥49 |
| D74 → D70 | Certified-transitive PSL/A₇/S₆ actions | "Exceptional orbits left open" obstruction gap |
| D72 → D71 | CSE reversal (g+m−n) + signed-pair synthesis | CNOT schedule linear-circuit cost |
| D72 → D73 | Addition-chain optimization | Degree-156+ certificate evaluation cost |
| D73 → D69/U16 | All-degree dual-interval + kernel-convolution pattern | Infinite-family certificates without extrapolation |
| D75 → D69 | Meet-in-the-middle pair-correlation join | D69's zero strict covering *upper* improvements |
| D72 → D75 | Hensel mod-4 sign lifting + parity constraints | Weighing sign-constraint search |

## CRITIC'S OVERALL ASSESSMENT

1. **The single highest-EV move is Strike 1 (U16→D69).** Door 69 banked 153 covering duals across ternary/quaternary cells and scored zero ternary N1; U16 *proved* (via explicit fractional LP witnesses) that ordinary Delsarte-style LPs are strictly weaker than residue-tightened ones. One new row type, entire dead table revived.
2. **Door 71 has three open single-integer intervals** ([8,9], [12,13], four thickness-[2,3] codes) with obstruction machinery already built — cheapest confirmed-gain targets in the cohort, but they need new graphs (Strike 2) or deeper UNSAT, not re-runs.
3. **Door 73's W_* gap is a compute-escalation problem, not a method problem** — the all-degree lower-bound pattern is already solved; cap 156→256 is a straight witness search.
4. **Door 75 missed its N1 target (11 vs 15) and sits on 39 open order-188 weights** — the proven U/V nonsymmetric trick ports directly; this is the most under-exploited verified tool in the cohort.
5. **Formal-verification debt:** Door 69's Lean is `uncompiled_source`; U16's Lean 4.37.1 build is unverified (4.33.0 used). Any Round-2 strike touching these doors should close the toolchain gap first — two of eight doors carry kernel-acceptance risk.
6. **Weakest flanks by yield:** Door 69 covering *upper* constructions (0 strict in 114 cells), Door 70 even-strength S² rows (24 rows saving exactly 2), Door 72 structured/quadratic track (40-term lift above standard 38). These are where Round-2 searches should not be spent without a new tool transfer.
