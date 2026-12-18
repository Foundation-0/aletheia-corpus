# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

**Frontier Dossier v2.7.0 · 15 December 2026 · Erdős #142 remains open · Not peer reviewed.**

**Five-term progressions · 17 December 2026.** The [Atlas study](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/README.md) proves a density of $38/63$ with one upper-digit count and the best uniform allowance $+1$ for the two-interval test. Its [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/concentration/SharpReal.lean) gives the factor $(\log_2 N)^{-1/3}$ in the earlier two-interval bound for $N\ge 2^{4096}$. The [three-term comparison](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/matching/README.md) still depends on analytic estimates. The asymptotic problem remains open.

**Roadmap 18, 25 and 26 · Study 1.0.0 · 17 December 2026.** The [new evidence review](notes/THREE_QUESTIONS.md) links four papers and the exact Atlas revision. It separates computer-assisted exclusions on 212 and 365 sites from the Lean reductions, and identifies the remaining steps for slow variation and sharp counting. All three questions remain open.

**Triple counting · 17 December 2026 · paper-only.** The [Atlas manuscript](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Sharp.pdf) gives the sharp deletion factor $\sqrt{304/343}$ and classifies equality. [Lean](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Perfect.lean) proves the case of paired triples at maximum point degree two. The [general implication](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/Accounting.lean) still assumes the decomposition for unmatched triples. The all-length counting question and Erdős #142 remain open.

**Infinite sets and adjacent maxima · 17 December 2026.** The [paired prefix study](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/paired_prefix) uses two pieces of one optimizer beyond the [separated-block restriction](lab/quarter_windows/README.md). It gives a strict improvement under an explicit doubling hypothesis. The [translated gap study](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/translated_gaps) proves that, for any prescribed index, small gaps have upper Banach density zero using Szemerédi’s theorem. The [bounded-subsequence criterion](lab/persistent_gap/README.md) would still apply even to a sparse subsequence. Neither all-length question is settled.

**Five-strip volume comparison · 17 December 2026 · computer-assisted.** A [different integer test](lab/tower_rounded/README.md) narrows the interval for the same operator from 73 to 55 units of 10⁻¹¹. Lean checks the 514 rows and the two obstructions to tighter endpoints with this table. The [paper](lab/tower_rounded/Rounded.pdf) gives the analytic argument. The discrete transfer remains separate.

**Uniform moment criterion · 17 December 2026 · proof-checked.** The [new study](lab/interior_moments/README.md) proves the doubling test for any sequence of cardinalities uniformly separated from zero and full rank. The fraction may oscillate. Under doubling, convergence is uniform up to full rank. The limit itself remains open.

**Prescribed prefixes and eventual gaps · 17 December 2026 · proof-checked.** Every admissible finite prefix extends to an infinite progression-free set attaining the sharp lower limit under the stated eventual gaps. For k = 9, the same set keeps 16 of 16 and 22 of 23 points at lengths 17 and 26 and has lower limit 1/2. [Paper](lab/prescribed_prefixes/PrescribedPrefixes.pdf) · [Proof and replay](lab/prescribed_prefixes/README.md)

**Uniform interval doubling · 17 December 2026.** The [separated prime blocks study](lab/prime_block_doubling/README.md) proves the golden-ratio lower bound for $k\ge6$ and stronger bounds from seven onward. Its $O(k^{-2})$ comparison with the doubling ceiling uses [Helfgott’s theorem](https://arxiv.org/abs/1312.7748) outside Lean. [Paper](lab/prime_block_doubling/PrimeBlocks.pdf) · [Replay](lab/prime_block_doubling/check_prime_blocks.py)

**Five-term progressions · 17 December 2026.** [The two-band prefix test](lab/prefix_barrier/README.md) has sharp limiting density 3/5. The [uniform lower bound](lab/five_uniform/README.md) proves the exact binary coefficient $6(\log_2(5/3))^{1/3}$ with prefactor proportional to $(\log_2 N)^{-2/3}$ for $N\ge 2^{4096}$. Both studies include a paper, Lean sources and replay instructions. The fixed-length asymptotic remains open.

**Sharp concentration for arbitrary sets of sizes · 17 December 2026.** The [rank comparison](lab/rank_concentration/README.md) bounds the weight of any collection of sizes, including separated ones. Lean checks both finite inequalities. The [paper](lab/rank_concentration/Ranks.pdf) derives the Gaussian bound on the earlier good lengths. Whether the uniform law attains it remains open.

**Two missing fibres and real cutoff densities · 17 December 2026 · proof-checked.** The [two-fibre theorem](lab/two_fibres/README.md) gives the full bonus from any two missing projected values, even when both mixed projections are occupied. The [density proof](lab/limsup/README.md) identifies the finite-prefix criterion with real limsup equality, proves convergence and gives an explicit gap below the window bound. [Product paper](lab/two_fibres/TwoFibres.pdf) · [Density paper](lab/limsup/Limsup.pdf). These are finite-group and bounded-step results. Erdős #142 remains open.

- **Cross-Registry Scholarly Presence & External Benchmarks (2026-12-16):** [Profile Hub (`0thernes/0thernes`)](https://github.com/0thernes/0thernes) · [Master Archive (`0thernes-research-archive`)](https://github.com/0thernes/0thernes-research-archive) · [ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) (`162` work groups on 16 December) · [OpenAIRE Explore (`157` products on 16 December)](https://explore.openaire.eu/search/find/research-outcomes?fv0=Alexander%20Stephen%20Donahue&f0=author) · [Palomar Registry `PALOMAR-2026-12-07-000031`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000031) (`high` trust) · [Cross-Registry Index](docs/CROSS_REGISTRY_SCHOLARLY_INDEX.md) · [22-Pillar High-Strangeness Ledger](docs/HIGH_STRANGENESS_22_PILLAR_BREAKTHROUGHS_2026-12-15.md).
  - **Upstream status on 17 December 2026.** The [4a entry](https://github.com/teorth/optimizationproblems/pull/857) and the [4c entries](https://teorth.github.io/optimizationproblems/constants/4c.html) are separate benchmarks. For 4c, [#932](https://github.com/teorth/optimizationproblems/pull/932) and [#946](https://github.com/teorth/optimizationproblems/pull/946) merged. The starred table values are $2.505332346$ and $2.505332199$. A star denotes minimal verification. [DeepMind #10614](https://github.com/google-deepmind/formal-conjectures/pull/10614) concerns formalization infrastructure and variants.
  - **OmniTitan Palomar-Preflighted Trio (`status: pass`, `trust_level: high`):** [`erdos-142-all-order-lasserre`](https://github.com/0thernes/erdos-142-all-order-lasserre) ([DOI `10.5281/zenodo.25226665`](https://doi.org/10.5281/zenodo.25226665) · [OpenAIRE](https://explore.openaire.eu/search/software?pid=10.5281%2Fzenodo.25226665) · [Preflight `#49582177030`](https://github.com/0thernes/erdos-142-all-order-lasserre/actions/runs/49582177030)), [`erdos-142-behrend-4c-multitier`](https://github.com/0thernes/erdos-142-behrend-4c-multitier) ([DOI `10.5281/zenodo.25226958`](https://doi.org/10.5281/zenodo.25226958) · [OpenAIRE](https://explore.openaire.eu/search/software?pid=10.5281%2Fzenodo.25226958) · [Preflight `#49586455822`](https://github.com/0thernes/erdos-142-behrend-4c-multitier/actions/runs/49586455822)), and [`erdos-142-gameproof-oscillation`](https://github.com/0thernes/erdos-142-gameproof-oscillation) ([DOI `10.5281/zenodo.25240338`](https://doi.org/10.5281/zenodo.25240338) · [OpenAIRE](https://explore.openaire.eu/search/software?pid=10.5281%2Fzenodo.25240338) · [Preflight `#49586476839`](https://github.com/0thernes/erdos-142-gameproof-oscillation/actions/runs/49586476839)).
- **Breakthrough Suite 1 — Sharp All-$k$ Uniform Interval Doubling & Binary-Tree Cantor Packing (`lab/uniform_doubling_k/`) · proof-checked.** Six Palomar-isolated theorems in zero-Mathlib Lean 4.35.0 (`leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) prove exact integer binary-tree Cantor packing matching the universal ceiling $2 - 1/\lceil k/2\rceil$ to the exact leading constant $2/k$ as $k \to \infty$ and establish 7 sharp all-$N$ dual-certified rational doubling bounds strictly surpassing $3/2$ for $k \ge 6, 7, 8, 9, 10, 12, 16$. [Paper](lab/uniform_doubling_k/paper/Donahue_2026_all_k_uniform_doubling.pdf) · [Solution](lab/uniform_doubling_k/PalomarSolution.lean) · [README](lab/uniform_doubling_k/README.md).
- **Breakthrough Suite 2 — All-$\beta$ Planar Notched-Domain Midpoint-Potential Obstruction & Arbitrary-Deletion Exponential Lower Bounds (`lab/planar_notch_obstruction/`) · proof-checked.** Four Palomar-isolated theorems in Lean 4.37.0-rc1 + Mathlib directly over $\mathbb{R} \times \mathbb{R}$ and 2D Lebesgue outer measure (`leanchecker`-verified, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`) establish full-domain impossibility and exponential oscillation blow-up $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ across all $\beta \in (1/12, 1/8]$ (including $\beta = 1/10$ and $\beta = 1/8$) with zero measurability assumption on $S$ or $f$. [Paper](lab/planar_notch_obstruction/paper/Donahue_2026_planar_notch_obstruction.pdf) · [Solution](lab/planar_notch_obstruction/PalomarSolution.lean) · [README](lab/planar_notch_obstruction/README.md).
- **Kernel checks and archive updates.** Mirrored pure-kernel `lab/torus7/Grid.lean` (zero `bv_decide`) and 2,155-line zero-Mathlib `lab/h5_five/AffineRealization.lean`; restored four live Zenodo DOIs (`10.5281/zenodo.25120419`, `25120443`, `25120511`, `25120734`, published HTTP 200 on 2026-12-15 after earlier draft scrubbing).
- **Mirrored December 15, 2026 Beyond-the-Frontier Lean 4 Packages (`lab/`):**
  - **Universal $+43.86\%$ Asymptotic World Record & Nine Machine-Checked Finite World Records on $\mathrm{AG}(3, q)$ (`lab/ag3q_farkas_records/`):** Closed-form cubic-cancelling flag weight proving $r_q(\mathrm{AG}(3,q)) \le q^3 - 2q^2 - (\alpha^* - o(1))q$ for all prime powers $q$ ($\alpha^* = 0.59590101\dots$, quartic $\alpha^4 - 8\alpha^3 + 2\alpha^2 + 35\alpha - 20 = 0$, $+43.86\%$ over Elsholtz et al. 2025), 3 kernel-checked all-$q$ Bernstein theorems (`7/12`, `59/100`, `119/200 = 0.595`), 9 kernel-checked finite Farkas bounds (`r_5 ≤ 72`, `r_7 ≤ 241` through `r_25 ≤ 14361`), plus exact DP `r_19 ≤ 6125` ($-6$ below Thm 1.5). [Paper](lab/ag3q_farkas_records/AG3QFarkasRecords.pdf) · [README](lab/ag3q_farkas_records/README.md).
  - **Ternary Cap-Set `4a` World Record (`lab/capset_world_record/`):** $C_4 > 2.2297163214$ (1D pure-kernel Lean 4.36.0, `leanchecker --fresh` PASS on all 5 modules) / $C_4 > 2.2297163382$ (2D exact + Lean Perron check), surpassing Alex Gu `2.229710563` by `+5.758e-6` / `+5.775e-6`. [Paper](lab/capset_world_record/CapSetWorldRecord.pdf) · [README](lab/capset_world_record/README.md).
  - **Multi-Band Higher-$k$ Progression-Free Lifts (`lab/multiband_lifts/`):** $r_5, r_6$ 3-band `17/28` lift proving $C_5 = 5.3774170$ (end-to-end Lean `MultibandAsymptotic.lean` $\le 5.37744$, beating `FiveTerms.tex` `5.4196` and Candido `5.6791`; noting Zachary J. Lewis's unformalized Dec 13 periodic-component bound `5.017961` leads overall for $k=5\dots 8$) and $r_7, r_8$ 2-band `31/48` lift proving $C_7 = C_8 = 5.1456556$ (Lean $\le 5.145666$, `leanchecker --fresh` PASS). [Paper](lab/multiband_lifts/MultiBandLifts.pdf) · [README](lab/multiband_lifts/README.md).
  - **Planar Notch Blow-Up & Attack `#45` Kernel Closure (`lab/planar_notch_blowup/`):** Zero-Mathlib Lean 4.35.0 (`leanchecker --fresh` PASS) over arbitrary `OrderedField R` proving $K \ge (2^{2^{L_0-10}}-1)/36$ for all $L_0 \ge 14$ and closing Attack `#45` (`StrictMidpointPotential`, zero repeated endpoints). [Paper](lab/planar_notch_blowup/PlanarNotchBlowup.pdf) · [README](lab/planar_notch_blowup/README.md).
  - **Five-term progressions in the finite Heisenberg group.** [OrbitCover5.lean](lab/h5_five/OrbitCover5.lean) covers 2,759 ordered pair representatives. The [Atlas supplement](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.0.0) proves why four section profiles require five placements and verifies the abstract Boolean encoding in Lean. The [finite upper bound of 70](lab/h5_five/README.md) remains computer-assisted. [Open verification step](https://github.com/0thernes/erdos-142-atlas/issues/15).
  - **Zero-Mathlib Ellenberg–Gijswijt Slice-Rank Theorem & All-$d$, All-$m$ $d$-Torus Volume Decay (`lab/slice_rank_torus_decay/`):** Standalone Lean 4.35.0 (`leanchecker --fresh` PASS, `13/13` standard axioms) proving Tao's slice-rank theorem, Ellenberg–Gijswijt ($|A| \le 3 \cdot 2.755105^d$), all-$d$ reducible $\leftrightarrow$ cap-set equivalence, and all-$d$, all-$m$ discrete $d$-torus decay $|E|/(3m)^d \le 3 \cdot 0.918369^d$. [Paper](lab/slice_rank_torus_decay/paper.pdf) · [README](lab/slice_rank_torus_decay/README.md).
  - **Universal All-$m \ge 4$ Post-Szekeres Echo `1, 4, 14, 41, 99, 260 (+2)` & All-$m \ge 6$ Bridge Obstruction (`lab/post_szekeres_echo/`):** Standalone Lean 4.35.0 (`leanchecker --fresh` PASS, `12/12` standard axioms) proving the $260$-recipe RG fixed point with boundary-notched splits, certifying the $+2$ sporadic bridges at $N = 46, 127$ ($260 + 2 = 262$), and proving the all-$m \ge 6$ obstruction predicting $a(370) = 260$. [Paper](lab/post_szekeres_echo/paper.pdf) · [README](lab/post_szekeres_echo/README.md).
  - **Pure-Kernel Pellegrino Theorem `r_3(F_3^4) = 20` & 4D Torus Density Ceiling (`lab/torus_cap_bridge/`):** Standalone Lean 4.35.0 (`leanchecker --fresh` PASS, `14/14` standard axioms) certifying $r_3(\mathbb{F}_3^4) = M(3,4) = 20$ and $81|E| \le 20(3m)^4$ for all $m \ge 1$. [Paper](lab/torus_cap_bridge/TorusCapBridge_Pellegrino20.pdf) · [README](lab/torus_cap_bridge/README.md).
  - **End-to-End Behrend, Discrete Green–Wolf Torus, Removal-Order Histogram & 12-Digit Kernel Exponential Transfers (`lab/behrend_integer_transfer/`):** Standalone zero-Mathlib Lean 4.36.0 (`9/9` theorems strictly standard axioms, zero `sorry`, zero `native_decide`) proving $m^d \le (d(m-1)^2+1)\,r_3((2m-1)^d)$, discrete Green–Wolf transfer $N|A|^t \le (t(K-1)+1)P^{Dt}r_3(N)$, removal-order histogram pigeonhole, and exact 12-digit kernel binary exponentiation certifying $C_{4c} < 2.50536707478$. [Paper](lab/behrend_integer_transfer/paper.pdf) · [README](lab/behrend_integer_transfer/README.md).
  - **End-to-End Lu Cap-Set Transfer Directly into $\mathrm{cap}_3(n)$ (`lab/capset_lu_transfer/`):** Standalone zero-Mathlib Lean 4.36.0 (`11/11` theorems strictly standard axioms) proving synchronized zero-block filling (`NoDoubleOne`, matching `Sync27.lean`) into `cap3 (L*d)`, supermultiplicativity with kernel-verified 20-cap $Q^-(3,3) \subset \mathbb{F}_3^4\setminus\{\mathbf{0}\}$ ($20^k \le \mathrm{cap}_3(4k)$), 3-colored tensor composition, and constructive 2×2 Perron-to-`cap3` exponential growth transfer. [Paper](lab/capset_lu_transfer/paper.pdf) · [README](lab/capset_lu_transfer/README.md).
  - **Direct $k = 4$ Signed-Circle Obstruction into $r_4(N)$ & Kernel-Verified 3-AP Separation Witness (`lab/four_ap_signed_circle/`):** Standalone zero-Mathlib Lean 4.36.0 (`6/6` theorems strictly standard axioms) proving $(5s)^d \le (d+1)(d(9s-1)^2+1)\,r_4(N)$ via the measure-$5/9$ circle set $[0,1/3)\cup[5/9,7/9)$ ($C_4 = \sqrt{8\log_2(9/5)} < 2.60460654466$ kernel-verified with zero floats), plus a kernel-verified genuine 3-AP witness $(45{,}187{,}066,\; 417{,}201{,}072,\; 789{,}215{,}078)$ inside the 4-AP-free slice $(s=3,d=7,W=1,R=274)$. [Paper](lab/four_ap_signed_circle/paper.pdf) · [README](lab/four_ap_signed_circle/README.md).
  - **Companion Atlas Packages (`0thernes/erdos-142-atlas`):** Behrend `4c` two-state ceiling breach (`lab/tower_envelope_record/`, $C_{4c} < 2.50536707478$), `k = 5` asymptotic closure (`lab/scale_stability/FiveAsymptotic.lean`), Erdős #160 / Rankin `k = 17` (`lab/subquarter_bridges/`), $\alpha_4(\mathrm{UT}_4(\mathbb{F}_2)) = 34$ (`lab/ut4_f2_nonabelian/`), Post-Szekeres perturbation algebra (`lab/post_szekeres_algebra/`), Klein-bottle mirror-symmetry immunity (`lab/klein_bottle_immunity/`), order-16 Rényi-2 entanglement splitting (`lab/renyi2_entanglement_groups/`), universal $1/3$ uniform prefix theorem for $k \ge 4$ (`lab/uniform_prefix_k4/`), Behrend `4c` world record $C_{4c} < 2.505332615$ surpassing Gu PR `#840` (`lab/behrend_4c_world_record/`, 6/6 kernels PASS), universal infinite-family odd-cycle Shannon capacity $C_{16j+9}$ + four 15-decimal records (`lab/odd_cycle_infinite_family/`, 6/6 kernels PASS), and all seven Dec 15 Omni-Breakthrough packages pinned at `erdos-142-atlas@73577b9b` (`36,128` Lean lines across `77` files, `116` audited declarations, zero `sorry`, zero `native_decide`): unconditional all-order Lasserre barrier (`lab/omni_unconditional_lasserre/`, 7,327 Lean lines, 16/16 std axioms), concrete zero-Mathlib `AG(3,5)` + 2,759/2,759 `drat-trim` certification of $r_5(\mathbb{F}_5^3) \le 71$ (`lab/omni_ag35_concrete_drat_71/`, 1.485B DRAT steps), constructive zero-`Classical.choice` $104/89$ uniform doubling barrier (`lab/omni_sharp_doubling_104_89/`), sub-quarter Erdős #160 / `[3,16]` / Sabatini group transfer (`lab/omni_subquarter_erdos160_ratio16/`), class-3 nilpotent $Q_{16}$ + Hardy-field #142 spec boundaries (`lab/omni_class3_nilpotent_hardy142/`), end-to-end signed-displacement torus tower (`lab/omni_end_to_end_behrend_25053376/`, 5,694 Lean lines, 18/18 std axioms, $2.5053376$), and the **new #1 worldwide end-to-end 6-kernel Lean 4.35 + Mathlib four-region row-memory Behrend–Roth world record** (`lab/omni_end_to_end_row_memory_behrend_2505332611/`, 14,905 Lean lines across 37 files, 23/23 std axioms, **6/6 operational Lean `v4.35.0` kernels PASS** including `44,107` decls in `con-leche` & `con-ron` and `46,018` decls in Rust `nanoda_bin`, proving $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$, $r_3(N) \ge N \cdot \exp(-2.085826218\sqrt{\log N})$, and $r_3((\mathbb{Z}/m\mathbb{Z})^n) \ge (0.58051834\,m)^n$ directly on verbatim Mathlib `rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, and `ZMod`; companion Python-assisted certificates `0TH-DISC-051` `2.505332603*` and `lab/behrend_4c_signed_asymmetric` `2.505332346*` attain tighter numerical exponents without end-to-end Mathlib Haar transfer).

[Study index](docs/STUDY_INDEX.md) · [Research guide](docs/RESEARCH_GUIDE.md) · [Evidence for items 8–28](lab/roadmap_review/ROADMAP-08-28.md) · [Reproduction instructions](REPLICATION.md)

**[SP-35 verified end to end](lab/persistent_gap_km/README.md) · 12 December 2026.** For one fixed integer $3\le k\le4096$, the additive gap $r_{k+1}(N)-r_k(N)$ tends to infinity through all lengths. [Both Lean statements](lab/persistent_gap_km/Complete.lean) now have no analytic hypotheses. The [verification addendum](lab/persistent_gap_km/Verification.pdf) credits the external three-term proof and explains the lower construction. Identifying the index and solving Erdős #142 remain open.

**Rounded cuts · 17 December 2026 · proof-checked.** For every progression length at least three, the relative loss at any cut is at most 18/25. Over a block of dyadic shells the total loss is at most 43/25 plus 168/25 times the logarithmic density drop. The [affine proof](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/interval/Affine.lean) also gives 81/50 plus 1783/150 times the drop. At slope 14 the interval is **[3/5, 81/50]**. The rounded estimate wins for drops above 3/155. [Paper](lab/rounded_cuts/RoundedCuts.pdf) · [Lean proof and replay](lab/rounded_cuts/README.md) · [Open question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2)

**Interval splits · 12 December 2026.** For every progression length at least three, optimizing the two pieces separately overestimates the true interval maximum by at most four fifths of that maximum. Across a block of dyadic shells, the sum of the worst relative losses is at most 9/5 plus seven times the logarithmic density drop. [Paper](lab/three_part_splits/Splits.pdf) · [Lean proof and replay](lab/three_part_splits/README.md) · [Open question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2)

**[Two-state volume bounds](lab/tower_envelope/README.md) · computer-assisted.** For the fixed displacement in [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6), the supremum of the per-coordinate volume over all depths lies in [0.58050965794, 0.58050965873]. The [paper](lab/tower_envelope/Envelope.pdf) derives a candidate base-two coefficient below 2.50536707966. [Lean](lab/tower_envelope/Certificate.lean) checks the band comparisons and induction under explicit analytic hypotheses. Erdős #142 remains open.

**Prime-length progressions · computer-assisted · unrefereed.** The [paper](lab/prime_thresholds/Grid.pdf) gives an argument for Maran, Reddy, Sharma and Tripathi’s Conjecture 4.2, $w_2(p;p+2)=p(p-1)+3$ for primes $p>3$. It combines a rigidity proof for $p\ge29$ with exhaustive checks through 23. [Lean components and independent SAT replay](lab/prime_thresholds/README.md) · [Exact thresholds near primes](lab/prime_thresholds/Thresholds.pdf) · [Local curvature and counterexamples](lab/local_curvature/README.md). The fixed-length asymptotic question in Erdős #142 remains open.

**One-sided interpolation · 12 December 2026 · computer-assisted.** [Exact integration at 4,227,201 nodes](lab/one_sided/README.md) raises the certified rate for the fixed 555tery witness in Deldor14’s construction to 0.58050964981133. The [paper](lab/one_sided/margin.pdf) bounds the interpolation allowance by 2. Under the geometric transfer the base-two coefficient is below 2.505367111909. [Lean](lab/one_sided/Margin.lean) checks the scalar arithmetic. External review is pending and Erdős #142 remains open.

**Two-state Behrend comparison · 12 December 2026 · computer-assisted.** For the fixed 555tery operator based on Deldor14’s geometry, [all 4,227,201 nodes](lab/two_state_audit/checks.txt) give a growth enclosure of **[0.580509634454, 0.580509669844]** using the written interpolation estimate. [Paper](lab/two_state_audit/Enclosure.pdf) · [Proof scope](lab/two_state_audit/README.md) · [Issue 6 comparison](lab/two_state_audit/comparison.md). The integer coefficient below 2.505367173 remains conditional on the geometric transfer. The [affine ceiling](lab/affine_ceiling/README.md) concerns a separate recurrence. Erdős #142 remains open.

**Finite interval witnesses.** The [paper](lab/finite_windows/Finite.pdf) and [Lean proof](lab/finite_windows/README.md) show that one sufficiently dense prefix forces an exact periodic optimizer. They extend the [window inequalities](lab/period_transfer/README.md) to asymptotic equality without assuming periodicity. The [projection supplement](lab/fibre_growth/README.md) strengthens [strict growth for reducible sets](lab/strict_cube/README.md). The unrestricted asymptotic remains open.

**Open problem · GitHub working version [2.7.0](CHANGELOG.md) · Unrefereed**

For fixed $k\ge 3$, let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant arithmetic progression of length $k$. [Erdős #142](https://www.erdosproblems.com/142) asks for an explicit $g_k$ such that $r_k(N)/g_k(N)\to 1$.

[Master dossier](NEON4_MASTER_DOSSIER.md) · [Reproduce](REPLICATION.md) · [Roadmap](ROADMAP.md) · [Atlas](https://github.com/0thernes/erdos-142-atlas)

**[Four interval definitions](lab/interval_models/README.md) · proof-checked.** The four maxima agree exactly when the interval is empty or the progression length is at least two. The [Lean proof](lab/interval_models/IntervalModels.lean) transfers nine growth bounds to the finite-set definition used in [the two-power criterion](lab/order_criterion/README.md).

**[A common cube ratio on repeated squarings](lab/cube_orbits/README.md) · proof-checked.** Under the same power lower bound on the shifted loss, one signed square mean and a common subsequential cube ratio suffice. The [four-length criterion](lab/cube_orbits/Orbit.pdf) uses n, n², n³ and n⁴. Both estimates for the actual interval maxima remain open.

**[Recovering a logarithmic exponent from two power comparisons](lab/order_criterion/README.md) · proof-checked.** The [new criterion](lab/order_criterion/Order.pdf) tests a relative asymptotic with unknown exponent and leading coefficient. It uses the lengths n, n², n³, n⁴ and n⁹. For triples, the Kelley–Meka estimate reduces this family of formulas to [two signed mean limits](lab/order_criterion/Corollary.lean). [Both limits](https://github.com/0thernes/erdos-142-frontier-dossier/issues/5) and Erdős #142 remain open. The [earlier criterion](lab/power_residual/README.md) treats the square-root exponent separately.

The [core audit](notes/CORE_REPLAY_2026_12_12.md) covers 132 Lean declarations. Default SAT tests check 110 records and replay 45 stored proofs. The report also documents a separate run that regenerated all 110. The [Mathlib studies](REPLICATION.md#two-power-studies) have their own replay commands.

## What a cut can cost

For triples, each half of a ten-point interval can hold four points. The full interval holds only five. Optimizing the halves separately overestimates the answer by **three points**, or **60%**. Yet the maximum doubles exactly from length 8 to 16. The [finite replay](lab/dyadic_splits/replay.txt) shows both effects in the same range.

**Proof-checked.** Let $L_j$ be the worst relative overestimate across all cuts of intervals with length between $2^j$ and $2^{j+1}$. For $F_j=r_k(2^j)$, any starting scale $a$ and any block of $H$ scales,

$$
\Delta \le \sum_{j=a}^{a+H-1} L_j \le 8+14\Delta,
\qquad \Delta=\log\frac{2^H F_a}{F_{a+H}}.
$$

For each fixed positive tolerance, the proportion of scales exceeding it tends to zero uniformly in the starting scale. Infinitely many isolated exceptions could survive. [Atlas issue #9](https://github.com/0thernes/erdos-142-atlas/issues/9) asks whether they occur. [Dossier issue #2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2) asks how far the constant 8 can fall.

| Question | Evidence | Scope |
|---|---|---|
| How large can a single cut loss be? | [Finite inequality](lab/dyadic_splits/Cuts.lean) · [Equality cases](lab/dyadic_splits/Sharp.lean) | Sharp coefficients for monotone subadditive functions. Sharpness for the actual maxima remains open. |
| How many scales can have a large loss? | [Block bound](lab/dyadic_splits/Energy.lean) · [Exception count](lab/dyadic_splits/EverySplit.lean) | Every block, every cut and every fixed $k\ge3$. |
| Does doubling approach a factor of two? | [Dyadic criterion](lab/dyadic_splits/Interval.lean) · [Triangular weights](lab/triangle_criterion/README.md) | Equivalent tests. The pointwise limit remains open. |
| Which other targets have evidence? | [Roadmap items 8–28](lab/dyadic_splits/STATUS.md) · [Shell oscillation](lab/dyadic_regularity/README.md) · [Power residual](lab/power_residual/README.md) | The roadmap is a dated audit. Each study states its own assumptions and verification status. |

[Read the six-page paper](lab/dyadic_splits/paper.pdf) · [LaTeX](lab/dyadic_splits/paper.tex) · [Rebuild all 13 Lean modules](lab/dyadic_splits/README.md#replay) · [44 dependency reports](lab/dyadic_splits/replay.txt)

To reproduce the finite example and stress tests from the repository root, run `python -B lab/dyadic_splits/Finite.py` with Python 3.10 or newer. The [full replay](lab/dyadic_splits/verify.py) also needs Lean 4.35.0 and the pinned Mathlib revision. The preprint is AI-assisted and unrefereed.

## Research updates

**Sharp doubling for $k\ge4$ · proof-checked.** For every positive $n$, $2r_k(2n)\ge3r_k(n)$, with equality at $k=4,n=2$. This reduces [the proposed $5/4$ bound](https://github.com/0thernes/erdos-142-atlas/issues/7) to triples. For all $k\ge3$ a five-block construction gives a uniform positive gain at every fixed dilation above $55/34$. [Paper](lab/five_blocks/Five.pdf) · [Lean proof](lab/five_blocks/Lower.lean) · [Examples and replay](lab/five_blocks/README.md).

**Affine Behrend towers · 12 December 2026 · proof-checked.** A [uniform volume ceiling](lab/affine_ceiling/README.md) of 1151/2000 holds across arbitrary depths and real affine cuts in the stated recurrence. The terminal score has a strict deficit even at equality. [Paper](lab/affine_ceiling/paper.pdf) · [Lean statements](lab/affine_ceiling/Ceiling.lean) · [Exact checks](lab/affine_ceiling/checks.txt). Two-state displacement towers are outside this family. Erdős #142 remains open.

[Uniform prefix guide](docs/UNIFORM_PREFIX.md) · [Independent arithmetic replay](lab/issue6_review/README.md)

[Every prefix for short progressions](lab/short_blocks/README.md) · [Three-page paper](lab/short_blocks/ShortBlocks.pdf) · [Doubling criterion](lab/short_blocks/ShortLimit.lean) · [Exact lower limit](lab/short_blocks/ExactLimit.lean)

**One infinite set for all prefixes · 12 December 2026.** For long progressions, one infinite set attains at least $1-(4+o(1))/k$ of the finite optimum at every prefix length. When $k=6t+3$ and $t\ge1$, the best worst relative loss at the two lengths $2k-1$ and $3k-1$ is exactly $1/(3k-4)$. The [finite theorems](lab/uniform_prefix/README.md) are proof-checked. The [paper](lab/uniform_prefix/Paper.pdf) derives the limit bounds. The fixed-$k$ formula in Erdős #142 remains open.

**Behrend comparison · computer-assisted.** The [independent check of Atlas issue 6](lab/issue6_review/README.md) reconstructs the witness reported by 555tery, checks all 4,227,201 node inequalities and brackets the base-two coefficient. The geometric and asymptotic transfer remains a separate review task.

**[Adjacent gaps and infinite prefixes](lab/persistent_gap/README.md) · study 1.0.0 · proof-checked.** If the gap between the three-term and four-term maxima stays bounded along a subsequence, one infinite three-free set achieves a lower limit of at least half the running maximum. The [paper](lab/persistent_gap/PersistentGap.pdf) and [Lean proof](lab/persistent_gap/PersistentGap.lean) connect SP-35 and SP-46, prove the shortest universal buffer and give an all-length lower estimate for every $k>4096$. The triple-versus-four gap and Erdős #142 remain open.

**[Source version](VERSION) · 12 December 2026** · [What changed](CHANGELOG.md) · [Claims and evidence](CLAIMS.md) · [Core replication](REPLICATION.md) · [Torus replay](docs/TORUS_REPLAY.md)

Erdős #142 asks for an asymptotic formula for the largest size of a progression-free subset of an interval. The question remains open. See the [17 December 4c comparison](docs/FOUR_C_20261217.md) for the reported rates and the signed endpoint check. The [seven-grid theorem](lab/torus7/Main.lean) gives an exact finite maximum of 19. The [three-fibre computation](lab/torus55/README.md) and translation averaging give the area bound $18/49$. See the [paper](lab/torus7/Torus.pdf) and the [21-angle audit](lab/torus7/Roadmap.md).

The standalone Lean core has 132 audited theorems in 24 modules. The torus project uses Mathlib and a compiled LRAT checker. Its separate dependency reports and C++ calculations are outside that core count.

[Research guide](docs/RESEARCH_GUIDE.md) · [Prefix and gap guide](PREFIX_AND_GAP.md) · [SP-35 with one analytic input](lab/adjacent_agreement/README.md) · [Interval growth bounds](lab/SP34.md) · [Joint Lean proof](lab/growth_bridge/README.md) · [Sharpness question](https://github.com/0thernes/erdos-142-atlas/issues/7) · [Replication](REPLICATION.md) · [Latest published release](https://github.com/0thernes/erdos-142-frontier-dossier/releases/latest) · [Atlas](https://github.com/0thernes/erdos-142-atlas)

Start with [the finite five-term construction](lab/scale_stability/FiveTerms.pdf) or [the slow variation criterion](lab/scale_stability/Stability.pdf). The [proof directory](lab/scale_stability/README.md) separates Lean theorems from the asymptotic estimates derived in the papers. The historical 132-theorem audit counts the original core. Each additional study has its own evidence and dependencies. The asymptotic formula for Erdős #142 remains open.

<details>
<summary>Individual studies, proofs and research updates for December 2026</summary>

**Distribution for sublinear partitions · 12 December 2026 · derived.** For every $2\le H=o(k)$, the worst total variation and Pearson divergence of an extremizer across at most $H$ arithmetic progressions are each asymptotic to $1/k$. The [one-prime proof](lab/prime_windows/README.md) extends the [earlier total variation range](lab/uniform_variation/README.md) and controls very short cells. [Paper](lab/prime_windows/PrimeWindows.pdf) · [Lean 4](lab/prime_windows/PrimeWindows.lean) · [Exact checks](lab/prime_windows/check.json)

**Distribution across progressions · 12 December 2026.** Among all interval lengths, all extremizers and partitions into at most $H$ arithmetic progressions, the worst total variation between the two cell distributions is asymptotic to $1/k$ for $2\le H=o(k/\log k)$. The [finite bounds](lab/uniform_variation/UniformVariation.lean) are proof-checked. The [paper](lab/uniform_variation/variation.pdf) derives the limit as $k$ grows using the prime number theorem. [Tests and proof scope](lab/uniform_variation/README.md).

**Interval splits · 12 December 2026 · proof-checked.** For every $k\ge3$, the sum of the worst relative split losses over any block of dyadic scales lies between the logarithmic density drop $\Delta$ and $8+14\Delta$. [Lean also proves](lab/dyadic_splits/Interval.lean) that the Angle 28 three-scale test at powers of two suffices for full doubling. The test itself and Erdős #142 remain open. [Preprint](lab/dyadic_splits/paper.pdf) · [Proofs and replay](lab/dyadic_splits/README.md) · [Audit of items 8–28](lab/dyadic_splits/STATUS.md)

**12 December 2026 · Triangular weights · proof-checked.** A [finite inverse and six Lean modules](lab/triangle_criterion/README.md) show that $r_k(2n)\sim2r_k(n)$ exactly when the optimum with weights $2n-1-2x$ is asymptotic to $n r_k(n)$. At $k=3,n=9$ every weighted optimizer has four points and every largest set has five. The [paper](lab/triangle_criterion/paper.pdf) also gives an unconditional sum bound and a joint counting test. D2, E1 and Erdős #142 remain open.

**Repeated squaring · 12 December 2026 · proof-checked.** Sampling the normalized three-term logarithmic deficit at $N=2^{b2^j}$ retains at least 0.7507322285142 of its global limsup for each positive integer $b$. The exact factor is sharp for nonnegative nondecreasing subadditive sequences. The sign of the limsup and the asymptotic formula remain open. [Paper](lab/dyadic_sampling/Sampling.pdf) · [Standalone Lean proof](lab/dyadic_sampling/Sampling.lean) · [Replay](lab/dyadic_sampling/README.md) · [Roadmap update](lab/dyadic_sampling/roadmap-update.md)

**[A power residual for progression-free sets](lab/power_residual/README.md) · proof-checked.** For fixed k ≥ 3 and d ≥ 0, put F(n) = log(n/rₖ(n)) + d log log n. The limit 12F(n) − 3F(n⁴) − 2F(n⁹) → L is equivalent to rₖ(n) ∼ n (log n)ᵈ exp(−C√(log n) − L/7) for some C ≥ 0. Convergence of the signed averages also suffices. A tail error of e in the first statement costs at most e/7 in log scale. The [Lean proof](lab/power_residual/MeanCriterion.lean) starts with the finite interval definition. The [paper](lab/power_residual/Residual.pdf) uses published estimates to exclude this shape for k ≥ 5. Convergence for k = 3, 4 and Erdős #142 remain open.

**Sharp density variation · proof-checked.** As $k\to\infty$, the worst relative loss at doubling over all interval lengths is asymptotic to $1/k$. [The revised paper](lab/scale_limits/GrowthII.pdf) and [Lean proof](lab/scale_limits/Sharp.lean) cover the prime number theorem input, real suprema and limits. The fixed-$k$ formula in Erdős #142 remains open. [Replay and dependencies](lab/scale_limits/README.md) · [Audit of items 8–28](lab/scale_growth/ROADMAP_08_28.md).

**Growing intervals.** For integer $C(k)\ge2$ with $C(k)^2\log k=o(k)$, the worst relative density loss over $X\le C(k)N$ is asymptotic to $1/k$. A two-prime argument verifies the growing range in Lean. [Paper](lab/growing_windows/Growing.pdf) · [Theorem](lab/growing_windows/Growing.lean) · [Range, prior work and replay](lab/growing_windows/README.md).

**Wider growing intervals.** For every integer budget $C(k)$ eventually at least two with $C(k)\log k=o(k)$, the supremum of the relative density loss over $X\le C(k)N$ is asymptotic to $1/k$. Lean derives a reciprocal grid from a fixed-width prime count and includes incomplete blocks. [Paper](lab/wide_windows/Wide.pdf) · [Theorem](lab/wide_windows/Wide.lean) · [Reproduction](lab/wide_windows/README.md).

**Two-state tower · 12 December 2026 · computer-assisted.** [Signed curvature bounds](lab/two_sided_tower/README.md) put the growth rate of Pokulevskii’s fixed operator between 0.580509649939320 and 0.580509661883028. The [paper](lab/two_sided_tower/Enclosure.pdf) separates this estimate from the conditional application to integer sets. [Lean](lab/two_sided_tower/NormGrowth.lean) checks the abstract growth comparison.

**[Sharp copy threshold](lab/sharp_copies/README.md) · 17 December 2026.** For the quarter-size product inequality, $B\delta\ge128r/9$ suffices and the uniform coefficient is sharp. Lean checks the block estimates and limiting obstruction. The [paper](lab/sharp_copies/SharpCopies.pdf) connects them to Boolean moments and derives the conditional $pN/9$ bound on the original domain.

**[Signed products and exact layers](lab/sharp_copies_product/README.md) · proof-checked.** For a normalized signed Boolean weight positive on squares through degree $2r$, the [product proof](lab/sharp_copies_product/ProductLayer.pdf) now derives the block estimates, including zero-norm cases, and gives an exact-size order-$r$ witness on the disjoint union when $9B\delta\ge128r$ and $2r\le m\le B\delta n/4$.

**Exact cardinality · 12 December 2026.** [Lean checks the finite transfer](lab/exact_cardinality/README.md) from a size inequality to exact-size moments. The [paper](lab/exact_cardinality/ExactSize.pdf) gives a fixed-order density equivalence and a conditional bound on the original vertex set. The [21-item review](lab/exact_cardinality/CAMPAIGN.md) records what remains open. These results concern relaxations. Erdős #142 remains open.

[Core reproduction report](notes/CORE_REPLAY_2026_12_12.md) · 132 audited Lean declarations, 45 stored LRAT proofs replayed, 110 regenerated and compared. The nine Mathlib modules in the [exact cardinality package](lab/exact_cardinality/README.md) have a separate replay.

**Interval growth · 12 December 2026 · proof-checked.** For every $k\ge3$, $137r_k(2N)\ge160r_k(N)$. A [second bound](lab/interval_growth/paper.pdf) gives uniform positive relative growth at an explicit dilation just below the golden ratio. [Standalone Lean proof](lab/interval_growth/IntervalGrowth.lean) · [Reproduction](lab/interval_growth/README.md) · [Evidence and remaining work for angles 8–28](lab/interval_growth/ROADMAP-08-28.md). The asymptotic formula remains open.

**Joint defect profiles · 12 December 2026.** On one set containing arbitrarily late power intervals the defect exponents converge for all fixed progression lengths. A separate argument gives one index from 3 to 4096 with persistent ratio decay on neighborhoods whose centers have upper double logarithmic density at least 7/26611. Lean checks the integer reductions. The density conclusion is derived and unrefereed. Erdős #142 remains open. [Paper](lab/power_profiles/Profiles.pdf) · [Proofs and checks](lab/power_profiles/README.md) · [Evidence audit for items 8–28](lab/power_profiles/ROADMAP.md) · [Archived source](https://archive.softwareheritage.org/browse/directory/89ea1c9ef569423a1004ad287c924b82eae79126/) · [Least future gap and extended Lean verification](lab/profile_supplement/README.md)

**Dyadic oscillation · 12 December 2026 · proof-checked.** The [paper](lab/dyadic_regularity/paper.pdf) compares total shell oscillation with endpoint log loss and bounds all shorter lengths simultaneously off a sparse set of shells. [Lean proofs and checks](lab/dyadic_regularity/README.md) · [21 roadmap targets](lab/dyadic_regularity/ROADMAP.md). [Dossier v2.2.0 DOI](https://doi.org/10.5281/zenodo.25120448) · [Verified archive identifiers](docs/DYADIC_REGULARITY_CITATION.md). An asymptotic formula for Erdős #142 remains open.

**12 December 2026 · Arithmetic partitions.** The [quadratic concentration theorem](notes/ARITHMETIC_PARTITIONS.md) gives a uniform sum over whole ranges of lengths. It leaves the pointwise asymptotic for Erdős #142 open.

**Exact triple cutoff · 17 December 2026.** Three separate pair extensions [determine the full-cost degrees](lab/triple_cutoff/Matching.lean). The [Lean proof](lab/triple_cutoff/TripleCutoff.lean) bounds the upper limit of the reciprocal-density error by 17/8 with Roth's theorem included. This strengthens the [earlier comparison](lab/edge_pairs/README.md). [Paper and checks](lab/triple_cutoff/README.md) · [Open zero-limit question](https://github.com/0thernes/erdos-142-atlas/issues/10). [Endpoint averaging](lab/triple_endpoint/README.md) bounds the lower limit by 1. A [two-gap criterion](lab/triple_nearby/README.md) characterizes convergence to zero.

**Exact positivity order · proof-checked.** One signed functional respects every monomial bound and every identity of progression-free sets. It violates a localizing inequality and passes the square test exactly at orders below t + ⌈k/2⌉. The general construction now has a [Lean proof and replay](lab/edge_moments/README.md) and a [three-page supplement](lab/edge_moments/ExactOrder.pdf). The optimal cardinality comparison remains open.

**Sharp localizing degrees · 12 December 2026.** For a forbidden progression of length k, a test of degree t can require row degree t + ⌈k/2⌉. One consecutive progression realizes the full cost through an explicit range asymptotic to the maximum size of a progression-free set. [Paper and Lean proofs](lab/edge_transfer/README.md) · [Audit of items 8–28](lab/edge_transfer/Roadmap.md) · [Verified Dossier DOI and study SWHID](docs/EDGE_TRANSFER_CITATION.md). The numerical asymptotic formula remains open.

**Item 26 · exchange bounds, 12 December 2026.** A single replacement saves one progression and improves the corrected lower bound. It also reduces the actual count from 125 to 124 and the number of maximum sets from seven to four. [Proof, repeated construction and limits](notes/ENTROPY_TRANSFER.md#when-fewer-progressions-give-fewer-independent-sets).

**Item 26 · proof-checked finite theorem.** The [sharp avoidance bound and equality cases](notes/ENTROPY_TRANSFER.md#sharp-avoidance-and-equality) give a factor of 50/49 per required vertex deletion for triples at sampling probability one half. The general Lean bound depends on the sampling probability. SP-43 and Erdős #142 remain open.

**Angle 26 · 11 December 2026 · paper-only.** [SP-42 and SP-43](notes/ENTROPY_TRANSFER.md) connect random sampling with sharp counting. For triples the draft improves the relative error of the degree restriction from an inverse cube root to an inverse square root, up to subpolynomial factors. The exact test through length 20 leaves SP-43 and Erdős #142 open.

**Roadmap 28 · Doubling losses.** The [countermodel and three-scale test](lab/angle28/README.md) separate a leading constant from a relative formula. Lean verifies the full interval of limiting log losses for the rounded model and an exact local criterion under uniform growth. The [paper](lab/angle28/Doubling.pdf) gives a separate Fekete counterexample. The local inequality for `r_k` remains open.

**11 December 2026 · Bounded differences.** [Angle 17](lab/dflow17/README.md) gives the exact six-term density $58/89$ at cutoff 11, the unique periodic orbit and the sharp all-length bound $89m\le58n+464$. The next cutoff has upper bound $154/237$. For three, four and five terms the unrestricted ranges remain open. [Working paper](lab/dflow17/cutoff89.pdf) · [Lean reduction](lab/dflow17/DFlow17.lean) · [Replay](lab/dflow17/replay.py). The enumeration is computer-assisted and separate from the original 132-theorem count. Erdős #142 remains open.

[![CI](https://img.shields.io/github/actions/workflow/status/0thernes/erdos-142-frontier-dossier/ci.yml?branch=main&label=CI%20%28Lean%2BRust%2BPython%2BWin%29)](https://github.com/0thernes/erdos-142-frontier-dossier/actions)
[![Lean 4.35.0](https://img.shields.io/badge/Lean%204.35.0-132%2F132%20theorems%20%28zero%20Mathlib%29-2a9d8f)](lean/VerifyAxioms.lean)
[![License](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-1b4965)](LICENSE)
[![Status](https://img.shields.io/badge/Project%20Status-Active%20%28Erd%C5%91s%20%23142%20OPEN%29-e9c46a)](LIMITATIONS.md)
[![SWH](https://img.shields.io/badge/Software%20Heritage-Archived-blue)](https://archive.softwareheritage.org/api/1/origin/save/2719852/)

**Angle 21 · Five-term progressions in the Heisenberg group · 11 December 2026.** The maximum is **70** in both H₅ and affine three-space over 𝔽₅. The [paper](lab/h5_five/paper.pdf) rules out 54-point line blockers by a plane count and two exhaustive searches. [Code, Lean checks and results](lab/h5_five/README.md) distinguish the computer-assisted upper bound from the kernel-checked witness and incidence arithmetic. This finite result leaves Erdős #142 open.

**Missing fibres and exact cutoffs · 12 December 2026.** [Supplement](lab/fibre_growth/Fibres.pdf) · [Proofs and tests](lab/fibre_growth/README.md). A reducible set of size $m<q^a$ in $d=a+b$ coordinates over an odd-order abelian group of size $q>1$ gives $m^3+2^b$ points in triple dimension for $a≥1$. Lean also verifies strict nonattainment for the enlarged cube and excludes two exact cutoffs in one doubling interval for arbitrary periods. Independent review is pending. Erdős #142 remains open.

**12 December 2026 · Strict growth and window deficits.** The [cube construction](lab/strict_cube/README.md) answers [Elsholtz and Roth, Remark 7.4](https://arxiv.org/pdf/2611.40206v1#page=26) for odd primes. A reducible set of size m gives m³ + 1 points in three times the dimension. Lean verifies strict nonattainment of progression-free capacity. The [interval study](lab/period_transfer/README.md) proves that an exact match at cutoff D forces a plateau through 2D and excludes a second match in that range. [Review of all 21 angles](lab/roadmap_review/ROADMAP-08-28.md). Both papers await external review. Erdős #142 remains open.

**Angle 23 · 11 December 2026.** The [finite verification](lab/angle23/README.md) gives all 42 exact cutoff-doubling ratios and bounds the next drop between 1/30 and 2/35. A self-contained Lean proof checks the known interval maxima through N = 59. [Research note](lab/angle23/angle23.pdf) · [Exact data](lab/angle23/doubling.csv). Erdős #142 remains open.

**Angle 14 · 11 December 2026.** For the three-term progression relaxation on intervals, [two exact lower checks and a Lean upper certificate](lab/sa3-angle14/README.md) give **952/2475 ≤ lim SA₃(H₃(N))/N ≤ 7776/20165**. The proposed interval value 8/21 is refuted. The remaining gap is about 0.000972182. The exact limit and Erdős #142 remain open. [Paper](lab/sa3-angle14/paper.pdf)

**SP-34 · A numerical gain at five thirds (proof-checked).** If k ≥ 3 and 5 N ≤ 3 X, then 133 rₖ(N) ≤ 132 rₖ(X). The [paper](lab/five_thirds/Envelope.pdf) proves that linear interpolation preserves subadditivity and the two-block inequality. The [Lean proof](lab/five_thirds/Envelope.lean) verifies the comparison at every scale using [29 weighted inequalities](lab/five_thirds/README.md).

**SP-34 · Uniform doubling (12 December 2026, proof-checked).** For all k ≥ 3 and N ≥ 1, the maximum size of a progression-free set grows by a factor of at least 15/14 from N to 2N. The [paper](lab/uniform_doubling/Doubling.pdf) and [Lean proof](lab/uniform_doubling/Doubling.lean) give [seven dilation bounds](lab/uniform_doubling/README.md) with no minimum scale. The [audit of targets 8–28](lab/uniform_doubling/coverage8-28.md) separates closed finite questions from the open asymptotic problem.

**Attack 25 · Slow variation and exceptional cutoffs.** The [working paper](lab/exceptional_cutoffs/cutoffs.pdf) proves `β₃(3D+2) ≥ (2/3)β₃(D)` for every positive cutoff, with equality at D = 2. A persistent doubling loss would require long intervals of exceptional cutoffs. [Lean checks and 45 comparisons](lab/exceptional_cutoffs/README.md) accompany the argument. Slow variation and pointwise comparison remain open.

**Adjacent ratios · 11 December 2026.** For one fixed $3\le j\le4096$, the ratio $r_j(n)/r_{j+1}(n)$ tends to zero on a set of upper natural and upper logarithmic density one. The range $3\le j\le64$ uses Raghavan’s preprint. The numerical index and the all-length limit remain open. [Proof and scope](lab/adjacent_windows/README.md) · [Paper](lab/adjacent_windows/paper.pdf) · [Lean](lab/adjacent_windows/Windows.lean)

**Angle 16 · 11 December 2026.** The [shortest interval separation](lab/angle16/README.md) occurs at eight sites. Lean proves level three equals 4 while positive level two reaches 4.00304. The [note](lab/angle16/angle16.pdf) also gives computer-assisted cyclic gaps at orders 23 and 29. Closing the two cyclic Lean checker hypotheses remains open.

**Cap-set constant 4a · 11 December 2026.** The [32-step rule](lab/capacity32/README.md) gives a candidate Λ > 2.22965686417 under Lu’s filling hypotheses. The [paper](lab/capacity32/paper.pdf) and [exact verifier](lab/capacity32/verify_walk.py) separate the finite checks from the asymptotic argument. This is a result in 𝔽₃ⁿ. Erdős #142 remains open.

**Item 26 · Distance to a matching, 17 December 2026.** The [proof-checked upper bound](notes/entropy-distance.md) now gives $(2+\sqrt{22})/7$ per necessary deletion for triples. The proof optimizes the branching test. The optimal universal factor and E1 remain open.

**Item 26 · Counting progression-free subsets, 11 December 2026.** The [entropy addendum](notes/entropy-e1.md) explains the exact factor 46/49 for overlapping triples, gives finite comparisons and links to the Atlas proof. The all-length question remains open.

**Item 12 · Fourier mixtures, December 11, 2026 (paper-only).** The [proof draft](lab/lasserre_fourier/FourierLasserre.pdf) argues that the order-three Boolean moment relaxation for three-term progressions has linear value, with a bound for every fixed order. [Five Lean modules and an exact finite test](lab/lasserre_fourier/README.md) cover parts of the proof. The full construction awaits formalization and external review. Erdős #142 remains open.

**Five-term construction and stability · 12 December 2026.** [Two papers and reproducible proofs](lab/scale_stability/README.md) give a finite lower bound on r₅(N) including the counting step in Lean and a criterion for slow variation for each k ≥ 3. The [five-term paper](lab/scale_stability/FiveTerms.pdf) derives a binary coefficient of 5.419597. The [stability paper](lab/scale_stability/Stability.pdf) relates the distribution of nearly largest sets to dyadic losses. The asymptotic equivalent remains open. [Roadmap 8–28 evidence](lab/scale_stability/audit.md).

**P11 · 11 December 2026.** The [staircase experiment](lab/p11_staircase/README.md) covers k = 3 through 16. The [research draft](lab/p11_staircase/paper.pdf) derives a five-term binary coefficient of 5.517446 (rounded) against O’Bryant’s 6. Lean checks the finite exclusion and a four-term obstruction. Averaging and asymptotics remain paper-only. The optimal exponent is open.

**Interval Lasserre · 11 December 2026.** The [angle 13 certificates](lab/interval_l2_13/README.md) give L₂(H₃(17)) = 8 and identify the optimal face as the simplex on 43 eight-sets. The [paper](lab/interval_l2_13/interval.pdf) proves 384/2687 ≤ lim L₂(H₃(N))/N < 0.27624251. These computer-assisted results leave the exact limit and Erdős #142 open.

**Attack 18 · Finite exclusions (computer-assisted).** Any progression-free 44-set in [212] must have at most 19 unordered pairs of distinct points at each sum. Any progression-free 65-set in [365] must meet the 64-point ternary seed in at most 50 points. This requires at least 14 deletions and 15 additions. The [Atlas study](https://github.com/0thernes/erdos-142-atlas/tree/bdea45d548f2d526342dff329b92fcb0a1bcdc90/lab/attack18) includes matching C++ and Rust counts at deletion budgets 12 and 13. Both existence questions remain open here. [Searches and replay](lab/attack18/README.md) · [Paper](lab/attack18/Attack18.pdf)

**Angle 22 · 12 December 2026.** [Exposed coefficients and local limits](lab/stride_centers/Exposed.pdf) counts the centers failing any chord, including unequal endpoint distances. The [Lean certificate theorem](lab/stride_centers/Center.lean) is finite. The progression-free application and the local Gaussian limit for almost every fixed activity at typical lengths are paper-only. [Reproduction](lab/stride_centers/README.md) and [review of items 8–28](lab/stride_centers/CAMPAIGN.md). The interval asymptotic remains open.

**Angle 22 · Adjacent coefficients (December 2026).** The [paper](lab/adjacent_coefficients/Bulk.pdf) gives a two-sided estimate for consecutive sizes and strict log-concavity at large strides for every fixed progression length on a set of logarithmic density one. [Lean checks](lab/adjacent_coefficients/README.md) cover the finite lower bound for triples, two upper estimates and the separated-stride implication. General asymptotic statements are paper-only. Universal unimodality, infinitely many unit-stride failures and Erdős #142 remain open.

**Problem 22 · 11 December 2026.** The [coefficient audit](lab/interval_shape/README.md) finds unimodality through 80 and six negative minors, each at the top. The separate failure at 104 concerns the top triple. The [research note](lab/interval_shape/shape.pdf) gives initial log-concavity and upper-tail descent results. Infinitude and global unimodality remain open. The [four Lean files](lab/interval_shape/axioms.txt) are a separate audit outside the numbered theorem count.

**Atlas issue 6 · computer-assisted.** The [two-state arithmetic review](lab/behrend_issue6_exact/README.md) checks all 4,227,201 nodal inequalities with unrounded endpoints. The reported integer bound remains under review. This construction uses a different state space from the signed affine kernels.

**Signed Behrend kernels · proof-checked.** The [Lean companion](lab/behrend_signed_radius/README.md) proves the sharp common weight 5/4 and the joint spectral radius 1/2 for the signed integral kernels. The [three-page note](lab/behrend_signed_radius/radius.pdf) explains the operator norm and scope. Integer transfer remains open.

**Behrend depth limit · 12 December 2026.** The [common norm and finite search](lab/behrend_depth_limit/README.md) bound the gain over the best depth-K rate by (125/84)(25/28)ᴷ in the specified continuous model. At K = 248 the loss is below 10⁻¹². The [proof and formal scope](lab/behrend_depth_limit/joint.pdf) leave the optimized value and Erdős #142 open. [Roadmap evidence, items 8–28](lab/behrend_depth_limit/LANES.md). [Zenodo 1.0.0](https://doi.org/10.5281/zenodo.25120437) · [All versions](https://doi.org/10.5281/zenodo.25120436) · [Software Heritage](https://archive.softwareheritage.org/swh:1:dir:5101d9a75e8ce2205771a68d7677f40cbfd284d8/).

**Behrend 4c · 11 December 2026.** The [five-stage certificate](lab/behrend_depth5/README.md) verifies λ = 0.5603029833 for a continuous tower recurrence. The [paper](lab/behrend_depth5/depth-five.pdf) derives a base-two coefficient below 2.585685086402 conditional on the geometric lifts. The exponent remains 1/2 and Erdős #142 remains open.

The [six-stage comparison and Green–Wolf transfer](notes/BEHREND_4C.md) add a lower witness at λ = 0.5603029834 and an upper witness for Kawane’s specific cuts. The [two-sided check](lab/behrend_depth5/COMPARISON.md) caps the five-stage rate at 0.560302983399. This separates the two fixed schedules by at least 10⁻¹². The application to integers remains conditional.

</details>

Zero-Mathlib Lean 4.35.0 formalizations (**`132` audited theorems** across `24` modules, `lake build --wfail` + `leanchecker`-verified, **`51/132` completely free of `Classical.choice`**, `0` forbidden axioms, with Waves 1–8 `67/67` and Waves 10–11 chained modules additionally 5-independent-kernel certified), **6-family Verified-LRAT SAT proof suite** (110 SAT records, 45 stored proof pairs + zero-dependency pure-Python RUP/RAT checker + `6/6` `SB38` negative-control tamper rejections), tri-verified `#![forbid(unsafe_code)]` Rust 1.94.1, GCC 16 C++20/OpenMP/BMI2 ASM & Zig 0.17 `ReleaseSafe` bounded-difference density certificates ($k=3$ through $D=84$ and $k=4$ for $27\le D\le34$), **14/14 zero-float $\mathrm{SA}_{R2}$ certificates** ($N=16..19$ & $N=26..30,32,34,36,38,40$ down to `94,340,413/200,000,000 = 0.471702065`), gap-free double-verified $N=1..100$ top-tail log-concavity map + **bit-for-bit double-verified 4th failure at $N=104$** (C++20/OpenMP RTL vs. Zig `ReleaseSafe` LTR), Tsotchke 27-repository bridge (compiled `eshkol` Elsholtz–Roth 2026 AD, native 16-qubit `libquantumsim.dll`, QGTL/MBL, pre-registered 480-trial Intel `RDSEED` + Moonlab vs. PRNG null study, SpinNN RBM), multi-format White Paper **`v2.1.0`** (`.md`, Tectonic-clean AMS-LaTeX `.tex`, `.html`, `.pdf`), and exhaustive forensic audits for **Erdős Problem #142** (\$10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)  
**Maintenance Status:** Active (`repostatus.org/badges/latest/active`) · Standalone research repository ([current version](VERSION)) · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

**Item 20 · proof-checked.** For the minimum size $s_k(N)$ of a maximal progression-free set, the lower exponents are $12/23$ for $k=4$, $10/19$ for $k=5$, and $4/7$ for all $k\ge6$. Lean 4.35.0 checks all three exponents. The sharper constants in the entropy proof are paper-only. Matching upper bounds and the asymptotic formula for $r_k(N)$ remain open. [Paper](lab/saturation_powers/Saturation.pdf) · [Lean proofs and replay](lab/saturation_powers/README.md)

**SP-46 · proof-checked.** A single infinite 3-AP-free set can preserve any legal finite prefix and attain every normalized cluster value in $[0,1]$ along each member of a prescribed countable family of unbounded length sets. A separate construction has at least $r_3(N)/4$ points at every length and liminf exactly $1/4$ relative to $r_3(N)$. The optimal liminf and Erdős #142 remain open. [Paper](lab/prefix_profiles/Prefixes.pdf) · [Source and replay](lab/prefix_profiles/README.md)

**17 December 2026 · [Nine-term saturation](lab/nine_slots) · proof-checked.** An inclusion-maximal nine-term progression-free set of size $m$ in an interval of $N$ integers satisfies $(N+4m)^{27}\le 5^{27}m^{47}$. The proof handles a missing midpoint with a walk of seven pairs. The stronger exponent $7/12$ remains open in [issue 10](https://github.com/0thernes/erdos-142-frontier-dossier/issues/10).

**17 December 2026 · [Signed projections](lab/signed_slots) · proof-checked.** Every inclusion-maximal set of size $m$ without a progression of length $k$ in an interval of size $N$ satisfies $(N+2m)^{14} \le 3^{14}m^{24}$ for $k \ge 10$. For $k \ge 16$ this improves to $m \ge N^{7/12}$. The next two single-class thresholds are 36 and 76. The asymptotic maximum in Erdős #142 remains open.

**12 December 2026 · Progression saturation and dyadic losses.** For every inclusion-maximal k-AP-free set of size m in an interval of length N, Lean proves **m ≥ N^(7/12) for k ≥ 20**, with further exponents 24/41 at k ≥ 44 and 41/70 at k ≥ 92. [The saturation paper](lab/scale_windows/Slots.pdf) gives bounds starting at k = 12. The [finite inverse theorem](lab/scale_windows/Product.lean) connects progression counts to losses of extremal density. Its [counting consequences](lab/scale_windows/Windows.pdf) are paper arguments. The asymptotic formula for the maximum remains open. [Proofs and tests](lab/scale_windows/README.md) · [21-item evidence audit](lab/scale_windows/AUDIT.md)

**SP-35 · derived.** For some fixed $3\le k\le4096$, the gap $r_{k+1}(N)-r_k(N)$ tends to infinity through all lengths. Lean checks the deduction from explicit Kelley–Meka and O’Bryant estimates. Those published inputs are external. The index, full ratio separation and the asymptotic equivalent in Erdős #142 remain undetermined here. [Paper](lab/adjacent_persistence/Gaps.pdf) · [Source and replay](lab/adjacent_persistence/README.md)

## Standalone Multi-Format White Paper (`paper/`)

- **[`paper/NEON4_ERDOS142_WHITE_PAPER.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER.pdf)** — Multi-format publication PDF (`v2.1.0`, Waves 1–11 + Tsotchke 27-Repo Bridge + **132-theorem Zero-Mathlib Lean** + **110-proof Verified-LRAT SAT** + tri-verified D-flow certificates + 14 zero-float `SA_R2` certificates + full errata closure) with all **6** embedded figures, `raw LaTeX leaks=0`, `0` base64 hits, and **132 verbatim `#print axioms` lines**.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.html`](paper/NEON4_ERDOS142_WHITE_PAPER.html)** — Canonical Markdown and offline self-contained HTML.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.tex`](paper/NEON4_ERDOS142_WHITE_PAPER.tex)** — Compiled Tectonic AMS-LaTeX (`amsart`) journal preprint PDF (`0` errors, `0` overfull hboxes, MSC 2020, proof mechanisms, Statement-Fidelity table & 19-entry bibliography).

---

## Headline Verified Results (`v2.1.0`, Waves 1–11)

- **Wave 11 Unified Seal (`v2.1.0`): `132`-Theorem Zero-Mathlib Lean Closure (`24` Modules, `51/132` Zero `Classical.choice`), Tri-Verified D-Flow Certificates Through `D = 84`, `14/14` `SA_R2` Certificates Through `N = 40`, & Exotic-Toolchain Null Study (`C50`–`C64`):**
  - **`K6RothEscape.lean` (`9` newly audited theorems, `C62`):** Self-contained zero-Mathlib Lean 4.35.0 closure of the complete exact 6-term bounded-difference ladder $\beta_6(1)=5/6$, $\beta_6(2..4)=4/5$, **$\beta_6(5)=11/15$** (`1,343`-state closed BST + period-30 Roth escape `22/30`), **$\beta_6(6)=5/7$** (`3,424`-state closed BST + cyclic period-7), unconditional all-period globally 6-AP-free cyclic ceiling $\max_{P \ge 6} |A|/P = 5/7$, exact higher-$k$ Roth-escape margin **`11/15 - 5/7 = 2/105`** (`k6_d5_roth_escape`), plus kernel verification of the CaDiCaL-discovered `k=6, D=7` period-50 escape `34/50 = 17/25 > 2/3` (`resK6D7_has_step8_ap` strictly `[propext, Quot.sound]`).
  - **Tri-Verified Compressed Binary D-Flow Certificates Through `D = 84` (`C57`, `C63`):** `#![forbid(unsafe_code)]` Rust verifier (`rust/verify_dflow_cert.rs`, live in CI), Zig 0.17 `ReleaseSafe` verifier (`tsotchke-bridge/verify_dflow_cert.zig`), and C++20/OpenMP/BMI2 ASM solver (`dflow_checkpoint_omp_asm.cpp`) independently verify all four compressed binary certificates archived right in `tsotchke-bridge/results/`: `cutoff52_k3_14_65.ap3` ($\beta_3(52..64)=14/65$, `+466`, `208.6M` transitions), `cutoff65_k3_14_69.ap3w` ($\beta_3(65..68)=14/69$, `+530`, `3.788B` transitions), `cutoff69_k3_1_5.ap3w` ($\beta_3(69..84)=1/5$, `+39`, `5.878B` transitions), and `cutoff27_k4_2_5.ap4` ($\beta_4(27..34)=2/5$, `+32`, `2.365B` transitions), paired with `5/9 <= beta_5(25..26) <= 3/5` and exact $\beta_6(7..10)$ + [the later exact value $\beta_6(11)=58/89$](lab/dflow17/README.md), replacing the interval in C58.
  - **`14/14` Zero-Float `SA_R2` Dual Certificates Through `N = 40` + Asymptotic `Q6`/`Q7` Closure (`C59`, `C63`):** `lab/verify_sa_round2_certs.py --require-below-half` verifies all 14 zero-float integer certificates (`N=16..19` and `N=26..30,32,34,36,38,40`, tightening finite-$N$ rational duals to **`SA_R2(40)/40 <= 94,340,413/200,000,000 = 0.471702065`**), complementing the companion atlas's zero-gap 2D Følner closure of `Q6` ($\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ in `SA2ExactLimit.lean`) and all-round linear Sherali–Adams barrier $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$ (`Q7` linear half + Erratum `E34`; Lasserre/SDP `Q7` remains open).
  - **`HeisenbergH5.lean` (Q13, C50).** Lean proves the coordinate map, a 42-point witness and a necessary condition on every 43-point set. The upper bound uses the external plane searches via `no_43_ge11` and `no_43_eq10`. [Proof scope and errata](paper/CORRECTIONS-2026-12-17.md).
  - **`Order64Abelian.lean`, `Exponent4GroupBound.lean`, `Z4RankObstruction.lean`, `Extraspecial3APEscape.lean`, & `ErdosSelfridgeKAP.lean` (`18` theorems, `C51`–`C56`):** Exact $\mathbb{Z}_2$-doubling law (`[propext, Quot.sound]`) + 5 exact order-64 abelian capacities (`64, 48, 40, 40, 32`); universal exponent-4 abelian bound **$2|S| \le |G| + |G[2]|$** closing $\alpha_4(\mathbb{Z}_4^3)=36$ in zero search; **infinite-dimensional sharp $\mathbb{Z}_4^n$ dichotomy** $\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality **iff** $n \in \{1,2,3\}$ and strict drop $\forall n \ge 4$ (`120 <= alpha_4(Z_4^4) <= 135`); universal extraspecial 2-group half-density escape ($\alpha_3(E_d^{\pm}) \ge |G|/2$, $\forall d \ge 1$) + order-16 non-abelian $k=3$/$k=4$ sign-flip; and general $k$-AP Erdős–Selfridge potential theorem (`[propext, Quot.sound]`), underpinning complete 4-AP Maker–Breaker classification (`13`/`17`) and unconditional $M_{\mathrm{MF}}(5) \le 28$.
  - **Gap-Free Multi-Language Top-Tail Log-Concavity Through $N=100$ + Bit-for-Bit Double-Verified 4th Failure at $N=104$ (`C60`):** Clean-room Zig 0.17 `ReleaseSafe` (ascending LTR `u128`) matches GCC 16 OpenMP (descending RTL) bit-for-bit across `N=87..100` (`PASS`) AND at the unique-extremizer palindromic crystal **$N=104$** ($r_3(104)=28$, `(76618, 268, 1)`, $268^2 = 71{,}824 < 76{,}618$, ratio **`0.937430`**, `FAIL_TOP`).
  - **Compiled Eshkol Elsholtz–Roth 2026 AD, Native C11 Moonlab `k=3..6` QGTL, & 480-Trial Controlled Intel `RDSEED` + Moonlab Null Study (`C61`, `C64`):** Native LLVM-compiled Eshkol exact AD across 8 Behrend-family landmarks (residuals $\le 2.05\times 10^{-16}$); native 16-qubit `libquantumsim.dll` (`max_diag_err <= 2.22e-16`) mapping orthogonal $d_{\mathrm{FS}}=\pi/2$ phase jumps across $k=3..6$; and pre-registered 480-trial RCT (`7.68M` SA steps, `18.65M` hardware `RDSEED` retries) yielding **`NULL_HELD_NO_ENTROPY_ADVANTAGE`** on both `[0, 64)` 3-AP (`KW p = 0.1631`) and `AG(3,5)` 4-AP (`KW p = 0.3763`).
- **Wave 9 (`v1.6.0`): `SaturationAsymptotics.lean` (`T5.17`/`E21`), `LratSoundness.lean` (6 live CaDiCaL replays + zero-TCB $W(2;3)\le 9$), `RothEscape.lean` (`P5.7`, `cap_3(Z_13..Z_19)`, higher-$k$ escapes), & `110/110` 6-Family Verified-LRAT SAT Suite (`C46`–`C49`):**
  - 110 separately regenerated CaDiCaL 2.1.2 proof and witness pairs across all 6 families (`64` dual-encoder $r_3..r_6$ up to `r_3(47), r_4(32), r_5(36), r_6(34)`, `17` saturation, `14` cyclic `A304884`, `2` van der Waerden, `4` finite-field/Heisenberg, `9` bounded-diff $f_{k,D}(n)$) + `6/6` `SB38` tamper controls (`sat/test_sat_lrat.py` `10/10` PASS).
- **Waves 7–8 (`v1.5.0`): 5-Kernel Lean (`T5.11` exact PSD onset $N=15$, `T5.10` dual, `INF1` totalizer soundness, `HigherCutoffs`), Exact $\beta_5(7..24)=16/25$, $\beta_6(5)=11/15$ (hidden period-30 Roth escape), $\beta_6(6)=5/7$, & `G7` Blindspots (`C41`–`C46`).**
- **Waves 5–6 (`v1.3.0`–`v1.4.0`): Exact $\beta_4(1..21)$ + two hidden $k=4$ Roth escapes ($27/56$, $33/70$), pure-linear $\mathrm{SA}_{R2}$ half-barrier break ($N \ge 17$, `< 0.480613` at $N=19$), compiled Eshkol AD, native `libquantumsim.dll`, QGTL/MBL GOE chaos, & pure-C SpinNN RBM (`C31`–`C40`).**
- **Waves 1–4 (`v1.0.0`–`v1.2.0`): Dual-certified $\beta_3(19..26)=8/27$ (`14.27M` states), Universal State Identity $|V(k,D)|=I_k((k-1)D)$, Opposite Erdős #142 ($k=3$ $\Theta(\sqrt{N})$ & $k=4$ $[N^{1/2}, N^{\log_5 3}]$), Three-Tier Polytope/SDP Blindness (`SoSBarrier.lean`), Exact Positional Games (Avoider–Enforcer & Waiter–Client), Formalization Audits & `Erdos142Patched.lean` Refutation, and Wave 4 External Transcript Forensic Audit (`12` errors + `12` zero-`Classical.choice` theorems on 10 unstudied variants) (`C01`–`C30`).**

---

## Round-two interval limits and sparse steps

**Three-term step budgets · proof-checked.** For the second Sherali–Adams relaxation, one fixed set of steps meets a budget at every cutoff and attains the limiting density $6/13$ if and only if the budget tends to infinity. A bounded subsequence fails even with adaptive choices. [Proof and replay](lab/sa2_step_budget/README.md) · [Paper](lab/sa2_step_budget/StepBudget.pdf) · [Roadmap audit](lab/sa2_step_budget/Roadmap.md)

**Exact endpoints for a two-state tower.** The [strip calculation](lab/strip6/README.md) evaluates 4,227,201 nodes of Pokulevskii’s witness for Deldor14’s displacement construction. The lower endpoint exceeds $0.580509644353653$. The [paper](lab/strip6/Strips.pdf) separates that calculation from the conditional integer coefficient $C<2.505367133564$ in base two.

[Three-dimensional torus](lab/torus_plane76/README.md) · Lean reduces NoPlane76 to five local tests. The external enumeration finds no simultaneous extension. The final finite exclusion remains outside Lean.

[Reducible sets on the torus](lab/torus7/README.md) · The [preprint](lab/torus7/Torus.pdf) proves $M(7,2)=19$ with a compiler-backed Lean check. Two exhaustive C++ searches exclude the fibre sizes $(18,19,19)$. The earlier bound was $163/441$. The [three-fibre exclusion](lab/torus55/README.md) improves it to $M(21,2)\le162$ and $v_2\le18/49$. The area argument is on paper. [Replay guide](docs/TORUS_REPLAY.md) · [Audit of roadmap angles 8–28](lab/torus7/Roadmap.md).

[Roadmap 24 · P9](lab/p9/README.md) gives a [paper-only derivation](lab/p9/P9.pdf) of the three-term coefficient $2^{-22}$ for $n\ge16$ at Raghavan's scale. Lean checks the finite counterexample to the literal wording of v3 Theorem 4.9 and selected numerical inequalities. The analytic repair uses balanced differences and awaits independent review. [Higher lengths](lab/p9/HigherLengths.md) separates the OpenAI paper and Lean statements and explains the obstruction at $k=65$.

[Roadmap 15](lab/sa2_sparse_steps/README.md) gives the all-length round-two interval formula and an explicit estimate using only smooth steps. The interval value $186/229$ for $k=7$ was already proved in the Atlas. The new [paper](lab/sa2_sparse_steps/IntervalRate.pdf) separates the paper-only limit argument from the proof-checked Lean reductions and the verified finite replay.

## Visual Frontier

![Wave 11 Unified Frontier Chain: D=84 Plateau, SA_R2 N=40 Corridor, Q9 N=104 Resurgence & 480-Trial RDSEED Null Study](lab/figures/neon4_wave10_frontier_chain.png)

Additional figures in `lab/figures/`:
- [`neon4_wave4_transcript_audit_25.png`](lab/figures/neon4_wave4_transcript_audit_25.png) — Wave 4 forensic audit & exact computation of 10 unstudied variants.
- [`neon4_wave3_sat4_games_sa2.png`](lab/figures/neon4_wave3_sat4_games_sa2.png) — Exact monotone $s_4(1..44)$, three-tier $\mathrm{SA}_2^{\mathrm{full}}/\mathrm{SoS}_2$ blindness, positional $k$-AP games, and 848-file audit.
- [`neon4_wave2_beta19_entropy_sat.png`](lab/figures/neon4_wave2_beta19_entropy_sat.png) — Extended $\beta_k(D)$ plateau to $D=26$, exact entropy $I_3(1..52)$, and exact $s_3(1..65)$ $\Theta(\sqrt{N})$ sandwich.
- [`neon4_opposite_and_spinglass.png`](lab/figures/neon4_opposite_and_spinglass.png) — Opposite saturation, spin-glass crystal/glass breathing & Overlap Gap Property, spatial inversion, and spectral inversion.
- [`neon4_leeyang_games_horizon.png`](lab/figures/neon4_leeyang_games_horizon.png) — Complex Lee-Yang zeros of $Z_N(z)$, Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$, exact integer Behrend Horizon, and certified Affine-$L$-Cut LP hierarchy.

---

## Repository Map

- `paper/` — Standalone multi-format White Paper **`v2.1.0`** (`NEON4_ERDOS142_WHITE_PAPER.md`, Tectonic-clean AMS-LaTeX `.tex`, `.html`, `.pdf`, `render_paper.py`, and errata notes).
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: **`132` audited theorems across `24` modules**, `0 sorry`, `0` custom axioms, **`51/132` zero-`Classical.choice`**, `lake build --wfail` + `leanchecker` verified, plus `NegativeTamperTest.lean`).
- `sat/` — **6-family Verified-LRAT SAT proof suite** (110 SAT records, 45 stored proof pairs, pure-Python `lrat_checker.py`, 45 stored `.cnf`/`.lrat` pairs and 110 receipt rows, SHA-256 receipts, and `test_sat_lrat.py` with `6/6` `SB38` negative-control tamper tests).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `verify_dflow_cert.rs`, `entropy_sat.rs`, `wave3_sat4_games.rs`, `wave4_transcript_probes.rs`).
- `tsotchke-bridge/` — GCC 16 C++20/OpenMP/BMI2 ASM solvers & Zig 0.17 `ReleaseSafe` verifiers (`cutoff52`/`65`/`69`/`27` compressed binary certificates, `N=58..104` double-verified exact top-tail log-concavity, `G7` blindspots), 5-kernel Lean audit receipts, compiled Eshkol Elsholtz–Roth 2026 AD, native `libquantumsim.dll` (`k=3..6` QGTL), 480-trial Intel `RDSEED` + Moonlab RCT, and pure-C SpinNN RBM.
- `lab/` — Exact Python probes, `SA_R2` zero-float certificate verifier (`14/14` certificates `N=16..19` & `N=26..30,32,34,36,38,40`), differential verifier (`verify_all_probes.py`), Lean generators (`gen_k6_roth_escape_lean.py`, `gen_sa2_lean_certs.py`, `hunt_roth_escapes_sat.py`), JSON/JSONL certificates (`lab/results/`), and **6** visually verified figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report (`N01`–`N38`) for `0thernes/erdos-142-atlas`.
- `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`, `WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Usage & Examples

Run the verification core with `just`. The [prefix and gap studies](PREFIX_AND_GAP.md) have separate replay commands.

```bash
# Full clean-clone reproduction (Lean 4.35.0 + Safe Rust + SAT/LRAT + Python + SHA-256)
just reproduce

# Run Build Standard v1.2.0 & Playbook v1.3 self-audit + Math Prose/LaTeX linter
python3 scripts/audit_build_standard.py
python3 scripts/lint_math_prose.py

# Check 14 exact rational SA_R2 certificates. All except N=16 are strictly below 1/2.
python3 -B lab/verify_sa_round2_certs.py --require-below-half

# Run property-based, metamorphic & mutation-killing combinatorial checks
python3 -B -m unittest lab/test_property_metamorphic_mutation.py -v
```

See [REPLICATION.md](REPLICATION.md), [docs/glossary.md](docs/glossary.md), [LIMITATIONS.md](LIMITATIONS.md), [ERRATA.md](ERRATA.md), [PREREGISTRATION.md](PREREGISTRATION.md), [docs/reviews/red-team-10-pass-review.md](docs/reviews/red-team-10-pass-review.md), [docs/STATEMENT_FIDELITY.md](docs/STATEMENT_FIDELITY.md), [docs/LITERATURE_SEARCH_LOG.md](docs/LITERATURE_SEARCH_LOG.md), [docs/LEGAL_AND_EXPORT_SCREEN.md](docs/LEGAL_AND_EXPORT_SCREEN.md), and [docs/BUILD_STANDARD_AUDIT.md](docs/BUILD_STANDARD_AUDIT.md) for complete documentation.

## Clean-Clone Quickstart

```bash
# 1. Verify all 132 Lean 4.35.0 theorems (24 modules) + independent leanchecker + negative tamper test
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
! lake env lean NegativeTamperTest.lean   # MUST fail (exit 1)
cd ..

# 2. Check 110 SAT records, replay 45 stored proof pairs and run six tamper tests
python3 -B -m unittest discover -s sat -p "test_*.py" -v

# 3. Compile & run independent zero-unsafe Rust verifiers (incl. D-flow cutoff52 208.6M transitions), tamper checks & Wave 3–4 engines
rustc -C opt-level=3 rust/verify_beta_independent.rs -o rust/verify_beta_independent
./rust/verify_beta_independent 4 7 6 11 00010110111
./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
rustc --edition=2021 -C opt-level=3 rust/verify_dflow_cert.rs -o rust/verify_dflow_cert
./rust/verify_dflow_cert tsotchke-bridge/results/cutoff52_k3_14_65.ap3
rustc -C opt-level=3 rust/entropy_sat.rs -o rust/entropy_sat
./rust/entropy_sat sat 1 16
rustc -C opt-level=3 rust/wave3_sat4_games.rs -o rust/wave3_sat4_games
./rust/wave3_sat4_games sat4 1 25
./rust/wave3_sat4_games mb 4 16 17
./rust/wave3_sat4_games ae 3 5 8
./rust/wave3_sat4_games wc 3 7 8
rustc -C opt-level=3 rust/wave4_transcript_probes.rs -o rust/wave4_transcript_probes
./rust/wave4_transcript_probes kb 1 25
./rust/wave4_transcript_probes xor 1 31
./rust/wave4_transcript_probes syndetic 1 25

# 4. Run Python differential & 14-cert SA_R2 (N=16..40) verifiers + SHA-256 manifest audit
python3 lab/verify_all_probes.py
python3 lab/verify_sa_round2_certs.py --require-below-half
sha256sum -c CHECKSUMS.sha256
```

---

## Honest Boundaries & AI-Use Disclosure

- Erdős Problem #142 remains **OPEN**. No claim of a proof or asymptotic formula for $r_k(N)$ is made.
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems (`132/132`, `0` forbidden axioms) are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, AD/ED/DLL metrics, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, handle `0thernes`) using live local Lean/Rust/Zig/C++/Eshkol/Python execution. Not peer reviewed.
