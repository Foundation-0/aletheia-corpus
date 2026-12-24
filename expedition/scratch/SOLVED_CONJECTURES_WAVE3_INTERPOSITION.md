# `1337isnot1337/solved-conjectures` Wave 3 — Full Excavation, Operator Map & Turn-0 Interposition (2026-12-13)

> **Scope & Epistemic Hygiene (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22b`, `SOP-23`, `SOP-27`, `SOP-28`):** Strictly READ-ONLY excavation of `1337isnot1337/solved-conjectures` since prior watermark (`Portal 597`: `main@91afc9d1`, `research@49aeaa03`). All 58 newly added `results/*` packages except Lean-verified `ruzsa-uniform-progressions` (`#2058`) and `fernandes-two-token-chromatic` (`#2012`) carry **`Law-4: N0`** prose/author-audited status under the owner's verification waiver (`#156`, through `2026-12-18T19:46Z`). Zero vocabulary smuggling (`Law 5`): non-isomorphic pillars are explicitly pruned as `LAW5_NO_FORCED_BRIDGE`.

---

## 1. Exact Watermarks, Branch/PR Delta & Author-Graph Check (`SOP-9`, `SOP-10`, `SOP-18`)

| Surface | Prior Watermark (`Portal 597`) | New Watermark (`2026-12-13T22:16:40Z`) | Exact Delta |
| :--- | :--- | :--- | :--- |
| `origin/main` | `91afc9d1` (`428` result dirs, `8,379` `.lean`) | `0b724fc4b84fe63e1d80538ad987fa1738a61ab1` (`486` dirs, `8,410` `.lean`) | **`+506` commits**, `879` diff entries, **`+58` new `results/*`**, `11` substantive existing updates, `41` credit-only bumps, `4` `docs/research-results/*`, **`+31` new `.lean`** |
| `origin/research` | `49aeaa03` | `bbb1d54a88132037c33f4970fe7652b638efc677` | **`+454` commits**, `947` diff entries, `+780` new `research/` files (`~450` BEC, `307` Erdős–Gyárfás, `~230` Conway-99, `47` Lehmer Mahler measure, `10` Zaremba, `2` Stanley pure $O$-seq) |
| `origin/audit` | `ea286225` (Nov 26) | `ea2862253a9290434c0b79a16826df3a6c364749` | Unchanged |
| Remote Branches | `368` | **`25`** (`main`, `research`, `audit`, `22` `review/*`) | `-343` merged/pruned (mega-merge **PR `#2069`** landed 49 reviewed results at `2026-12-13T20:07:39Z`) |
| Open PRs | `100+` | **`32`** (`#1105..#2101`) | `16` Erdős–Gyárfás partials (`#1800, #2038..#2101`), `#2100` (`meyniel-capacitated-staging`), `3` BEC (`#1976, #2023, #2028`), `12` external (`#1105, #1235–1237, #1265, #1276, #1309–1311, #1324, #1668, #1739`) |
| Author Graph (`SOP-10`) | `30+` public repos | `1337isnot1337.github.io@da4ace104e` (`2026-12-13T20:29:09Z`) | Live catalogue sync + `#26` Codex/Cinna Davis credit (`isPrivate==false`) |

### Complete Wave 3 Inventory (`scratch/sc_wave3_manifest.json`)
- **9 Ranked Results Landed in `#2069`:**
  - *Rank 9 ties (3):* `#1672` `bollobas-erdos-tuza-maximum-sets` (Hàn–Rödl–Szabó density Folkman counterexample), `#1777` `zhu-coloring-game` (vertex coloring game non-monotonicity), `#1947` `malen-five-sphere` (2-sphere measurable/unit chromatic $\chi_m=5$).
  - *Rank 102 ties (2):* `#1702` `bapat-gurvits-stability` (dimension-free mixed discriminant stability), `#1707` `quantum-schrijver` (quantum Schrijver/Bethe congruence duality + unbounded upper-Bethe $n=2$ counterexample).
  - *Rank 164 ties (4):* `#1699` `dukes-involution-inversions`, `#1704` `bks-rectangular-tableaux`, `bks-tableau-local-limit`, `bks-tableau-log-concavity`.
- **All 58 Brand-New `results/*` Packages (grouped by bare operator family):**
  - *Matrix / Spectral / Mixed Discriminant / Frame Conditioning (6):* `bapat-gurvits-stability`, `quantum-schrijver`, `gtz-real-submatrices`, `gdn-primitivity`, `cosimple-zonotope-containment`, `xie-xu-matroid-quotients`.
  - *Sphere / Distance-Graph / Geometric Coloring & Packing (4):* `malen-five-sphere`, `three-space-chromatic`, `erdos-104-unit-circles`, `modular-linear-hashing` (Zamir).
  - *Graph Theory / Ramsey / Turán / Total Coloring / Routing (13):* `behzad-vizing-total-coloring` (`10` PRs `#2082..#2099`), `bollobas-erdos-tuza-maximum-sets`, `zhu-coloring-game`, `szymanski-almost-all`, `terwilliger-graph-finiteness`, `generalized-stars`, `off-diagonal-ramsey-order`, `sudakov-degenerate-ramsey`, `triangle-free-independence-ratio`, `turan-growing-facets`, `tyomkyn-uzzell-tradeoff`, `frankl-furedi-zero-two`, `mubayi-initial-interval`.
  - *Additive Combinatorics / Sumsets / Sidon / Discrepancy / Energy (19):* `arithmetic-kakeya`, `binomial-sidon`, `bulinski-rectangular-density`, `erdos-1075-triples`, `erdos-1158-affine-boxes`, `erdos-1192-quadratic-energy`, `erdos-1194-perfect-differences`, `erdos-1206-sidon-cubes`, `erdos-177-discrepancy`, `erdos-187-cohen`, `erdos-554-odd-cycle-ratios`, `erdos-609-short-odd-cycles`, `erdos-757-sidon-subsets`, `erdos-86-ternary`, `erdos-866-pairwise-sums`, `erdos-963-dissociated-subsets`, `green-27-no-unique-sums`, `hhp-restricted-sumset-gaps`, `ruzsa-periodic-attainment`.
  - *Number Theory / Divisibility / Tableaux / Combinatorial Probability (16):* `bks-rectangular-tableaux`, `bks-tableau-local-limit`, `bks-tableau-log-concavity`, `dukes-involution-inversions`, `erdos-263-dyadic`, `erdos-288-harmonic-intervals`, `erdos-400-factorial-excess`, `erdos-404-factorial-sums`, `erdos-423-hofstadter`, `erdos-436-power-residue-triples`, `erdos-700-binomial-gcd`, `erdos-711-distinct-multiples`, `erdos-727-governor-pairs`, `erdos-789-simultaneous-congruences`, `klotz-logarithmic-density`, `letac-unfair-dice`.
- **11 Substantive Existing `results/*` Updates:** `bec-matched-triangle-factors` (`+157` files, `#1758..#2092`), `conway-99-transport` (`binary-incidence/check_sixty.py`), `dobbertin-exclude-multiplicities`, `erdos-361-critical` (`+21` files), `erdos-hammer-838`, `erdos-local-transversals`, `gyarfas-tree-ramsey`, `komornik-upper-gaps`, `ruzsa-uniform-progressions` (`#2058` full Lean 4 proof), `shifted-lonely-runner-counterexamples`, `switching-main-eigenvalues` (`#1932`).
- **4 `docs/research-results/*` Entries:** `README.md`, `dual-a-universal-cold-spots`, `erdos-tuza-rainbow-triangles`, and **`root-a-high-rank-cold-spots`** (`#1492`: `UNIVERSAL.md`, `ALL-RANK-REVIEW.md`, `check_universal.py`).
- **22 Open `review/*` Branches (`#1800, #1976, #2023, #2028, #2038..#2101`):** `16` `erdos-gyarfas-*` (`asynchronous-rails`, `bounded-defect-unique-shores`, `exterior-matching`, `exterior-normalization`, `four-destination-exchanges`, `four-edge-conformal`, `four-port-residues`, `full-rail-strips`, `least-conformal-cycle-ears`, `matching-period-collapse`, `odd-subdivision-routes`, `pfaffian-edge-avoidance`, `saturated-arm-intervals`, `stretched-rail-strips`, `two-ear-core-surgery`, `two-permutation-strips`), `4` `bec-*`, `1` `feray-class-mixing-reduction` (Dec 6), `1` `meyniel-capacitated-staging` (`#2100`: guarded staging cop-number bounds).

---

## 2. Independent Verification Receipts (`Law 3`)

1. **Lean 4 Static Axiom & `sorry` Audit (`33` touched `.lean` files, `172` theorems/lemmas):**
   - `31` newly added `.lean` files (`28` `RuzsaUniform*.lean` + `TargetAudit.lean` from `#2058`, plus `FernandesTwoTokenChromatic.lean` from `#2012`): **`0` `sorry`**, **`0` custom `axiom`**, **`0` `native_decide`**; standard `[propext, Classical.choice, Quot.sound]` triad only. Single `native_decide` token across all 33 touched files is in `lean/ProofAudit.lean` (harnesses/meta-check).
   - `#2058` `RuzsaUniform.lean` formally proves Deng–Tidor–Zhao symmetric coloring, Ruzsa Problem 3.2, and refutes Green Problem 13 (`Law-4: N1` Lean-verified upstream).
2. **Local Upstream Python Verifier Replay (`14/14 PASS`, `RC=0`):**
   - `bapat-gurvits-stability/check_stability.py`, `quantum-schrijver/check_{bounds,sharp_three,cycle}.py`, `gtz-real-submatrices/check_{identities,sharp}.py` (`sympy` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`), `docs/research-results/root-a-high-rank-cold-spots/check_universal.py`, `gdn-primitivity/check_{walks,general}.py` (`PYTHONPATH=.` with `cover.py`), `cosimple-zonotope-containment/check.py`, `xie-xu-matroid-quotients/check.py`, `szymanski-almost-all/verify.py`, `letac-unfair-dice/check_r2.py`, `malen-five-sphere/verify.py`.
3. **Zero-Shared-Code Exact-$\mathbb{Q}$ Checks (`4/4 PASS`, `fractions.Fraction`):**
   - `quantum-schrijver` $n=2$ counterexample at $\varepsilon=1/256$: exact $D = \frac{1}{4}(1+\varepsilon^2) + 2\varepsilon\cdot\frac{3}{4} = \frac{67073}{262144} \approx 0.255863$ vs $2\exp(M) = \frac{1}{8} = 0.125$ (ratio diverges as $O(\sin^2\theta/\sqrt{\varepsilon})$ as $\varepsilon\to 0$).
   - `bapat-gurvits-stability` exact variance identity $V = \sum_{i=1}^n \|A_i - I/n\|_F^2 = (n-1) - \sum_{i=1}^n \mathrm{Var}(K_i)$ on non-commuting $3\times 3$ rational PSD triple: $V = 17/25$, $D_3 = 17/50 = 0.34 \ge \frac{2}{9}\exp(17/1250) \approx 0.225265$.
   - `gtz-real-submatrices` $6\times 3$ sharp equal-norm floor: $(1-\sin(\pi/5))/2 \approx 0.20610737$ (`+23.66%` above general GTZ floor $1/6$); icosahedral ETF attains $(1-1/\sqrt{5})/2 \approx 0.27639320$.
   - `root-a-high-rank-cold-spots` Hoeffding $e_k(b)$ bound on $b=(1,2,4,8), k=2$: $e_2(b)=70 \ge B_{4,2}\exp(\sum [h(t_i)+t_i\log b_i]) \approx 62.7142$.

---

## 3. Turn-0 Domain-Stripped 7-Pillar Interposition (`SOP-19` & `SOP-16`)

Ran `portal_ingest_interpose.py` on the label-stripped operator digest (`scratch/INTERPOSE_SOLVED_CONJECTURES_WAVE3_DEC13.json`, `sha256: f1295b99182bfcc6164c5b41788bc6ef11f260d7a62bd150dd8d7d35a023ef57`): **`5/7` automated pillar hits** (`pure_math_formal: 6`, `optimization_quantization: 3`, `architecture_silicon: 1`, `bio_connectome: 1`, `verification_swarm: 1`; `historical_heritage: 0`, `physical_engineering: 0`).

| Pillar | Automated Hit | Exact-Operator Disposition (`Law 5`) | Active Targets |
| :--- | :---: | :--- | :--- |
| **Pure Math & Formal** | `6` | **STRONG TRANSFER:** Mixed discriminant stability (`#1702`), quantum Schrijver/Bethe duality (`#1707`), primal $A_{N-1}$ Gaussian cold spots (`#1492`), $6\times 3$ hollow-involution GTZ (`#1586`), switching main eigenvalues (`#1932`), successive matroid quotients (`#1944`), Conway-99/Terwilliger (`#1991/#1686`). | `Foundation-0/{spectral-inertia,incentre-lattices,point-charges,math0}`, `Track S105`, `continuum#59` (`Caelis`) |
| **Optimization & Quantization** | `3` | **STRONG TRANSFER:** Row-norm equalization (`FWHT`/`GHA` `P608`) $\leftrightarrow$ GTZ hollow-involution floor (`+23.66%`); non-commuting multi-block Bethe failure $\leftrightarrow$ `PC-WSC` / block-`DRQ` Hessian coupling; $A_{N-1}$ deep-hole rounding $\le k-k^2/N$. | `Moissanite-Labs/{siliquant,weft}`, `LPI-58` (`PC-WSC`), `Portal 608` (`GHA`) |
| **Architecture & Silicon** | `1` | **SCOPED TRANSFER:** $SU(2)\cong S^3$ Chebyshev spherical multiplier (`#1693`) & equal-norm unitary submatrix conditioning (`#1586`) for `HoloSphere`/`FWHT`/`Hone` (`B53`); `szymanski-almost-all` (`#1535`) hypercube $Q_n$ routing is asymptotic ($\gamma=10^{-6}$). | `Moissanite-Labs/{holosphere,hone}`, `SiliKernels` |
| **Bio & Connectome** | `1` | **ALGEBRAIC ONLY (PRUNE BIO NARRATIVE):** Non-commuting $[A_i,A_j]\ne 0$ Bethe breakdown (`#1707`) + `GDN` primitivity horizon (`#1656`) match the pure Markov/commutator algebra of `bi0#5` ($[R,S]=0\iff [H_{\mathrm{blk}},H_{\mathrm{off}}]=0$) and `LPI-59` `REM`; **zero** biological/connectome narrative smuggling (`Track S102`). | `Foundation-0/bi0#4/#5`, `LPI-59` |
| **Verification & Swarm** | `1` | **GOVERNANCE TRANSFER:** `1,132` bare `assert`s across Wave 3 `.py` verifiers validate Aletheia's `R4` `-O` parity gate; `#1668`/`#1739` cleanup reviews give concrete upstream `SOP-23` packaging rules. | `Foundation-0/aletheia`, `UPSTREAM_PR_QUEUE.md` |
| **Historical Heritage (`SOP-16`)** | `0` | **`LAW5_NO_FORCED_BRIDGE`:** RAG returned `track-s89/s90/s140` (`bayt-al-hikma`) via graph proximity to `findings_astra_f8_solved_conjectures_dec12` only; zero authentic medieval operator isomorphism exists in Wave 3. | None (pruned honestly) |
| **Physical Engineering** | `0` | **`LAW5_NO_FORCED_BRIDGE`:** Zero direct `OptiFab` / `aska-physical` manufacturing or circuit-synthesis operator isomorphism in Wave 3 (`point-charges` Coulomb/Gaussian link is tracked under Pure Math). | None (pruned honestly) |

---

## 4. Top 5 Concrete Cross-Domain Transfers (`SOP-27` Why-Peel + `SOP-22b` Braids + Kill Gates)

### Transfer 1 (Tier-1, Highest `EV/cost`): Mixed Discriminant Stability & Quantum Schrijver/Bethe Congruence Duality (`#1702` + `#1707`)
- **Bare Operators (`Stage B`):** For $n$ PSD $n\times n$ matrices $A_1,\dots,A_n$ with $\sum_i A_i = I_n$ and $\operatorname{tr}(A_i)=1$:
  $$D(A_1,\dots,A_n) = [z_1\cdots z_n]\det\!\left(\sum_{i=1}^n z_i A_i\right) \ge \frac{n!}{n^n}\exp\!\left(\frac{1}{50}\sum_{i=1}^n \left\|A_i - \frac{I_n}{n}\right\|_F^2\right), \quad V = \sum_{i=1}^n \left\|A_i - \frac{I_n}{n}\right\|_F^2 = (n-1) - \sum_{i=1}^n \mathrm{Var}(K_i)$$
  $$D(A) \ge \exp\!\left(\sum_{i=1}^n \operatorname{tr}\!\big[(I-A_i)\log(I-A_i)\big]\right), \qquad \max_{|\det T|=1} M(TAT^*) = \min_{|\det T|=1} \sum_{i=1}^n \beta(TA_iT^*) \le \log D(A)$$
  proved via exterior-power log-majorization $\lambda(\log X + 2\log S) \prec \lambda(\log(SXS))$, paired with the explicit $n=2$ non-commuting witness where $D(A_1,A_2) / (2\exp M(A_1,A_2)) = \Theta(\sin^2\theta/\sqrt{\varepsilon}) \to \infty$ (exact $\frac{67073}{262144}$ vs $\frac{1}{8}$ at $\varepsilon=1/256$).
- **`SOP-27` Why-Peel:**
  1. *Why does congruence scaling $\max_{|\det T|=1} M(TAT^*)$ stay bounded by $\log D(A)$ while the classical upper Bethe bound $2\exp M$ explodes downward?* Because $D(TA_1T^*,\dots,TA_nT^*) = |\det T|^2 D(A)$ is $SL(n)$-invariant while spectral eigenvalues of $A_i$ are only $U(n)$-invariant; congruence diagonalizes the *sum* (via Sinkhorn/Gurvits scaling) but cannot simultaneously diagonalize non-commuting blocks $[A_i,A_j]\ne 0$.
  2. *Why does the $n=2$ witness diverge?* Because the off-diagonal commutator $\sin^2\theta$ contributes strictly positive mixed volume in $\det(z_1 A_1 + z_2 A_2)$ that vanishes in every single-block eigenbasis entropy $\operatorname{tr}[A_i\log A_i]$.
  3. *Bedrock (`STOP`):* Non-commutativity of $C^*$-algebra / $SL(n)$ vs $U(n)$ orbit geometry (`Golden–Thompson` / exterior-power log-majorization boundary).
- **`SOP-22b` Braid & Active Targets:**
  - **`continuum#59` (`Caelis` Faddeev–LeVerrier $e_p(S)$):** `Caelis` pools $S = \sum_j w_j u_j u_j^\top$ and extracts $e_p(S) = [\lambda^p]\det(I_d+\lambda S)$. Lifting $S$ to block-partitioned Gram operators $(A_1,\dots,A_k)$ (e.g., per-layer / per-head / per-trajectory blocks) makes $D(A_1,\dots,A_k)$ the exact multivariate polarization of $e_k(S)$, with excess $V = (k-1)-\sum \mathrm{Var}(K_i)$ quantifying cross-block non-commutativity invisible to pooled $S$.
  - **`SiliQuant` (`PC-WSC` $H_a=H+aI$ + block-`DRQ`) & `bi0#5`:** Gives an exact theorem-level certificate for why diagonal/per-block Bethe or block-diagonal Hessian surrogates can underestimate joint curvature volume by an unbounded factor whenever $[H_i, H_j]\ne 0$ — directly paralleling `bi0#5`'s commutation condition $[R,S]=0 \iff [H_{\mathrm{blk}},H_{\mathrm{off}}]=0$.
- **Stage-1 Kill Gate (`EV/cost` = High / 2h CPU):** Formalize the $n=2$ rational counterexample + variance identity $V=(n-1)-\sum \mathrm{Var}(K_i)$ in Pure-`Init` Lean `4.36.0` (`Foundation-0/spectral-inertia` or `math0`); empirically compute $D(A_1,\dots,A_k)$ vs $\prod \exp(\beta(A_i))$ on 2–4 head/block Hessian splits of `Qwen3.5-9B` / `Caelis` `A10` latents. **Kill empirical transfer** if the non-commuting gap $\log D - \sum \beta(A_i)$ fails to correlate ($r < 0.25$ across matched seeds) with `PC-WSC`/block-`DRQ` quantization sensitivity or `Caelis` OOD failure.

### Transfer 2 (Tier-1): Primal $A_{N-1}$ Universal Gaussian Cold Spots & Hoeffding $e_k(b)$ Entropy Floor (`#1492`)
- **Bare Operators (`Stage B`):** For the primal root lattice $A_{N-1}$ ($N\ge 2$) and Gaussian potential $P_\alpha(x)=\sum_{m\in A_{N-1}}e^{-\alpha\|x-m\|^2}$, deep holes minimize $P_\alpha$ for **every rank $N\ge 2$ and every scale $\alpha > 0$**, proved by patching a positive varying-radius contour regime ($\alpha \le \pi^2/3$) with an overlapping permutation/entropy regime ($\alpha \ge 16/5$). The core discrete inequality is the exact Hoeffding elementary-symmetric entropy floor:
  $$e_k(b) \ge B_{N,k}\exp\!\left(\sum_{i=1}^N \big[h(t_i) + t_i\log b_i\big]\right), \qquad \operatorname{dist}^2(t, \{0,1\}^N_k) \le k - \sum_{i=1}^N t_i^2 \le k - \frac{k^2}{N}$$
- **`SOP-27` Why-Peel:**
  1. *Why do two regimes overlap for all $N$ without any finite-rank window?* Because $\alpha=\pi^2/3 \approx 3.2899 > 3.2 = 16/5$ is dimension-independent: Poisson/Jacobi duality controls small $\alpha$ via positive Fourier kernels while entropy-weighted $e_k(b)$ controls large $\alpha$ via worst-case binary rounding defect $k-k^2/N$.
  2. *Bedrock (`STOP`):* Poisson summation duality ($A_{N-1}\leftrightarrow A_{N-1}^*$) + Shannon binary entropy $h(t)$ convexity.
- **`SOP-22b` Braid & Active Targets:**
  - **`Foundation-0/{incentre-lattices,point-charges,math0}` + `continuum#59` (`Caelis`) + `SiliQuant`:** Unifies (i) `Caelis` $e_k(S)$ spectral invariants (obtaining a closed-form entropic lower bound on $e_k(\lambda(S))$ from $b_i=\lambda_i(S)$), (ii) `incentre-lattices`/`point-charges` Gaussian energy & deep-hole minimization, and (iii) `SiliQuant` $A_{N-1}$ lattice quantization rounding certificates ($\le k-k^2/N$).
- **Stage-1 Kill Gate (`EV/cost` = High / 2h CPU):** Plug exact $e_k(b)$ Hoeffding floor into `Caelis` spectral feature bounds (`continuum#59`) and test $A_{N-1}$ deep-hole Gaussian energy cert in `incentre-lattices`; **kill** if the Hoeffding floor is looser than existing Newton/Maclaurin $e_k(S)$ inequalities on `Caelis` `A10` spectra or if `incentre-lattices` already subsumes primal $A_{N-1}$ (vs dual $A_{N-1}^*$) deep holes.

### Transfer 3 (Tier-1): Sharp Equal-Norm GTZ $6\times 3$ Hollow Involution (`#1586`)
- **Bare Operators (`Stage B`):** Any $U\in\mathbb{R}^{2r\times r}$ with $U^\top U=I_r$ and equal row norms $\|u_i\|_2^2 = 1/2$ maps bijectively to a **hollow symmetric involution** $M = 2UU^\top - I_{2r}$ ($M^\top=M, M^2=I_{2r}, M_{ii}=0$), enforcing exact complementary spectrum antisymmetry $\operatorname{spec}(M[S^c]) = -\operatorname{spec}(M[S])$ and paired block identities. For $2r=6, r=3$, the exact minimax submatrix conditioning floor is:
  $$\max_{|S|=3}\sigma_{\min}^2(U_S) \ge \frac{1-\sin(\pi/5)}{2} \approx 0.20610737 \quad (+23.66\%\text{ above general GTZ floor } \tfrac{1}{6}), \qquad \text{icosahedral ETF} = \frac{1-1/\sqrt{5}}{2} \approx 0.27639320$$
- **`SOP-27` Why-Peel:**
  1. *Why does equalizing row norms jump the worst-case $3\times 3$ submatrix floor by $+23.66\%$?* Because $M_{ii}=0$ kills diagonal leverage concentration; combined with $M^2=I$, every $3\times 3$ principal minor is locked to its complement's negated spectrum, forcing cyclic Gram symmetry whose minimum is the pentagram angle $\pi/5$.
  2. *Bedrock (`STOP`):* Spectral pairing of orthogonal projections ($M=2P-I$) + $S_6$ Gram-angle geometry.
- **`SOP-22b` Braid & Active Targets:**
  - **`SiliQuant` (`FWHT` + `Portal 608` `GHA` + `PC-WSC`) & `Foundation-0/{spectral-inertia,math0}`:** Provides a clean theoretical explanation and exact certificate for why Hadamard/GHA row-norm equalization lifts calibration-submatrix / CUR / activation-subset conditioning strictly above the un-equalized $1/n$ GTZ floor! Moreover, Evko only formalized the weaker $9/50=0.18$ bound in Lean, leaving the sharp $(1-\sin(\pi/5))/2$ hollow-involution cert completely unformalized.
- **Stage-1 Kill Gate (`EV/cost` = High / 3h CPU):** (a) Check whether `GHA`/`FWHT` equalized calibration slices on `SiliQuant` (`Qwen3.5-9B` / `Gemma-4-E4B`) exhibit a measurable floor lift in $\max_{|S|=r}\sigma_{\min}^2(U_S)$ vs unrotated slices (kill if lift `<5%` on real activation singular vectors); (b) formalize the hollow-involution complementary spectrum identity `M^2 = I, M_ii = 0 => spec(M[S^c]) = -spec(M[S])` in Pure-`Init` Lean `4.36.0` (`Foundation-0/spectral-inertia`).

### Transfer 4 (Tier-2): `GDN` Primitivity (`#1656`) + Seidel Switching Main Eigenvalues (`#1932`) + Xie–Xu Matroid Quotients (`#1944`)
- **Bare Operators (`Stage B`):**
  - *`GDN` Primitivity (`#1656`):* Generalized doubly nonnegative $n\times n$ matrices satisfy $\mathrm{MIP}_n \le 2n-2-\lceil(\sqrt{4n-7}-5)/4\rceil$, and cycle-length $\le 3$ marking closure gives $\lfloor 3(n-1)/2\rfloor$.
  - *Seidel Switching Main Eigenvalues (`#1932`):* For any $n$-vertex graph $G$, there exists a bipolar sign vector $d\in\{\pm 1\}^n$ orthogonal to at most $\lfloor s/2\rfloor$ (and $O(e^{1/3})$) eigenspaces, hitting **all** non-simple-integer eigenspaces — exact for rational-square tree eigenvalues.
  - *Successive Matroid Quotients (`#1944`):* Paired quadratic Hodge–Riemann Hessians across shared quotient $M\to H\to N_i$ imply log-concavity $k(n+1-k)I_k^2 \ge (k+1)(n+2-k)I_{k-1}I_{k+1}$.
- **`SOP-27` Why-Peel:** All three exploit discrete combinatorial invariants to enforce spectral/mixing non-degeneracy: PSD+nonnegative support forces chordal/triangle walk shortcuts (`#1656`), bipolar sign switching breaks symmetry against integer-eigenvalue subspaces (`#1932`), and shared quotient pullback couples adjacent rank Hessians (`#1944`). Bedrock: Perron–Frobenius support monoids, $\mathbb{Z}$-eigenspace integrality, and Lorentzian/Hodge–Riemann signatures.
- **`SOP-22b` Braid & Active Targets:**
  - `GDN` mixing horizon $\to$ `Foundation-0/bi0#5` & `Moissanite-Labs/hone` (`B53` recurrent mixing/depth horizon on nonnegative PSD attention/transition blocks).
  - Seidel bipolar sign vector $d\in\{\pm 1\}^n$ $\to$ `Foundation-0/spectral-inertia` + `SiliQuant`/`GHA` (`P608`: deterministic sign-flip vector guaranteeing non-vanishing spectral projection onto non-trivial eigenspaces).
  - Xie–Xu paired quotient Hessians $\to$ `Track S105` Dual Chow Matroid (`aletheia#96`).
- **Stage-1 Kill Gate (`EV/cost` = Medium / 2h CPU):** Verify whether `Track S105` $A_{5,17}$ matroid quotients satisfy the `#1944` shared-quotient condition (kill if no non-trivial $M\to H\to N_i$ chain exists) and whether Seidel sign switching reduces worst-case spectral blind spots in `GHA` sign-vector initialization (`P608`, kill if random Rademacher already hits `100%` of non-trivial eigenspaces at equal budget).

### Transfer 5 (Tier-2, Scoped Secondary Operators):
- **`three-space-chromatic` (`#1693`):** $SU(2)\cong S^3$ Chebyshev spherical-average multiplier $\frac{\sin((\ell+1)\alpha)}{(\ell+1)\sin\alpha}$ $\to$ `Foundation-0/point-charges` + `SiliQuant` $S^3$ (`Portal 596`) spherical-harmonic filtering (kill if no closed-form advantage over Jacobi polynomials in existing $S^3$ code).
- **`conway-99-transport` (`#1991`) + `terwilliger-graph-finiteness` (`#1686`):** Binary incidence rank $\ge 89$ / even-set bound $\le 56$ + Terwilliger $\mu\ge 6$ local-graph obstruction $\to$ `Foundation-0/math0` (`B54`) & `Foundation-0/bi0` (`W2A-3` $H(3,4)$ equitable partition, where $N(u)=3K_3$).
- **`szymanski-almost-all` (`#1535`):** Hypercube $Q_n$ routing template — **explicit caveat:** only proven asymptotically with $\gamma=10^{-6}$ (`Law 4` asymptotic-mirage guard; do not deploy at finite $n\le 16$ without direct finite-$n$ check).

---

## 5. Bugs, Audit Catches & `SOP-23` Upstream PR Intelligence (Strictly RO — NO External Writes!)

1. **Actionable Maintainer Cleanup Reviews on OUR Existing PRs (`#1668` & `#1739`, posted `2026-12-13T18:33Z`, Claude cleanup pass):**
   - **PR `#1668` (`brown-mol`):** Merge conflict is ONLY in `HISTORY.md`. Reviewer requests the `AGENTS.md`-required review-status / prior-resolution / attribution block inside `THRESHOLD.md` (explicitly separating `trureturing#34386`'s `r=41` witness from our full `r>=41` iff proof, and stating "no independent review").
   - **PR `#1739` (`supplements-and-verifier-repairs`):** Maintainer explicitly invited splitting out the **six-speed verifier repair (`check-fields.cpp`, `verify.py`, `test_fields.py`)** as its own narrowly scoped technical PR (*"could probably land quickly by itself"*), plus adding per-supplement `AGENTS.md` audit blocks and rebasing index conflicts (`CONTENTS.md`, `HISTORY.md`, `docs/verification.md`).
2. **Still-Live Contradiction on `main`:** `results/bec-matched-triangle-factors/CYCLE-LIST-ANCHORED.md:25` still states the general $C_4$/two-matching case is open, directly contradicting `results/bec-matched-triangle-factors/CYCLE-LIST-DICHOTOMY.md:5`.
3. **`1,132` Bare `assert`s Across `90+` Wave 3 Python Verifiers (`R4` `-O` Silent Bypass):** E.g., `sudakov-degenerate-ramsey/verify.py` (`57`), `erdos-361-critical/transitions.py` (`38`), `gtz-real-submatrices/check_sharp.py` (`36`), `bollobas-erdos-tuza-maximum-sets/check_assignment.py` (`31`). By contrast, `bapat-gurvits-stability/check_stability.py`, `quantum-schrijver/check_*.py`, `root-a-high-rank-cold-spots/check_universal.py`, and `switching-main-eigenvalues/check_squares.py` properly raise explicit exceptions (`ValueError`/`RuntimeError`).
4. **Condensed High-Value Upstream PR Candidate (`HOLD` — Requires PI Sign-Off & `#1668`/`#1739` First):**
   - **Option A (Immediate Cleanup):** Split `six-speed` verifier repair out of `#1739` + rebase/add required `AGENTS.md` audit note to `#1668` (directly requested by maintainer on Dec 13).
   - **Option B (Single Condensed New Formal PR, Post-Cleanup):** Pure-`Init` Lean `4.36.0` certificate (zero Mathlib, `leanchecker --fresh RC=0`) certifying **either** (i) `quantum-schrijver` $n=2$ rational counterexample + `bapat-gurvits` variance identity $V=(n-1)-\sum\mathrm{Var}(K_i)$ **or** (ii) `gtz-real-submatrices` hollow-involution complementary spectrum + sharp $(1-\sin(\pi/5))/2$ bound (upstream has `0` Lean for `#1702/#1707/#1586`, only Evko's weaker $9/50$ bound).
