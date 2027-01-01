# Bare operators and Law-5 collisions — Portals A, B, C

Sources read: `t0_raw/portal_a/` (blog + repo README), `t0_raw/portal_b/` (`ising_repo_README.md`, `Challenges_README.md`, `PaperI_root.lean`), `t0_raw/portal_c/` (PSCI theory and notes, Poincaré executive summary, phase-5 probe, Lean/MPFR receipts, Zenodo `record.json`, `papers_README.md`, Solfeggio README), plus the arXiv HTML of `2612.31314v1` in `neon_raw/portal_b.html` where the T0 bundle does not yet contain the theorem bodies. `t0_raw/` was empty at the start of this pass and filled while the formulas were being read.

Corpus query: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/caelis_interpose.py` (the path `scripts/caelis_interpose.py` is absent). The CLI flag is `--query-text`, with optional `--query-lock` and `--query-invariant`. The import dies before a query: `ModuleNotFoundError: torch`, and `transformers` is also absent. The geometric score below is the same construction as `compute_caelis_signature` + `caelis_isomorphism_score` in `studies/caelis-v1/caelis/caelis_interpose.py`, run in NumPy, neural weight 0, on the first 2000 nodes of `cartography/epistemic_rag.sqlite` ordered by id (the CLI default `LIMIT`). Primitive-axis regexes were exec’d from that file so they cannot drift.

## 0. How to read a Caelis number

The four queries light the same sparse primitive axes (`obstruction`, `exact`/`closed-form`, `spectral`, `positive semidefinite`, `kernel`/`projector`). Gates sit at 0.97–1.00. Top-8 hits then land on unrelated cards at 0.75–0.85 (recursive-self-improvement loopers, Iwasawa positional encoding, a GRH Lean dump, Sakana AutoDiscovery, a Solfeggio-adjacent zenodo). Pairwise scores among the four queries are 0.81–0.87 for the same reason.

That saturation is the corpus result. A Caelis score in this regime is a shared-vocabulary channel, and it is not a typed map. Every transfer below is accepted or refused from the formulas, not from the ranking.

| query | gate | top card | score | cosine |
|---|---:|---|---:|---:|
| A ridge / codebook | 0.9999 | `portal:P225` rank-1 flip / RSI loopers | 0.852 | 0.767 |
| B Galois trace | 0.9984 | `portal:recent:LPI-59_4` | 0.813 | 0.644 |
| C spectral wall | 0.9993 | `portal:recent:LPI-59_4` | 0.819 | 0.502 |
| C fractional filter | 0.9692 | `portal:P393` Sakana AutoDiscoLS | 0.766 | 0.394 |

Pairwise geometric scores (artifact of shared axis words): A×B 0.870, A×Cspec 0.814, A×Cpsci 0.819, B×Cspec 0.842, B×Cpsci 0.850, Cspec×Cpsci 0.807.

## 1. Bare operators

### Portal A — deployed maps inside a program search

The blog’s name for the outer loop is irrelevant. What is computed:

**A0. Selection functional.** A proposer emits a source edit. A scalar holdout return picks the survivor. The freeze note, as read by the peel, says the 16,000 development images are a comparison set and the fit uses 1,245,167 training images. Whether those 16,000 images meet the official validation split was not rechecked here. Go: 300 iterations; the editor receives three win rates (Pachi 500, GNU Go 10, KataGo S65M, 32 games each) and self-play records, and does not receive the opponent move lists. The proposer is outside the deployed class. The return is the typed object in the outer loop. The C++ self-play bump rule is still unwritten.

**A1. Multi-scale deviation map (ImageNet).** Resize to nine scales. Local color and edge-orientation patches. Deviation from 992 training-set modes, concatenated to one vector in \(\mathbb{R}^{239072}\). The factorization \(239072 = 992 \times 241\) is exact. The blog calls the vector a Fisher vector and does not write \(\nabla_\lambda \log p_\lambda\). Until the inference source is read, the operator is the concatenation of 992 blocks of dimension 241, each a deviation from one training mode.

**A2. Normal equation.** With features \(X\), indicators \(Y\), penalty \(D\),

\[
W = (X^\top X + D)^{-1} X^\top Y, \qquad \mathrm{scores} = x W.
\]

This is the unique critical point of \(\|XW - Y\|^2 + \langle W, DW\rangle\) whenever \(X^\top X + D\) is invertible. Setting that gradient to zero is one linear solve. It is not an iterative descent. Uniqueness fails on \(\ker(X^\top X + D)\).

**A3. Top-25 score correction, now defined.** `t0_raw/portal_a/reentry/im63_model.py` function `score_ratio` takes the current top 25 classes, gathers the routed `other` block, and returns

\[
g = \langle \mathrm{linear}, z\rangle + \mathrm{offset} + \sum_r c_r (v_r \cdot z)^2,
\]

with each \(v_r\) unpacked from a 4-bit code (bias \(7.5\)) and \(g\) clamped to \([-10,10]\) before it is scattered back. The direction count is the last axis of the stored coefficient tensor. Peer audits read that axis as 32. This pass did not reload the weight file.

**A3-pack. Bit budget, author’s freeze note.** `t0_raw/portal_a/reentry/im63_freeze.md` stores the 64 low-RMS coordinates of each 241-block at 1 bit and the other 177 at 2 bits, and propagates the quantization error by a triangular factor in reverse blocks of 512. \(64\cdot 1 + 177\cdot 2 = 418\) bits per block. The peel’s byte count of that linear head is 49.43 MiB. The posted artifact weight is 62.18 MiB. Dense fp32 of \(239072 \times 1000\) is a different object (912 MiB in the peel). This pack is a storage map on the ridge head. It is a second operator beside A2.

**A4. Go tables.** Pattern-indexed move scores, a reply table, decision trees for point ownership, rollouts that count area, Monte Carlo tree backup. Self-play “bumps” a shape’s score when the search likes a move the table ranked low. The bump rule is not written. Deployed state is about 2,000 lines plus a 34.9 MiB table. Runtime uses no tokens.

**A5. Per-task control law.** `action = policy(obs, step)` with internal memory, one program per MuJoCo task, no environment peek. Pen: a 365-byte program; a later grip is recomputed from one recorded trajectory. The recomputation rule is not in the blog.

**A6. Return functionals that are not the same functional.** The Atari table compares an LBG best-in-batch, an Agent57 mean, and an HL mean. The blog states that opening conditions and preprocessing differ across the three columns. Those three numbers are not evaluations of one operator.

### Portal B — arithmetic construction of the cubic Ising pressure

Lattice: simple cubic, ferromagnetic nearest neighbour, periodic cube of side \(L\), volume \(V = L^3\). Couplings enter as \(y = e^{-4K}\), \(K = J/(k_B T)\), fugacity \(t = e^{-2h}\).

**B1. Graph polynomial.**

\[
Q_G(t,y) = \sum_{S\subseteq\Lambda} t^{|S|} y^{3|S| - e_G(S)}.
\]

**B2. Constant-term projector, written as a Galois trace.** Auxiliary variables \(z_v\) of degree 7. Local factors

\[
\Phi_G = \prod_v (1 + t y^3 z_v^{-d_v}) \prod_{\{v,w\}} (1 + z_v + z_w + y^{-1} z_v z_w).
\]

\[
Q_G = 7^{-V} \operatorname{Tr}_{L_G/E_G^\*} \Phi_G = \mathrm{CT}_z \Phi_G = \Big(\prod_v \prod_{j=1}^{d_v} (1 - \delta_v^2/j^2)\Big) \Phi_G,
\]

with \(\delta_v = z_v \partial_{z_v}\) and \(\mathrm{Gal} \cong (C_7)^V\). The 7 is the least prime strictly above the coordination bound \(|r_v| \le d_v \le 6\). Any integer modulus larger than 6 kills the same non-zero exponents. It is the order of a Reynolds projector, not a physical constant.

**B3. Cyclotomic norm readout.** \(D = t\partial_t\), \(H_m[Q] = [t^m](DQ/Q)\),

\[
\mathscr{C}_m[Q](t,y) = \prod_{j=0}^{m-1} Q(\zeta_m^j t, y), \qquad H_m[Q] = [t^m]\mathscr{C}_m[Q].
\]

On the torus with \(L > 2m\) the division by \(V\) lands in \(\mathbb{Z}[y]\) and no longer depends on \(L\).

**B4. Integer rows and one-coefficient trace.** For \(L > 2n\),

\[
\mathrm{Pal}_n(y) = \sum_{k=0}^{2n} a_{n,k} y^k \in \mathbb{Z}[y],
\]

and with \(q = 2n+1\),

\[
a_{n,k} = \frac{1}{q}\operatorname{Tr}\Big(\frac{C_n(y)}{y^k (1-y)^n}\Big).
\]

The repository records \(\mathrm{Pal}_2(y) = 3 + 6y + 9y^2 + 8y^3 + 7y^4\). Rows 1–34 are tabulated. Lean checks identities against the table through row 10. Rows 11–32 are inputs to estimates, and the ten selected Paper II statements do not depend on them.

**B5. Edge insertion.** \(\kappa = \sqrt{y}\in(0,1]\), \(\theta_i = t_i\partial_{t_i}\),

\[
Q_V(\mathbf{t},y) = \Big(\prod_{\{i,j\}} \kappa^{(\theta_i - \theta_j)^2}\Big) \prod_i (1 + t_i).
\]

Non-vanishing on the open unit polydisk is preserved one edge at a time. Together with \(t \mapsto 1/t\) this is their Lee–Yang circle theorem: zeros of \(Q_V(t,y)\) lie on \(|t| = 1\).

**B6. Pressure series.** Spin reversal fixes

\[
\xi = \frac{1-y}{4\cosh^2 h} = \frac{(1-y)\, t}{(1+t)^2}.
\]

\[
\psi_{3D}(y,h) = \log(2\cosh h) + 3K - \sum_{n\ge 1} \frac{\mathrm{Pal}_n(y)}{n}\,\xi^n,
\]

with \(0 \le \psi^{[N]} - \psi_{3D} \le w^{N+1}/\sqrt{N}\), \(w = \mathrm{sech}^2 h\), uniformly in temperature, including zero field and the critical point. Moments of \(\lambda = \cos^2(\theta/2)\) on the Lee–Yang zeros are \(m_n(y) = 2\xi_0^n \mathrm{Pal}_n(y)\).

**B7. Critical readout, with the hypotheses attached.**

- Spontaneous magnetization, Tauberian, unconditional on a power law:

\[
\lim_{n\to\infty} \sqrt{n}\, m_n(y) = \frac{m_{\mathrm{sp}}(y)}{\sqrt{\pi}}.
\]

- Critical fugacity as a limit of explicit integer combinations (beta integral of one row):

\[
y_c = \inf_{n\ge 1}\widehat{y}_n = \lim_{n\to\infty}\widehat{y}_n,
\]

with \(\widehat{y}_n\) the formula (209) in the HTML. This produces bounds, not a closed radical.

- Specific-heat exponent, only if \(c/k_B \sim A_+\tau^{-\alpha}\) from above with \(A_+>0\), \(\alpha\in(0,1)\):

\[
\alpha = \lim_{q\to\infty}\lim_{N\to\infty}\frac{\log(H_N(1/q)/H_N(2/q))}{\log 2},
\]

and the equivalent three-term limit \(A_j\) in (214). The repository states that both formulas give no numerical value, and that the power law is an assumption. The second-difference operator \(H_N\) is typed. The identification of its log-ratio with \(\alpha\) is conditional.

**B8. Two series, both undischarged in the files on disk.** From `t0_raw/portal_b/PaperI_root.lean`, root of arXiv:2612.02396:

- `exp_isotropicSeries_not_isDFinite`: \(e^{p}\) is not D-finite. The comment says this does not decide whether \(p\) itself is D-finite. The open name is `IsotropicSeriesNotDFinite`.
- `ising_partition_not_isDFinite`: the partition function per site is not D-finite.

Paper I’s open object is the zero-field pressure in the temperature variable \(v = \tanh K\).

`t0_raw/portal_b/reentry/PaperII.lean` now holds the Paper II statements. `partition_function_and_coefficient_traces` (C9) states, for \(L \ge 3\),

\[
\mathrm{torusPartitionFn}(L,K,h) = \exp\big((3K+h) L^3\big) \cdot Q_V\big(t=e^{-2h},\; y=e^{-4K}\big).
\]

`QV` has type \((\mathbb{Z}[X])[X]\). The proof text substitutes the coefficient variable at \(e^{-4K}\) and then evaluates the outer variable at \(e^{-2h}\). The same theorem states the normalized Kummer trace of `incidenceProduct` and the cyclotomic extraction of the coefficient of \(y^k\). The proof is `sorry` (the theorem ends at that token). `divisibility_and_degree` (C8) is also `sorry`. The statement is the typed arrow. The kernel certificate in this file does not discharge it. Rows 11–32 remain input data in the Challenges README. Low-order identities that were rebuilt outside this file (Pal\(_1\), Pal\(_2\), pressure through \(y^6\)) do not fill that `sorry`.

`magnetic_transcendence_and_block_support` (C69, Theorem 6.6) states that the formal series in the outer variable \(t\) or \(\xi\), with \(y\) kept in the coefficient field, are not differentially algebraic, and that five specializations at a transcendental real \(y \in (0,1)\) are not differentially algebraic over \(\mathbb{C}\). The file’s own header says the derivative acts on \(t\) or \(\xi\). The proof is `sorry`. That series is not Paper I’s temperature series. Neither file discharges the other.

### Portal C splits into two operator classes that share an author and do not share a map

Zenodo 25851596 (Hernandez S., P. and Studer, C., 2026-12-31, concept 25760921) is the spectral program. Its GitHub pointer is `contanpe/poincare-ecog`, with a second remote `mariobro-3/poincare-ecog-handoff-2026` in the record. `papers_README.md` cites `10.5281/zenodo.25766912` for a “Genesis Operator” writeup. That DOI is not 25851596. The version chain is unresolved.

**C-spec 1. Confining quadratic form on an interval.** On \(L^2((-L,L))\),

\[
E_{\mathrm{cont}}(f) \ge \int_{-L}^{L} \tfrac12\big(F(L-u)+F(L+u)\big) f(u)^2\,du \ge F(L)\,\|f\|_2^2.
\]

Lean (88/88, 0 `sorry`, axioms `{propext, Classical.choice, Quot.sound}`, Lean 4.33.1) proves \(F(0.085) > 5.3722 > c_0\) and therefore \(Z_L > 1\) for all \(0 < L \le 0.085\), infinite-dimensional.

**C-spec 2. Finite spectral certificate.** Rump interval SPD and inversion (\(\theta/(1-\theta)\)). Lehmann–Temple pencil: a lower bound \(\tau - \gamma_{\mathrm{hi}} \le \mu_0\) for a generalized eigenproblem, with the corrected call certifying \(B_M \succ 0\) and a top subspace of \(A_M - \eta_{\mathrm{lo}} B_M\). Directed-rounding balls, 130+ digits. Archived claim: Step-1 `CF_SPD` on 20/20 parity cases through \(L = 1.50\); matched Step-1+2 ground-state positivity on 12/12 cases through \(L = 1.00\), where the even enclosure at \(L = 1\) is about \([3.45\times 10^{-30},\, 5.90\times 10^{-30}]\).

**C-spec 3. Translation symbol and modular inversion, as written.** Plancherel shift \(\|e^{-i\omega t} z - z\|^2 = 4\sin^2(\omega t/2)\,\|z\|^2\). Jacobi \(\vartheta(1/t) = \sqrt{t}\,\vartheta(t)\) and \(\tilde\vartheta(-u) = \tilde\vartheta(u)\). Flat-cap integral \(\int_0^\infty \min(1,(L\omega)^{-2})\,d\omega = 2/L\). Log-derivative of a truncated Dirichlet matrix \(-A_N(\gamma)^{-1}\partial_\gamma A_N(\gamma) = \sum_{n\le N}\Lambda_\gamma(n) V_n^{(N)}\).

**C-spec 4. The wall.** Exact vanishing of the prime-explicit defect on the primorial up to \(P\) needs \(L \ge \theta(P)/2\), and the term count is \(2^{\pi(P)}\). Cutting the explicit formula at \(n \le e^{2L}\) is exact inside \([-L,L]\) and leaks an exterior wake on \((e^{2L}, e^{4L}]\). On the \(P = 5\) slice of `phase5_trackB_frontier_probe.json` the \(L^1\) Dirichlet spillover runs 0.50 (\(L=0.5\)), 4.56 (\(L=1\)), 12.71 (\(L=1.5\)), 32.42 (\(L=2\)). Uniform positivity as \(L\to\infty\) is open. The archive says that statement is their Weil-criterion form of RH. It is not a proof of RH.

**C-psci.** After deleting narrative labels, the formulas that are actually closed are:

- Nested scalar sequence \(\psi_n = \psi_0 / \pi^n\). A geometric sequence, not an operator on a function space.
- \(\varphi = (1+\sqrt{5})/2\), and the spiral \(r = \exp(\theta \ln\varphi / 2\pi)\).
- Discrete exponential \(E \propto \varphi^{\lfloor t/\tau\rfloor}\). \(\tau\) is censored.
- Causal convolution, revised form

\[
\psi(t) = \int_0^\infty \psi_0\, e^{-t'/\tau}\, \varphi^{t'/\tau}\, e^{i\varphi(t-t')}\,dt',
\]

with the author’s Laplace reduction to a two-pole rational function

\[
\tilde\psi(s) = \frac{\psi_0}{(s+\mu_0)(s - i\omega_\varphi)}, \qquad \mu_0 = (1-\ln\varphi)/\tau.
\]

\(\ln\varphi \approx 0.48121\), so \(1-\ln\varphi \approx 0.5188\), matching the printed coefficient. \(\tau\) is still free, so the pole is a symbol.

- Grünwald–Letnikov comb in the clock limit \(\tau\to 0^+\), reduced by the author to the causal multiplier \(K^q s^{-\gamma}\), whose Fourier symbol is \(K^q \omega^{-\gamma} e^{-i\gamma\pi/2}\). That is the standard causal fractional integrator (or differentiator, by the sign of \(\gamma\)).
- Standing wave plus impulse train \(A\sin(kx)e^{i\varphi t} + \tau^{-1}\ln\varphi\cdot\delta(t-n\tau)\).

The contour integral written for \(\kappa(n)\) uses \(n\) both as the index and as the integration variable, and no contour is given. It is not an operator.

Arithmetic check that kills one identification in the prose: \(\varphi\) radians is about \(92.7^\circ\). The angle \(144^\circ\) is \(4\pi/5 \approx 2.513\). The text sets \(e^{i\varphi}\) equal to a rotation by \(144^\circ\) (\(2.513\) rad). Those are different complex numbers. The dodecahedral sentence depends on that equality.

Planck, electron mass, Compton length, and the fine-structure sentences are either marked censored or are numerical products with an inserted power of ten. They are not derivations.

**Solfeggio README.** Short-time magnitude at a fixed list of frequencies, then a bar chart. No map to A, B, or C-spec.

## 2. Collisions that type, and collisions that do not

### MAP 1 — cutoff projector, uncontrolled tail (B ↔ C-spec)

Both objects are exact on a finite cutoff and carry an explicit tail the cutoff does not kill.

| | cutoff on which the identity is exact | tail that remains |
|---|---|---|
| B | Galois/cyclotomic readout of \(a_{n,k}\) for cube side \(L>2n\); pressure remainder \(\le w^{N+1}/\sqrt{N}\) | D-finiteness of the pressure series \(p\) is open (`IsotropicSeriesNotDFinite`). The specific-heat exponent needs an extra power-law hypothesis |
| C-spec | \(Z_L>1\) for \(L\le 0.085\) (Lean, all of \(L^2\)); ball enclosures of \(\mu_0>0\) through \(L=1\) | exterior Dirichlet spillover, growing with \(L\) (0.50 → 32.42 on the probed slice). Uniform-in-\(L\) positivity open |

The shared type is: a finite-horizon positivity or coefficient identity, plus a remainder in a larger space. The spaces differ (a graph polynomial on \(\mathbb{Z}^3\) versus a quadratic form on an interval, fed by a prime explicit formula). No formula in either source sends \(\mathrm{Pal}_n\) to \(F(L)\) or sends the Ising remainder \(N^{-1/2}\) to the spillover \(L^1\). Importing either estimate into the other domain is a new lemma, and it has not been written.

### MAP 2 — exact linear readout of coefficients (A2 ↔ B2/B4)

A2 is the Moore–Penrose/normal-equation projector of a real Gram, unique on the orthogonal complement of a kernel. B4 is the Reynolds operator of a cyclic group, unique because every non-zero exponent in range is killed by a character sum. Both are linear idempotents that read coefficients. They act on different rings (a real design matrix versus a Laurent polynomial in auxiliary roots of unity). There is no ring homomorphism in either source carrying one to the other.

### MAP 3 — inversion \(t\mapsto 1/t\), two different functions (B6 ↔ C-spec 3)

B: the field inversion \(t\mapsto 1/t\) has invariant field generated by \(\xi \propto t/(1+t)^2\). C-spec: Jacobi \(\vartheta(1/t)=\sqrt{t}\,\vartheta(t)\). Both are functional equations for the same substitution. The functions are not the same, and \(\xi\) is not a modular form of weight \(1/2\) in the paper. Track S23b in the corpus (`track:track-s23b-jones-cs-poincare-ntt-sigma`) stores Poincaré-disk \(SL(2,\mathbb{Z})\) modularity of a Chern–Simons/Jones object. The only overlap with C-spec is the inversion. The disk metric, the Jones polynomial, and the interval Laplacian are three objects.

### MAP 4 — pair-local bounded-degree update (B5 ↔ `kernels#103`)

B5 multiplies one edge by \(\kappa^{(\theta_i-\theta_j)^2}\), an even operator under spin flip. `lpi:LPI-431` / `Moissanite-Labs/kernels#103` is a bounded local graph memory whose shipped constraint `S2-PAIRWISE-ANTISYM` is odd on pairs (\(K_4\)). Shared structure: the carrier is a bounded-degree graph and the global scalar is a contraction of pair factors. The symmetry types are opposite. No equation identifies the Ising edge factor with that antisymmetry constraint.

### MAP 5 — verification-protocol invariant (B comparator ↔ C-spec Lean audit)

Both archives claim a kernel replay whose axioms are exactly `{propext, Classical.choice, Quot.sound}`. B separates a `sorry` specification from a proof library and says the correspondence of those statements to the manuscript is a reading task, not a kernel task. C-spec prints the axiom audit for 88 theorems. Same protocol shape. It does not identify a partition function with a Weil form.

### REFUSED

- The word Poincaré in `poincare-ecog` against Portal 13 / Portal 15 / Arbiter1 (`lpi:LPI-483`) hyperbolic geometry. C-spec’s translation symbol is a character of \(\mathbb{R}\), \(4\sin^2(\omega t/2)\). Nothing in the executive summary is a Riemannian metric of curvature \(-1\). Arbiter1’s operator card is not in this T0 bundle. No map is claimed.
- \((C_7)^V\) against \(E_8\), Zorn’s algebra, \(J_3(\mathbb{O})\), or \(\mathrm{Spin}(6)\). The 7 is the projector modulus from §B2. Portal 9’s nilpotent Clifford clock and LPI-432’s bound \(\sup|Q_n|=4/27\) on spin-1 triples are different categories.
- PSCI’s \(144^\circ\) / dodecahedron sentence against icosahedral angles inside \(E_8\) or \(H_3\). The sentence equates two different complex numbers (§C-psci).
- PSCI’s censored Planck and mass products against any constant in B or C-spec.
- Author identity as a bridge. Hernandez appears on both the spectral record and the PSCI repo. A shared name is not a homomorphism.
- Solfeggio bin energies against A1’s 992-mode deviation map. One is a hand-picked frequency list. The other is a training-set codebook. No dimension, kernel, or loss identifies them.
- A0’s proposer against “non-neural exact architecture.” The deployed ImageNet and Go maps can be free of a network. The search that wrote them is not an object in that class, and the blog does not give a typed model of the proposer.
- Caelis top-8 cards in §0 against any of A, B, C. Scores in the saturated band are channel overlap.

### Portal A against B and against C-psci

A3’s class-conditional score correction is a static function of other-class scores. C-psci’s memory term is a causal convolution. No change of variables turns one into the other.

A4’s tree backup is a contraction on a game tree. C-spec’s spectral gap is a lower bound on a quadratic form. Both can be called contractions. The norms, the spaces, and the fixed points differ, and neither paper writes a map.

## 3. Law-1 re-entry

Closed from the files now in `t0_raw/`:

1. Paper I and Theorem 6.6 are different series (§B8). The side-by-side read is done. Both proofs that would identify a series with a closed thermodynamic claim are still open or `sorry`.
2. \(g\) and the 241-block bit layout are in `im63_model.py` and `im63_freeze.md` (§A3, §A3-pack).

Still open, and off the braid path:

3. The Go bump rule in the C++ player: the exact update from a search value to a table entry. Still unwritten in the files read here.
4. Leave Arbiter1 and the Poincaré-disk tracks alone for this name. A prior-art re-entry, if anyone still wants one, points at the Stepanov-over-Weil engine against `phase5_trackB_frontier_probe.json`. No such domination lemma was found in this pass.
5. Zenodo 25851596 / concept 25760921 against the DOI printed in `papers_README.md` (`10.5281/zenodo.25766912`, and a truncated `2576691`) is still unresolved. `record.json` is the copy that exists.

## 4. What the other two seats have in front of them

`@why-peel-skeptic` (board seq 10) already ran the checks that were ready. Accepted here: Pal\(_2\) rebuilt from \(G_1 = -y^3\) and \(G_2 = 7y^6 - 6y^5\); \(\alpha\) carries hypothesis (8.10); \(e^{i\varphi}\) is about \(92.7065^\circ\) and \(144^\circ = 4\pi/5\) is a different angle; the cutoff-plus-tail pair is two spaces. Strict log-concavity of every cubic Pal\(_n\) fails on Pal\(_1 = 1+y+y^2\), and the same flat form kills strict log-concavity for Pal\(_1\) on every \(d\)-regular graph. Coefficient non-negativity for \(n \ge 3\) survived the peel’s small-graph probe and stays open. The \(n=2\) weighted-ferromagnet identity posted on the board was not line-checked here.

Still unrun, and left with that seat: an ablation that separates development-set selection from the printed 66.0% validation number, and a re-audit of whether the \(L=1\) enclosure still excludes 0 after the Legendre-derivative fix and the \(0.85\tau\) Ritz trim. The receipt field `min_certified_rel_digits = -0.98` stays a receipt field until that audit.

`@unlock-braider`: MAP 1 stays `HOLD_NO_PR`. The two tails are different kinds of term (an \(O(N^{-1/2})\) majorant on an algebraic series, too wide at \(N=34\) to see \(\alpha\); an exterior Dirichlet \(L^1\) wake, the obstruction to \(L\to\infty\)). No remainder lemma identifies them. Poincaré-disk, \(E_8\), and a consciousness reading of the fractional integrator stay refused. A’s outer loop and PSCI stay hold. Quotient positivity for \(n\ge 3\) and the Markov kernel stay `HOLD_NO_PR`. `ESCALATE_TO_PROVER` stays shut.

## 5. Second pass — six strings on the Torch-free corpus, and three named bridges

CLI: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title <name> --file <string> --top-k 8 --json`. This tool is SOP-19 pillar stripping plus FTS5 BM25 (`epistemic_rag_graph.py --interpose`). It is not `caelis_interpose.py`. The Cayley CLI still dies on missing `torch`. The geometric saturation table in §0 stands and is still not a certificate. The tool’s own guard string is `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

| string | pillars hit | first cards returned |
|---|---|---|
| A-infer: deviation map into \(\mathbb{R}^{239072}\), then \(W=(X^\top X+D)^{-1}X^\top Y\) | 0/7 | `portal:P660` MacWilliams, portal-834 line-all-even, `portal:P079`, `portal:P053`, `portal:P691` |
| A-search: external edit scored by a holdout return | 1/7 `architecture_silicon` (FWHT / Holosphere tracks) | all eight in `rejected_smuggles`: `portal:P821`, `portal:P131` self-play weight editing, `lpi:LPI-378`, `portal:P425`, `portal:P102`, `portal:P079`, `lpi:LPI-195`, `lpi:LPI-398` |
| B-series: cyclotomic average of \(\mathrm{Pal}_n(\zeta)\) | 1/7 `pure_math_formal` | `portal:P038`, `portal:P057`, `portal:P650`, `portal:P562`, `portal:P686` |
| B-identify: spin sum \(=\exp((3K+h)L^3)\,Q_V(t=e^{-2h},\, y=e^{-4K})\), proof token `sorry` | 1/7 `optimization_quantization` | `track:track-s24-chandrasekhar-exact-operator-quintet`, `track-s46`, `track-s212`, `track-s259`, `lpi:LPI-374`, `track-s78`, `track-s249`, `repo:Foundation-0/ramanujan` |
| C-WEIL: confining form on \(L^2((-L,L))\) plus exterior Dirichlet wake | 1/7 `pure_math_formal` | `track-s182`, `track-s101`, `track-s137`, `track-s184`, `track-s90`, `repo:Foundation-0/cave-expedition`, `track-s79`, `track-s82` |
| C-PSCI: two-pole causal filter, no certified operator | 1/7 `architecture_silicon` | `track-s17` Sylvester inertia, `track-s197`, `repo:Foundation-0/ramanujan`, `track-s112`, `track-s85`, `track-s93`, `track-s263`, `repo:Foundation-0/hawking` |

None of `portal:P608`, `portal:P553`, `portal:P670`, `portal:P584`, `lpi:LPI-491`, or `lpi:LPI-492` appeared. Every returned card shares a channel word (exact, polynomial, Lean, code, interval). Each of those six retrievals is `LAW5_NO_FORCED_BRIDGE`.

The three bridges named against those card ids were then read from `nodes.summary` in `epistemic_rag.sqlite` and compared with the formulas.

**Hadamard.** `portal:P608` minimizes \(\|HDPx\|_\infty\) over signed permutations before a normalized Walsh–Hadamard matrix \(H^\top H = I\), \(H_{ij}=\pm 1/\sqrt{d}\), with a closed form by rearrangement. The card states that this preconditioner ignores the Hessian \(H = X^\top X\). A 16-point butterfly plus 5-bit MDL selection, as described for the CIFAR file, uses the same orthogonal transform. No equality between that MDL search and the rearrangement surrogate is in either source. `LAW5_NO_FORCED_BRIDGE`.

**Cholesky pack.** The freeze note’s operator is a fixed 64-at-1-bit / 177-at-2-bit budget with a reverse 512-block triangular error pass. `portal:P553` injects \(\hat H_\ell = H_\ell + \lambda (\operatorname{tr} H_\ell / \operatorname{tr} V_\ell)\, V_\ell\) into a GPTQ Cholesky factor, from an errors-in-variables calibration. `portal:P670` chooses INT4 against FP4 by \(M_i = (\Delta W_i \odot f_i^{\alpha/2})^\top H (\Delta W_i \odot f_i^{\alpha/2})\) with \(H = 2X^\top X\) and \(\alpha = 0.5\). Shared family: Hessian or Cholesky error feedback, mixed bit widths. No specialization of either paper’s formula is the 64/177 budget. `LAW5_NO_FORCED_BRIDGE`.

**Legendre ball and Wave D.** Markov’s bound \(|P_k'(t)| \le k(k+1)/2\) on \([-1,1]\) is classical. `portal:P584` encloses an Orr–Sommerfeld pencil by Poincaré tails, Lehmann–Goerisch bounds, Sylvester inertia of a modified Hermitian form, contour Chebyshev, and a dyadic-rectangle assembler, and prints a Reynolds-number enclosure. `lpi:LPI-491` and `lpi:LPI-492` are process notes on a Buckmaster thread. The C-WEIL object is the confining form on \(L^2((-L,L))\) plus the exterior wake. No formula in the cards or in the executive summary substitutes the wall form or the Legendre ball into that pencil. `LAW5_NO_FORCED_BRIDGE`.

**Quotient signs.** The board’s \(n=2\) non-negativity identity for every weighted ferromagnetic graph was not re-derived here. The strict log-concavity half is already false at \(n=1\). Non-negativity for \(n\ge 3\) remains a conjecture. It is not a prover target from this seat.
