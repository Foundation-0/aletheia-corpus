# Strike B — Simple or double zeros, finite inertia, and Note 000201

23 December 2026 · LPI-306 · Evidence from the saved challenge snapshot and local receipts

## Layer 1 · What we learned

**The arithmetic beats the saved record. The full proof is still open.** The accepted result in the snapshot is **130144/133253** (97.6668442737%). Keeping the same analytic setup and adding two polynomial tests gives **1821503/1864813** (97.6775151181%). That gains **0.0106708445 percentage points**. Lean checked the standalone arithmetic. The local logs stop before the full zeta proof finishes, so the higher number remains a candidate.

### How the record works

Count a simple zero once, a double zero twice, a triple zero three times, and so on. The question is what fraction of all those occurrences come from simple or double zeros. The opening bound, 83.96%, uses one piece of information about repeated zeros. Square each multiplicity before adding it up. This gives triple zeros a much larger cost, so a ceiling on that sum limits how many there can be. A mixture of singles and triples attains the resulting inequality exactly. Rearranging that same information cannot do better.

The record uses more information. It gives both occurrences of a double zero full credit and uses a weighted count of nearby zeros. Two polynomial tests, `x` and `x²`, extract information from that count. The proof accounts for how much the tests overlap, then tunes one number, `t`, to maximize a downward-opening parabola. This gives the record directly. It does not require a new estimate for the sum of squared multiplicities.

**What to try next.** Keep the same triangular weight and step window. Add `x³` and `x⁴`, then set `t = 3329760/1864813`. Once `x⁴` is present, the best coefficient on `x³` is zero. In this fixed model the first, second and fourth powers already reproduce every higher ordinary power's required response. More powers cannot raise the score. Finish checking this candidate first. A different kind of test, the marked detector `mk1 1 3`, gives a further small gain on paper and needs its own proof.

### What the tiny perturbation showed

In a finite model, a point on the line contributes a nonnegative square. Moving a pair off the line introduces a square with a minus sign. With four test coordinates, exact arithmetic still found that negative direction when the radius changed by just `10⁻⁸⁰`. With one coordinate it disappeared from view. The experiment shows why the tests must distinguish the points. It says nothing about where actual zeta zeros lie.

### What Note 000201 establishes

The note asks how large a collection of binary strings can be when every two differ in enough places. A linear program keeps counts of pairwise distances and relaxes the requirement that actual strings realize those counts. At relative distance one quarter its limiting rate rounds to **0.3496**. The note also proves that real codes fall strictly below that rate. Near the program's limit, the distance counts must oscillate in a way that actual codes cannot sustain.

The proof compiled with its shared dependencies. The lesson for Strike B is to test which information survives when a large problem is reduced to a few numbers. Two admissible distance tables can agree on all the moments we kept and still have different oscillations. Those moments cannot recover the note's test. We have no corresponding transfer theorem for the quotient program either.

---

## Layer 2 · Agent / Research Section

### 1. Evidence and challenge contract

| Gate | Verdict | Decisive evidence |
|---|---|---|
| P1, moment transfer and detector optimization | **PASS** for exact arithmetic | [Farkas log](receipts/farkas_simple_or_double.base.log), [Lean arithmetic](receipts/arithmetic.log) |
| P1, improved zeta theorem | **OPEN** | [Single-file build](receipts/single.log) and [shared build](receipts/common.log) both end during warnings |
| P2, finite zero-side forms | **PASS** with the rank qualification below | [Bareiss log](receipts/zeta_bareiss_inertia.base.log) |
| Note 000201, N0 | **PASS** with pinned dependencies | [Build and axiom lists](receipts/note_build.log), [independent checks](receipts/quadrature.log) |
| Law 5, direct operator transfer | **REJECT** for the moment projection, **unestablished** for quotient LP | [Collision](receipts/note_000201.base.log), [quotient controls](receipts/quotient.log) |

The [saved board](sources/simple-or-double), [track configuration](sources/boards.json), [submission](sources/submission.json) and [attestation](sources/attestation.json) identify ajp88's `ajp88-rh-simple-or-double-second-order`, verified 2026-12-20. The track is `simple-or-double`. Its opening is `2099/2500`. The generic [contract](sources/contract.json) also describes another track. Use [Low.lean](sources/Low.lean), [Multiplicity.lean](sources/Multiplicity.lean) and [CandidateSpec.lean](sources/CandidateSpec.lean) for these targets. The local spec sets `currentRecordKappa = 130144/133253` and `candidateKappa = 1821503/1864813`.

```lean
theorem candidate_strict_improvement :
    currentRecordKappa < candidateKappa

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T)

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T
```

These are asymptotic occurrence counts on `(T,2T]` and `(0,T]` under the site's RH foundation. The [incumbent verifier log](sources/verifier.log) records the interface dependency `RiemannFoundation.alpogeRH` before linking. The final export matches `riemannHypothesis` and all three targets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed after linking. Nanoda 0.4.32 checked 219,753 declarations and Lean's default kernel accepted the incumbent.

- Upstream `anthropics/zeta-23-lean` at `3635e74826a4c1fcece7d1cd2b6fa75e43a00510`, RH foundation `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`, Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- The incumbent's reference and solution **exports** have SHA-256 `eb2aa0c1e4f05434babd8e129c3ed18e54bfdadd37fee03530dc8869556b74b9` and `3931b06aead62698cbef9fd5b59eb911e15b0aeb4f8a9cb4f430f9ef59fffbea`. These hashes apply only to that submission.
- All 16 [saved source hashes](receipts/sources.sha256) matched. [unpack_record.py](unpack_record.py) checks the original [sources/Solution.lean](sources/Solution.lean) and its packet as data. [record.log](receipts/record.log) gives lengths, checksums and SHA-256 for all 11 decoded chunks. Chunk 5 defines `lowWeight`, chunk 9 supplies `cor63` and `record_of_bound`, and chunk 10 supplies SD-2.

### 2. P1 · Sharp limits of multiplicity moments

For positive multiplicities at distinct locations let $N=\sum m$, $L=\sum m\mathbf1_{m\le2}$, $S_j=\sum m^j$. For $N>0$,

$$
3m\le 2m\mathbf1_{m\le2}+m^2,\qquad
L/N\ge (3-S_2/N)/2.
$$

The Chirre–Gonçalves–de Laat input $S_2/N\le1651/1250+2\varepsilon$ gives $L/N\ge2099/2500-\varepsilon$. The verifier checks the implication. The analytic input is external to that calculation.

For caps $S_i/N\le c_i$, take nonnegative multipliers $y,z$ and require $\mathbf1_{m\le2}-a+ym+zm^2\ge0$. Rows 1, 2, 3 suffice because the slack increment at $3+r$ is $(y+6z)r+zr^2$. Summing with occurrence weights gives $L/N\ge a-yc_2-zc_3$. Set $a=1+y+z$ with $(y,z)=(1/2,0),(0,1/8),(1/4,1/16)$. All three match these feasible histograms exactly.

| Fraction $p=L/N$ | Single locations | Triple locations | $c_2=3-2p$ | $c_3=9-8p$ |
|---|---:|---:|---:|---:|
| 2099/2500 | 6297 | 401 | 1651/1250 | 1427/625 |
| 130144/133253 | 390432 | 3109 | 139471/133253 | 158125/133253 |
| 1821503/1864813 | 5464509 | 43310 | 1951433/1864813 | 2211293/1864813 |

The record exceeds the opening by **45661953/333132500**. To beat it from the second moment alone requires **$c_2<139471/133253$**, a reduction strictly greater than $45661953/166566250$ from the opening cap. A third-moment cap alone must satisfy **$c_3<158125/133253$**. If both caps allow the record row, that row blocks any strict improvement from those constraints together. These are sharp thresholds for the abstraction. They do not assert that zeta realizes the histograms or that the record proves these caps.

#### Fourier tests and a separate conditional route

[verify_farkas_simple_or_double.py](verify_farkas_simple_or_double.py) solves normalized polynomial autocorrelation trials on $[0,1]$ using $\int p=1$ and cost $\int p^2+\iint |u-v|p(u)p(v)\,du\,dv$. Shifted tents use coefficient $1/16$ and nonpositive tails.

| Test | Cost $c$ | $(3-c)/2$ |
|---|---:|---:|
| Degree 0 | 4/3 | 5/6 |
| Degree 2 | 531/400 | 669/800 |
| Degree 4 | 51880/39081 | 65363/78162 |
| Degree 6 | 40220425/30297888 | 50673239/60595776 |
| Shifted tents, support ±2 | 35/24 | 37/48 |
| Shifted tents, support ±3 | 3/2 | 3/4 |

A useful analytic obstruction applies to the usual sign-restricted cost. Assume even $f\ge0$, $f(0)=1$, $h=\widehat f\le0$ for $|u|\ge1$, with Fourier inversion and Poisson summation valid in the $2\pi$ convention. Then $h(0)\ge\sum_n h(n)=\sum_n f(n)\ge1$. Put $H(u)=(1-|u|)_+$. Discarding the nonpositive tail gives

$$
c=h(0)+\int_{-1}^1 |u|h(u)\,du
\ge 1+\int f(x)\bigl(1-\mathrm{sinc}^2(\pi x)\bigr)\,dx
\ge 1+\frac{h(0)-h(1)}6\ge\frac76.
$$

Here $\mathrm{sinc}(y)=\sin(y)/y$ by continuity at zero. For $|x|\le1$, integrate $1-\cos(2\pi ux)\ge u^2(1-\cos(2\pi x))$ against $2(1-u)$ on $[0,1]$, using concavity of sine on $[0,\pi]$. For $|x|>1$, $1-1/\pi^2>1/3$ suffices. Thus this route gives **at most 11/12**. This derivation is separate from the script's rational comparison and makes no claim of sharpness for the Fourier class.

**Conditional only.** If the outer weighted pair correlation averages to one, two unit cells with weights $(1/2,1/2)$ give $c=13/12$, hence $23/24$. Three with $(3/10,2/5,3/10)$ give $c=31/30$, hence $59/60$. The latter autocorrelation has outer mass $21/50$. To beat the record it suffices to prove its limiting weighted mean excess over one on $1<|u|\le3$ is strictly below $266435/8394939$, since $31/30+(21/50)E<139471/133253$. No such estimate is in the receipts.

### 3. P1 · Reconstructing and improving SD-2

The inherited name `DistinctBound` now bounds the weighted complement of `lowWeight m = 1[m≤2]`. Both occurrences of a double zero count. The three classes are simple, double and higher. The original proof uses `inputsM_of_RH`, `cor63`, then `record_of_bound` to reach both windows. The limiting parameters are $(1/2,1)$. Keep one Fejér letter $J$ with weight $1-u$ on $0<u\le1$, one unit step window and $v=(1-t)-tJ$ for $t\ge0$. The class identities and positivity constraints stay fixed. Only the detector list changes.

In the standard monomial normalization the mixed terms, Gram matrix and score are

$$
a_j=\frac{j+2}{2(j+1)},\quad b_j=\frac1{24}-\frac1{12(j+1)}-\frac1{8(j+1)(j+3)},\quad
\Delta_j=(1-t)a_j-tb_j,
$$
$$
D_{ij}=\frac1{12}+a_i a_j+\frac{ij}{6(i+j-1)},\quad
\sigma=(1-t)^2-1+\frac{t(1-t)}3+\frac{t^2}{12},\qquad
B(t)=\Delta^\top D^{-1}\Delta-\sigma.
$$

The two pairings are $-1/6,1/12$. The first four $b_j$ are $(-1/64,1/180,1/64,3/140)$. The verifier reintegrates the mixed terms, rescales the first six packed Gram rows by $2^{i+j}$ entrywise and checks exact solves with positive pivots.

For the incumbent, $D=\left(\begin{smallmatrix}13/16&3/4\\3/4&3/4\end{smallmatrix}\right)$. Thus
$B_2(t)=19/27+(991/3240)t-(133253/1555200)t^2$.
The vertex gives the attested fraction. No new pair-correlation band is used.

| Powers 1 through K | det D | Maximizing t | Score | Gain over incumbent |
|---|---:|---:|---:|---:|
| 1 | 13/16 | 1552/861 | 2512/2583 | −1430416/344192499 |
| 2 | 3/64 | 237840/133253 | 130144/133253 | 0 |
| 3 | 1/2560 | 1902720/1065619 | 1040867/1065619 | 14731215/141996928607 |
| 4 | 1/2688000 | 3329760/1864813 | 1821503/1864813 | 26516187/248491926689 |
| 5 | 1/28449792000 | same | same | same |
| 6 | 1/3312238583808000 | same | same | same |

For four detectors the coefficient of $t^2$ becomes $-1864813/21772800$ and the other two coefficients stay fixed. The exact certificate is

$$
\frac{1821503}{1864813}-B_4(t)=\frac{1864813}{21772800}
\left(t-\frac{3329760}{1864813}\right)^2,\qquad
D^{-1}\Delta(t_*)=\frac{(-741600,-689295,0,104055)^\top}{1864813}.
$$

**Why higher powers stop helping.** For every standard row $j\ge1$, the closed formulas above satisfy
$$
D_{j1}(4/3-349t/360)+D_{j2}(181t/4320-4/9)+D_{j4}t/32=\Delta_j(t).
$$
The derivative term in $D$ is the Gram matrix of $j x^{j-1}/\sqrt6$ on $[0,1]$, positive definite for any finite list of distinct positive powers. The other terms are positive semidefinite. Consequently the zero-padded vector solves the unique normal equations for every finite extension containing 1, 2 and 4. The score cannot change. Python checks rows 1–32 at both endpoints of the affine identity. Lean proves the cleared polynomial identity for arbitrary indices. This argument assumes the displayed standard formulas, fixed letter and window. The arithmetic file does not derive the analytic formulas from zeta.

**Marked experiments.** [verify_marked_extension.py](verify_marked_extension.py) checks the packed 24-row table, including all six standard rows, and uses rational beta integrals for the other 18. Adding `mk1 1 3` to powers 1, 2 and 4 gives the strongest single gain tested. Its mixed terms are $-11/7680,31/114688$, with $t=1484876171184/831554354651$ and score **4061265542324/4157771773255** (97.6788954230%). All 24 rows give 97.678944493980% truncated. The [complete marked receipt](receipts/marked_extension.base.log) gives every trial, the full exact fraction, optimizer and 24 weights in source order. The marked mixed terms still require analytic verification in Lean.

### 4. Which Lean checks completed

| Artifact | SHA-256 of source | Receipt and scope |
|---|---|---|
| [Arithmetic.lean](Arithmetic.lean) | `78ca84f64fee99c11d4260d4d92b1aa94cfc460ea5ed460cab66662d7fe75259` | [arithmetic.log](receipts/arithmetic.log) records Lean 4.35.0 and **leanchecker --fresh RC=0**. The five printed axiom lists for `benchmark`, `squareIdentity`, `normalEquations`, `strict`, `residualZero` stay within the three allowed axioms. |
| [FourDetectors.lean](FourDetectors.lean) | `8b96c5874f2d466cfeb1ec60144071e34aab827b53b964d6c689c7407648189f` | The extension imports `Common`. [common.log](receipts/common.log) stops in chunk 3. No completed `Common.olean` or standalone extension receipt. The isolated [.build/MatrixCheck.lean](.build/MatrixCheck.lean) covers selected algebra and integration only. Its empty log supplies no independent exit code. |
| [Solution.lean](Solution.lean) | `74892b310e2c2d1d655c9246b6718f7f5a7d854d28ba046fbdc411ea08531987` | [single.log](receipts/single.log) records this hash and stops in chunk 1. [assemble.py](assemble.py) reproduces the candidate byte for byte. No completed candidate compilation, fresh replay, matched export or nanoda acceptance is recorded. |
| [Reference template](sources/Low.lean) | `af0ac30312110c8f2e1d8963a3c44f8d3045f458e0edfc6b521a90c7d5f7f9c5` | [reference.log](receipts/reference.log) records **REFERENCE_RC=0**. The three `sorry` warnings are statement placeholders in the trusted reference. This checks preparation of the target statements only. |

The original [board source](sources/Solution.lean) has SHA-256 `23a74989deb0cfd7d67ff62be4ba63847088fa3f60df8c2768abf08739d0c2ef`. The root candidate retains upstream notices and [Apache-2.0 licensing](sources/LICENSE-APACHE-2.0.txt). Both local assembly outputs and the staged arithmetic input matched their saved build copies. No heavy Lean build was repeated during this pass.

### 5. P2 · What exact inertia detects

[verify_zeta_bareiss_inertia.py](verify_zeta_bareiss_inertia.py) constructs a finite zero-side model independently of P1. For $z=r e^{i\phi}$ with rational $r,\tan(\phi/2)$, write $(z^j+z^{-j})/2=a_j+i b_j$ for $0\le j<d$. An on-line site contributes $m aa^\top/d$ to $P$. An off-line pair contributes $2m(aa^\top-bb^\top)/d$ to $Q$. With independent evaluation columns for $s$ on-line sites and $p$ pairs, Sylvester inertia of $P+Q$ is $(s+p,p,d-s-2p)$ in **positive, negative, zero** order. Positive multiplicities scale the blocks without adding directions.

| Model | d | Inertia |
|---|---:|---|
| Four on-line locations, one doubled | 5 | (4,0,1) |
| Two on-line locations and one pair | 5 | (3,1,1) |
| One on-line location and two pairs | 5 | (3,2,0) |
| Two pairs only | 4 | (2,2,0) |
| One site and a pair at $r=1+10^{-k}$, $k=1,8,24,80$ | 4 | (2,1,1) |
| Same four perturbations, constant test only | 1 | (1,0,0) |
| Pair coalesced at $r=1$ | 4 | (2,0,2) |

The implementation clears denominators, pivots by congruence, adds basis vectors for nonzero blocks with zero diagonal, checks every Bareiss division and uses the sign of the pivot times the previous pivot. Newton identities and sign variations of the real-rooted characteristic polynomial independently check inertia. Controls include all 729 symmetric ternary 3×3 matrices, all 16 four-site masks, singular and isotropic pivots, malformed inputs and a deliberately inexact division.

The [full P2 log](receipts/zeta_bareiss_inertia.base.log) preserves the rational lower bounds for
$$
\operatorname{rank}P\ge2\operatorname{tr}P+4\operatorname{tr}Q-4n_+(Q)-\|P+Q\|_F^2.
$$
Several bounds are negative and therefore vacuous even when inertia separates the sites. With deficient rank, a negative direction still witnesses a pair in this model, but absence of negative directions cannot exclude one. There is no prime-side estimate, infinite-tail control or inference about RH here.

### 6. Note 000201 · N0 audit

The [sparse audit](receipts/note_audit.log) identifies `anthropics/crypto-notes` commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, tree `d2d099f5614a1768c970c6b6ef019b54d039fa43`, directory `notes/000201-delsarte-lp-limit`. Its 127 tracked files included 90 Lean, four Python and 17 TeX files. The lexical scan found none of `sorry`, `axiom`, `admit`, `unsafe`, `native_decide`, `run_cmd` or `extern`.

1. **Sparse Lake invocation failed, RC=1.** [note_lake.log](receipts/note_lake.log) names the missing sibling package `000017-index-of-encryption-and-complexity-notes`. The sparse tree alone cannot build the project.
2. **Dependency-complete N0 passed, NOTE_RC=0.** [audit_note_build.py](audit_note_build.py) compiled the unmodified sources using local shared dependencies, Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. [note_build.log](receipts/note_build.log) records **142 modules** (90 note, 52 shared) and **32 axiom lists** confined to `propext`, `Classical.choice`, `Quot.sound`. This is a compilation and transitive axiom audit. No separate nanoda or fresh-kernel replay is claimed for the note.
3. All 90 note source hashes matched [note_modules.sha256](receipts/note_modules.sha256) before the clean sparse checkout was removed. [note_optimum.log](receipts/note_optimum.log) matched the supplied output byte for byte, RC=0. That example uses $(N,d)=(600,200)$, rate 0.2301, a different distance from the quarter-distance limit.

**What the checked theorems say.** For $0<\delta<1/2$, `limit` proves $\log_2 LP(N,\delta)/N\to R_*(\delta)$. The program maximizes $\sum A_w$ with $A_0=1$, nonnegative entries, vanishing short distances and nonnegative MacWilliams coefficients. By `gap`, some $c(\delta)>0$ bounds every sufficiently long binary code of relative distance at least $\delta$ by $2^{N(R_*(\delta)-c(\delta))}$, including nonlinear codes. The LP therefore overestimates achievable size exponentially. The theorem gives no explicit numerical gap here.

The two branches meet at $1/2-1/\pi$. At distance $1/4$, take the root of $\beta(k)=1/4$ on the decreasing branch. With elliptic modulus $k$ and $k'=\sqrt{1-k^2}$,

$$
\beta(k)=\frac12-\frac{E(k)-(1-k^2)K(k)}{\pi k},\qquad
R(k)\log 2=\frac{\log 2}{2}-\frac{\log k}{4}
-\frac{(1-k^2)K(k)K(k')}{2\pi}.
$$

Lean's `at_a_quarter` states $|R_*(1/4)-0.3496|<0.00005$. [verify_note_000201.py](verify_note_000201.py) encloses the root and rate using 220 positive series terms, geometric tail bounds, rational bounds for π and logarithms, and outward rounding. The endpoints below are exact decimals.

$$
0.87351896893268236<k<0.87351896893268237,\qquad
0.3495989460321838<R_*(1/4)<0.3495989460321840.
$$

Independent [60-digit quadrature](receipts/quadrature.log) of the original integral gives $0.34959894603218387680188552582485367$. Separate finite checks at $d=N/2$ give LP values 16, 24, 32, 40 for $N=8,12,16,20$. The primal has masses $(1,2N-2,1)$ at $(0,N/2,N)$. The dual polynomial $1+K_1+K_2/(N/2)$ in the Krawtchouk basis attains the same value $2N$.

### 7. Law 5 · Does the operation survive projection?

Near the LP curve, `no_excess` controls histogram entries relative to the binomial profile. `ripples` and `curve_is_biased` force oscillation at selected frequencies beyond the Elias–Bassalygo distance. For actual codes with the required size and binomial control, `codes_are_unbiased` suppresses those frequencies. This incompatibility drives the strict gap.

A direct transfer through the retained statistics requires the ripple to be constant on each fiber of the projection. At $(N,d)=(8,2)$, take these LP-feasible generating polynomials.

$$
A(z)=1+(z^3+6z^5+z^7)/16,\qquad B(z)=1+(4z^4+4z^6)/16.
$$

Their difference $z^3(1-z)^4/16$ kills moments 0 through 3. The low statistic $\sum_{w\le2}wA_w$ is zero for both. All MacWilliams inequalities pass. Yet the squared moduli of
$$
\frac{2^N}{\sum A_w}\sum_{w=1}^N A_w x^w(1-x)^{N-w}e^{iw\theta}
$$
at $(x,\theta)=(1/3,\pi/2)$ are **200704/387420489** and **262144/43046721** respectively. The [exact collision](receipts/note_000201.base.log) rules out even nonlinear recovery from these statistics on the feasible set. It leaves open richer projections and does not claim these two examples are near the limiting curve.

[quotient.log](receipts/quotient.log) records two RC=0 controls, including the 32-state example with values 64, 112, 124 against exact 124, and `PASS_CERT` with SHA-256 `29b99332981c2ad709a7d778e42b60cc82c1f73cc8697788239e4db129335673`. These verify the local examples. No map preserving the MacWilliams constraints, ripple and objective was exhibited for quotient LP or the zeta detectors. The reusable method is to test projections with exact separating examples and verify dual certificates independently.

### 8. Replay receipts and next work

One isolated copy of [run_checks.sh](run_checks.sh) ran during this wrap-up. All 14 generated logs matched the originals byte for byte, including [r4.log](receipts/r4.log) and [quadrature.log](receipts/quadrature.log). Each script had **zero AST Assert nodes** and **RC=0** in `-I -B`, `-I -O -B` and `-I -B -W error`. The hashes below cover stdout in each mode.

| Verifier | Common SHA-256 |
|---|---|
| [Farkas](verify_farkas_simple_or_double.py) | `5f093f502a2bdbf07f6024f11ce54c114206c3996cb584a1781949f4568550b0` |
| [Bareiss](verify_zeta_bareiss_inertia.py) | `7a0ec1b4d41fff4870fd9ea66367d295a7cd9f3fef4cea175f097a25dbc753a2` |
| [Note](verify_note_000201.py) | `c94c8e22a86574ad5ccb123fc3482a7662f7cd9e859e9d06a37e7a344f06fa4b` |
| [Marked](verify_marked_extension.py) | `de41357ce63f7a46d4473fd8f006586ae5fb088d150d720446e2dc801f9b4b5c` |

1. **Finish the four-detector proof first.** With the staged spec, reference and runtime, run the following [replay.sh](replay.sh) sequence in a longer session. Stop at the first failure and retain each exit code. For isolated debugging the split path is `common` then `candidate`. Check `gram_eq`, `J3`, `J4`, `column_eq` and `wellFormed` before the final `cor63` application.

   ```bash
   ./replay.sh single &&
   MODULE_DIR=single ./replay.sh fresh &&
   MODULE_DIR=single ./replay.sh export &&
   ./replay.sh check
   ```

2. **Require the linked evidence for a theorem claim.** Save target matching, the three-axiom audit, nanoda and Lean export acceptance, and new export hashes. Board acceptance requires its own attestation.
3. **Then test the marked gain.** Prove the two mixed moments for `mk1 1 3`, verify its Gram row and admissibility, and repeat both window proofs. Further ordinary powers cannot improve the fixed model. A wider Fourier approach needs the separate outer-band estimate in §2.
