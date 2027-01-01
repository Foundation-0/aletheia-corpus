# COSMIC_MOCKINGBIRD_T0

Phase-1 excavation only. No Lean boilerplate, no R4 packaging. Date of reading: 2027-01-01.

Raw dumps live in `raw_t0/cosmic_censorship/` and `raw_t0/mockingbird/`. The grid probe is `raw_t0/mockingbird/probe_grid.txt` together with the exact-fraction prefix in `raw_t0/cosmic_censorship/probe_out.txt`. Corpus queries used `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` (2058 nodes, 30286 edges).

## Portal B — what the page and the PDF say

`https://www.alphaxiv.org/abs/2612.cosmic-censorship` indexes one PDF from `openai/math`:

- Title: *Vacuum Gravitational Collapse I: Failure of Weak and Strong Cosmic Censorship in Vacuum*
- Author field: **OpenAI** (no personal names on the PDF info dictionary)
- CreationDate: Wed Dec 30 16:56:13 2026 CST
- 732 pages, pdfTeX-1.40.25, 37413 extracted lines
- Pinned tree used here: `openai/math` commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`
- Path: `preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf`

alphaXiv's own blurb: this is paper I of six, indexed from OpenAI's GitHub. The abstract, in the author's words: an open set of smooth vacuum data in four dimensions on which weak and strong cosmic censorship both fail; no black hole in the maximal Cauchy development; light from arbitrarily large curvature reaches every direction at infinity before a finite last Bondi time; almost every freely falling observer crosses a smooth part of the Cauchy horizon; the development admits a continuum of conformally inequivalent maximal smooth vacuum extensions; incoming waves can start from an exactly flat early past.

Theorem A fixes a large finite integer \(r\) and produces a nonempty open set of smooth vacuum data on \(\mathbb{R}^3\) in a finite-order topology. Visibility: the maximal development \(M\) is past-complete, every event signals \(\mathcal{I}^+\), the black region is empty, and there is no closed immersed weakly future trapped surface. \(\mathcal{I}^+\) is a finite continuous Bondi cut \(u<U(\theta)\). A null geodesic and a timelike geodesic reach a singular end in finite parameter; Jacobi volumes go to zero; the Kretschmann scalar is unbounded above and below. One generator \(\gamma_*\) is left undecided for smooth passage. The futures clause states a family of cardinality \(2^{\aleph_0}\).

### Mechanism, stripped

1. **Two clocks, one rim.** Contracting chamber \(I\) (clock \(\tau\) increasing toward the singularity) and expanding chamber \(E\) (clock \(t\)). They meet at the rim \(t=-\tau\). Rescaled metric \(g\) on the cylinder; physical metric \(\hat g=e^{2\ell}g\). The echo \(\ell\mapsto\ell-P\) is periodic for \(g\). The paper's sentence (Za1 / Za3.1): "A periodic model in logarithmic scale gives a discretely self-similar physical spacetime." Invariance for every period is continuous self-similarity. A field pulls back by the echo with a Bloch twist \(z\).

2. **Radial fold.** In a scaled collar the null cones contain the quadratic term \(c_2 X^2\) (equation (2.1)). A past path at height \(X_0>0\) lasts at most \(1/(c_2 X_0)\) units of \(T\), because \(\int_{X_0}^{\infty} dX/(c_2 X^2)=1/(c_2 X_0)\). The longitudinal return is written \(a\mapsto a+d-a^2+O(a^3)\). Fixed points solve \(a^2=d\). They coalesce at \(d=0\). That is the critical-point equation of Arnold's \(A_2\) generating family \(F=x^3/3+ux\) under \(u=-d\), \(x=a\). It is a one-dimensional fold of the radial clock. Section 1.5 says two fixed points of the ray return approach a double root and must stay distinct, or a fixed error overwhelms the splitting.

3. **Two-bank gravitational-wave computer.** Section 1.5 and Vb1.1: disjoint optical banks alternate. One writes while the other's delays and wavelength change. Wave amplitudes encode binary digits. Four copies of each digit spectrum are aligned. The restoring map fixes \(0\) and \(1\) with vanishing derivative at both, so first-order transmission error does not accumulate across arbitrarily many scale updates. Vh implements that rule as a universal Turing machine on tape letters (local update, polynomial time overhead). The midpoint-finding pulse recurrence is \(F(1)=1\), \(F(n)=3n/2+1+F(n/2)\), which closes as \(F(n)=3(n-1)+\log_2 n+1\) for \(n=2^k\). Checked through \(n=2^{11}\).

4. **The polynomial (Vi1.1), checked exactly.** For \(z\ge 0\),
   \[
   \varphi(z)=\frac43 z^4-\frac13 z^{16}.
   \]
   Then \(\varphi(0)=0\), \(\varphi(1)=1\), \(\varphi'(0)=\varphi'(1)=0\), \(\varphi''(1)=-64\neq 0\). Contact order is 2. The fixed point at \(1\) is superattracting (multiplier \(0\)) and is a simple root of \(\varphi(z)-z\), because \((\varphi(z)-z)'(1)=-1\). Degree \(r_{\mathrm{CA}}\) is a positive power of four; \(\varphi\) is the outer profile, and \(\Psi_j(v)=\varphi(H_j(|v|^4))\) agrees with the Boolean rule on bits. This is not the Newton–Schulz triple jet below.

5. **Plate count that Hutchison quotes.** Vb2.2, verbatim structure: \(M_l=2^{h_l^{-1/10}}\), an integer by the choice of \(b_Y\). The logarithm of the number of cycles sits between \(h_l^{-0.04}\) and \(h_l^{-0.30}\) for large \(l\). The numeral \(2^{1024}\) is not in this sentence.

`lean/docs/390.md` lists six papers (I–VI, all dated December 30, 2026) and eight comparator rows in seven Lean files:

| Row in `390.md` | File |
|---|---|
| Joint WCC+SCC failure | `CosmicCensorship.lean` |
| Full visibility, last-cut geometry, equal-power branching | `CauchyHorizonBranching.lean` |
| Creased horizon with an open black region | same file, second theorem |
| Smooth crossing near AdS | `AntiDeSitterCosmicCensorship.lean` |
| Focusing of light by vacuum waves through caustics | `VacuumWaveFocusing.lean` |
| Stable visible singularities | `StableNakedSingularities.lean` |
| Causally unrelated singularities on a closed Cauchy surface | `MultipleVacuumSingularities.lean` |
| Distinct thresholds for formation and concealment | `BlackHoleFormation.lean` |

The same `ComparatorChallenges/` tree also holds the Navier–Stokes family (`NavierStokes.lean`, `NavierStokesStableBlowup.lean`, `NavierStokesPrescribedBlowup.lean`, and the alternating / velocity / viscosity / vorticity siblings). `NavierStokesStableBlowup.lean` is titled "Stable first singularities for unforced Navier–Stokes on \(\mathbb{R}^3\)". RAG node `lpi:LPI-463` already records Family 388 (unforced 3D blowup) and Family 390 (this censorship cluster) as one drop on commit `a2bbc6fd`.

### What the 737-line challenge actually states

Read `lean/ComparatorChallenges/CosmicCensorship.lean` at that commit. It is a self-contained statement, not the solution.

- `WideNorm.wtSq` weights dyadic annuli by `(scale n)^w`. `wideSq j d = wtSq j 1 (h) + wtSq (j-1) 3 (k)`. Weight 1 on the metric perturbation, weight 3 on the second fundamental form.
- `Lor.MG` extends `DevAt ∞` and is terminal against any other development of class `DevAt 40` with the same Cauchy data (`terminal40`).
- `FiniteArrival`: along every future-complete light ray, parallel-transported transverse null rays have finite remaining affine length and a finite limit. No conformal compactification is required for that predicate.
- `Singular`: a causal geodesic on \((a,0)\) with \(t^2|K|\) unbounded as \(t\to 0^-\), null or unit timelike according to a boolean.
- `SmoothExtension`: one larger set \(S\supset M\), vacuum, strongly causal, whose future Cauchy horizon is exactly \(S\cap\partial M\) and is nonempty.
- `theorem cosmicCensorship` says: for all sufficiently large finite \(j\) there is a nonempty `WideOpen j` set of data whose maximal development satisfies past-completeness, visibility of every event, `FiniteArrival`, both singular geodesics, and `SmoothExtension`. The proof line is `sorry`.
- `CosmicCensorship.json` permits only `propext`, `Quot.sound`, `Classical.choice`, and sets `enable_nanoda: true`. Solution module named in the JSON: `OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.CosmicCensorship`.

The \(2^{\aleph_0}\) clause of prose Theorem A is not the theorem DigitalMeatbag replayed. `390.md` places equal-power branching on `CauchyHorizonBranching.lean`.

### DigitalMeatbag replay (one challenge)

`DigitalMeatbag/cosmic-censorship-validation`, Anthony Vargo, Quantum Pineapple LLC. Report read from `reports/verification-report.md`.

- Pinned commit `a2bbc6fd…`, Lean v4.34.1, Comparator v4.34.0, Nanoda 0.4.33.
- Both the Lean kernel and Nanoda accepted the solution. Comparator exit 0.
- Wall time 1 h 16 min 57 s, GNU time max RSS 21.22 GiB.
- The report says this is one challenge, not the rest of the family guide, and not a semantic review of the PDF.
- A later note checks the challenge file blob: 21027 bytes, SHA-256 `f2c0662bcf1575d9d0ee7d7fee1c4aae8c54fb11fece34499c82e7117b497807`.
- Lexical estimate quoted there: about 4295 reachable local solution modules, about 2.41M lines. I did not rebuild them. I did not open the solution module.

Law 1 on `openai/math` at query time: `private=false`, default branch `main` only, open PR list empty, open issue list empty. The preprint directory contains the six vacuum papers (entries 785–790 of that listing) among a much larger public preprint tree.

### Comparison with LPI-483 / lukehutch

`https://www.alphaxiv.org/abs/2701.physical-cosmic-censorship-vacuum-singularities` and `github.com/lukehutch/no-naked-singularities`:

- Author: **Luke Hutchison**, submitted 1 Jan 2027. Different person, later date.
- Not an earlier version of Family 390 and not a coauthor draft. It is a complementary regime theorem aimed at Family 390.
- His README concedes the classical scale-free status: Family 390 is an \(\hbar=0\), \(\ell_P=0\) statement about \(\mathrm{Ric}(g)=0\). The attack is physical realizability at \(\Phi_{\mathrm{vac}}=\ell_P^2 c>0\).
- Tier I (no holographic axiom): pair creation ends a strict vacuum at the electron Compton length; graviton occupation falls below one per cell; Margolus–Levitin and pure scale-counting bound the embedded computer; Compton saturation gives a minimal kugelblitz \(M\ge m_P/\sqrt{2}\), horizon area \(8\pi\ell_P^2\).
- Theorem 8 (`refute_f390_unconditional`, `finite_echo_amplification_window`) is the part he marks unconditional: the infinite DSS cascade, the calendar, and the frequency-space memory are excluded, and a finite echo window remains.
- Theorem 9 (`uv_regular_collapse_classification`) is conditional on \(L_{\mathrm{curv,min}}\ge\ell_P\) and completeness of \(\mathcal{I}^+\) in the absence of singular tips. Under those hypotheses he replaces Paper VI's five singular regimes by three non-singular regimes. Completeness of \(\mathcal{I}^+\) is an assumption of Theorem 9, not a consequence of \(\mathrm{Ric}(g)=0\). The README says the split was made "to guarantee zero circularity." The conditional theorem does not by itself prove weak cosmic censorship for the vacuum Einstein equation.
- Repo snapshot: public, branch `main` only.

Arithmetic shadows of numbers he prints, checked here, not a re-derivation of the estimate tower:

| Claim | Check |
|---|---|
| \(e^{16}\approx 8.89\times 10^6\) | \(e^{16}=8.8861105\times 10^6\) |
| \(2^{1024}\approx 1.80\times 10^{308}\) | \(1.79769313\times 10^{308}\) |
| \(6\cdot 2^{1024}\approx 1.08\times 10^{309}\) | \(1.07861588\times 10^{309}\) |
| \(\ln(R_H/\ell_P)\approx 140.29\) | 140.290 at \(H_0=67.66\,\mathrm{km\,s^{-1}\,Mpc^{-1}}\), \(\ell_P=1.616255\times 10^{-35}\,\mathrm{m}\), \(c=299792458\) |

\(M_l\ge 2^{1024}\) uses his lower bound on how small \(h_l\) must be. Paper I only forces \(h\) "sufficiently small" and writes the exponent \(-1/10\). That instantiation stays on his side of the wall until the estimate tower is unwound.

### T1–T4 for Portal B

- **T1.** The replayed Lean conjunction (open finite-order vacuum data, past-complete visible development, finite arrival, two singular geodesics, one smooth strongly causal extension) is a machine-checked statement at the pinned commit, accepted by two kernels according to Vargo's report. The local algebraic identities above (\(\varphi\) jet, fold equation \(a^2=d\), pulse delay \(F(n)\), past-time integral) are exact and were recomputed here.
- **T2.** Physical realizability at \(\hbar>0\) is a separate claim. Hutchison's Tier I obstructions are regime exits from the scale-free construction, not corrections of the \(\hbar=0\) formal statement. The \(C^{40}\) terminality and the gap between `SmoothExtension` and the prose continuum are scope boundaries inside the formalization, not arithmetic errors.
- **T3.** Treating Theorem 9 as an unconditional proof that naked singularities cannot occur imports the completeness of \(\mathcal{I}^+\) and a curvature floor. Treating the DigitalMeatbag replay as a check of all eight rows, or of the \(2^{\aleph_0}\) clause, overreads `390.md` and his own abstract.
- **T4.** No false bedrock found in \(\varphi\), the fold equation, or the quintic comparison below. The unread solution module (2.41M lines) is not a bedrock; it is unchecked by this seat.

### Bare operators and collisions

**Kept, typed.**

- Fold \(a^2=d\) equals the \(A_2\) critical set \(x^2+u=0\) with \(u=-d\). One-dimensional. Falsifier: if the angular vector field \(B=b_0\nabla_{S^2}F\) in (2.1) is not the Legendre projection of that generating family, the Arnold identification stops at the radial clock. `VacuumWaveFocusing.lean` is titled as focusing through caustics; this seat did not read its theorem body, so the title is not the map.
- DSS echo \(\ell\mapsto\ell-P\) is the same kinematic monodromy Buckmaster-type blowup uses on a log-cylinder. It sits in the same git tree as Family 388. It is not an identification of \(\mathrm{Ric}(g)=0\) with the Navier–Stokes residual. Family 390 contracts symbol error by \(\varphi'=0\) at the bits. A Navier–Stokes computer-assisted profile contracts by a fixed-point certificate in a weighted space. Shared obstruction: the scale-to-scale transfer has to kill the unstable jet, or the echo falls apart.
- \(\varphi\) lies on the critical-jet stratum (\(\varphi'(0)=\varphi'(1)=0\)), which is inside the discriminant locus \(\Sigma\) of maps with a degenerate critical point, not in the Vassiliev complement \(\mathcal{P}_d\setminus\Sigma\). Incidence, not a complexity lower bound. Contact order 2 because \(\varphi''(1)=-64\).

**Refused.**

- "Both mention singularities" as a bridge from this vacuum construction to Buckmaster's enstrophy cascade, beyond the echo monodromy just stated.
- "Both mention caustics" as a bridge to Vassiliev discriminants or to chord-diagram weight systems.
- Any map from the two-bank Turing machine to Borel prognostics, section-conglomerability, or Borel–Écalle resurgence. The tape is a finite local rule.
- Hutchison Theorem 9 as a disproof of the \(\hbar=0\) theorem.

**Verdict.** `HOLD_NO_PR`. The classical statement that was replayed is already accepted upstream. The fold and the restoring jet are references for the Arnold seat, not a patch.

## Portal C — Mockingbird in the author's words

`github.com/GrigoryEvko/mockingbird`, public, MIT, default branch `main` only, 0 pull requests, 0 issues. Created 2026-12-30, pushed 2026-12-30T22:00:53Z. Description: "The Mockingbird optimizer: Muon with NorMuon and a certified fp16 Newton-Schulz for 2-D weights, AdamW for 1-D weights."

README mechanism, one optimizer for every parameter:

1. Non-finite momentum is replaced by 0; non-finite gradient is replaced by the momentum.
2. \(M\leftarrow\beta M+(1-\beta)G\), Nesterov \(N=(1-\beta)G+\beta M\).
3. \(F=\mathrm{NS}(N)\) with S4 normalization \(X_0=N/(\|NN^\top\|_F^{1/2}\cdot 1.0125+10^{-7})\) and a certified schedule.
4. NorMuon rescales the long side by \(\mathrm{rsqrt}(v)\) and puts back the norm of \(F\).
5. \(U=0.2\sqrt{\max(m,n)}\,\mathrm{NorMuon}(F)\), then decoupled decay and \(W\leftarrow W-\mathrm{lr}\,U\).
6. Rank 0 or 1 parameters take AdamW.

The iteration on a matrix is \(X\leftarrow(aI+bA+cA^2)X\) with \(A=XX^\top\). On a singular value this is the odd quintic \(g(\sigma)=a\sigma+b\sigma^3+c\sigma^5\). Storage during the certified kernel path is the split \(X=\hat X+2^{-6}\hat R\) with both pieces in FP8 E4M3. `chunk_norm` accumulates \(\sum\lceil x^2\cdot 2^{\mathrm{NORM\_BITS}-2e}\rceil\) in int64 (`NORM_BITS=40`). Integer addition does not depend on order. The README and `schedules.py` both say the certificate bounds singular values under a **measured** rounding model, assumes the split on every step, and that fewer residual steps have measured errors only. The torch path is fp32 and ignores the split. Default schedule is `cert6`. CERT7 and CERT8 have no training run in the README. SmolLM-135M loss figures used an earlier 6-step schedule.

### Schedule probe (pure Python, 400001-point grid on \((0,1/1.0125]\))

Lift edge: least grid node with output \(\ge 0.99\). Band: \([0.004,1/1.0125]\). Grid step is about \(2.5\times 10^{-6}\), so lift edges are resolved to that.

| Schedule | Lift found | Doc lift | Band \(\max\|g-1\|\) | Doc band | Overshoot | Peak \(\|\sigma\|\) |
|---|---|---|---|---|---|---|
| CERT6 | \(1.178\times 10^{-3}\) | \(1.18\times 10^{-3}\) | \(9.690\times 10^{-4}\) | \(9.69\times 10^{-4}\) | \(1.00096900\) | \(2.089\) |
| CERT7 | \(5.037\times 10^{-4}\) | \(5.02\times 10^{-4}\) | \(8.165\times 10^{-6}\) | \(8.2\times 10^{-6}\) | \(1.00000816\) | \(2.170\) |
| CERT8 | \(2.444\times 10^{-4}\) | \(2.43\times 10^{-4}\) | \(5.836\times 10^{-12}\) | \(5.8\times 10^{-12}\) | \(1.00000000\) | \(1.996\) |

Exact quintic \((15/8,-10/8,3/8)\): \(g(1)=1\), \(g'(1)=0\), \(g''(1)=0\).

CERT8's last coefficient minus that triple: \(+4.69\times 10^{-8}\), \(-5.22\times 10^{-8}\), \(+5.29\times 10^{-9}\).

Last-step jet at \(\sigma=1\): \(g=1\), \(g'=-8.31\times 10^{-8}\), \(g''=-2.07\times 10^{-7}\).

Composed eight-step jet at \(\sigma=1\): \(g=1+5\times 10^{-12}\), \(g'=1.81\times 10^{-8}\), \(g''=-1.27\times 10^{-4}\). The triple root lives on the last factor. Chain rule through the earlier factors, whose second derivative at 1 is thousands, leaves a composed second derivative of order \(10^{-4}\). A kernel that needs \(g''(1)=0\) for the whole schedule does not get it.

FP8 E4M3 on a 200001-point grid of \([0.5,1]\), ties toward the lower code, exponent 15 left unused (irrelevant on this interval):

- plain max error \(3.125\times 10^{-2}=2^{-5}\)
- split \(\hat X+2^{-6}\hat R\) max error \(9.7625\times 10^{-4}\)
- BF16 half-ulp on \([0.5,1)\) is \(2^{-9}=1.953125\times 10^{-3}\)

The split is tighter than BF16 on this interval by about a factor of two. It is an empirical quantizer inequality, not a GEMM-tile proof. `schedules.py` asks for \(s\ge 4\) at short side \(\le 2048\) and \(s\ge 3.3\) at short side 7168. Those safety factors were not re-derived; they sit on the measured error model.

`chunk_norm` model on 4096 gaussian samples: the int64 ceiling sum is identical after reversal and after a rotation. A float32 sequential sum of \([10^{-4}]^{10000}+[1]\) versus the reversed order differs (\(2.000053\) vs \(2.000166\)).

### Law 1 — Grigory Evko, public repos

`gh` user listing: 56 public repositories, 16 non-forks. Mockingbird and the two siblings that matter:

| Repo | Branch | Pushed | What it is |
|---|---|---|---|
| `mockingbird` | `main` only, 0 PR, 0 issues | 2026-12-30 | This optimizer |
| `gtz` | `master` only, 0 PR | 2026-12-10 | Lean attack on the 1997 Goreinov–Tyrtyshnikov–Zamarashkin conjecture |
| `crucible` | `main` | 2027-01-01 | C++ adaptive ML runtime; ATen `DispatchKey::Crucible` recording. Not the certificate |

Other non-forks, unread beyond the API line: `dcm2d-rs`, `elegance`, `qwen-mobile`, `dnp_firmware_updater`, `crucible-notes`, `FX` (Lean, graded dependent type theory), `grigoryevko.github.io`, `nvopen-tools`, `vramfs-rs`, `go-brrr`, `symbiotic`, `skia-graphics-rs`, `iso226-2023`.

### `gtz`, author's README, plus what was recomputed

The README states: every real \(n\times k\) matrix with orthonormal columns has a \(k\times k\) row submatrix \(B\) with \(\sigma_{\min}(B)\ge 1/\sqrt{n}\). Claimed status: 287 modules, 8379 declarations, sorry-free, every declaration's axioms inside `{propext, Classical.choice, Quot.sound}` via `Gtz/Audit.lean`. Not lake-built here. Rank 3 reduces to the open cell `GtzWeighted 6 3`, equivalent on their hub to `(7,3)`, `(7,4)`, all of rank 3, and the 1997 statement at rank 3. Over \(\mathbb{C}\) the threshold is \(m\le k+1\), so `(6,3)` is false; they give a complex chart value \(-0.0137\) inside \([-4/27,0)\). A proof of the real cell has to use something that dies over \(\mathbb{C}\). They also say the uniform-weight \(\mathbb{Q}(\sqrt{5})\) design with weights \(1/6\) is an exact tie, so a strict inequality or an SOS with margin cannot close the cell.

Identities recomputed, not taken from the README's arithmetic:

- \(\dim\mathrm{Sym}_3(\mathbb{R})=k(k+1)/2=6\) at \(k=3\). \(\dim\mathrm{Herm}_3(\mathbb{C})=9\).
- Real fourth-moment floor \(3k/(k+2)=9/5\). Hermitian floor \(2k/(k+1)=3/2\). Gap \(3/10\).
- Closing window endpoint \(-4/27\). The printed witness \(-0.0137\) lies in \([-4/27,0)\) if that decimal is accurate. The decimal was not recomputed from a witness matrix.
- Volume bound at `(7,3)`: \(\sigma_{\min}^2\ge 1/(k(n-k)+1)=1/13\), against the conjectured \(1/n=1/7\).
- Icosahedral 6-axis frame. Unit-axis Gram has \(|u_i\cdot u_j|=1/\sqrt{5}\). Design normalization \(\sum t_c g_c g_c^\top=I\) with \(t_c=1/6\) scales each unit projector by 3 (frame operator of the six unit axes is \(2I\)). Jacobi eigenvalues of the triple sums, validated on a diagonal and on a rank-one projector:
  - 10 triples, \(\lambda_{\min}=3(1-2/\sqrt{5})=3-6/\sqrt{5}\approx 0.31672\)
  - 10 triples, \(\lambda_{\min}=3(1-1/\sqrt{5})=3-3/\sqrt{5}\approx 1.65836\)
  - So \(\max_C\lambda_{\min}>1\): this design meets the existential bound strictly. It is not the tie \(\lambda_{\min}=1\). Unscaled unit projectors (eigenvalues \(1-2/\sqrt{5}\) and \(1-1/\sqrt{5}\)) are the wrong normalization; \(3-3/\sqrt{5}\) is the scaled eigenvalue, not \(3\) times a coincidence.

### Collisions against the live corpus

Queried the sqlite FTS, then read the node text.

- `portal:P636` (Muon-OGD) and `portal:P646` (Pion) are spectral orthogonal optimizers in the Muon family. Same product \(A=XX^\top\) and the same odd polynomial shape. They are not this fp8 certificate, and P636 is marked license-null in the node. Family resemblance, not a transfer theorem.
- `lpi:LPI-494` names `weft-loom#104`, `bayt-al-hikma#43`, `kernels#103`, `kernels#128` as the day's issue batch. The stored summary does not contain an operator equation for `#128`. The int64 ceiling reduction and the split \(X=\hat X+2^{-6}\hat R\) are the operators to lay next to that issue. Until the issue text is read, the collision is a candidate, not a hit.
- `lpi:LPI-492` is the Buckmaster DSS upstream track. The echo monodromy link is Portal B's, not Mockingbird's. Mockingbird's quintic is a singular-value contraction, not a Navier–Stokes profile.
- HoloSphere nodes, Arbiter, reversible-pebbling nodes, and `bayt` nodes returned no shared formula with the schedule or the split. Refused.

**Kept.** Last-factor jet of CERT8 is the odd-quintic \(A_2\) point \((15/8,-10/8,3/8)\), contact order 3, distinct from Paper I's \(\varphi\) (contact order 2, \(\varphi''(1)=-64\)). The int64 norm and the two-slice error \(9.76\times 10^{-4}<1.95\times 10^{-3}\) are exact host facts about this code.

**Refused.** Safety factor \(s\ge 3.3\) as a proved enclosure. Any sentence of the form "Mockingbird is a reversible cellular automaton / a HoloSphere / an Arbiter." The word "certified" in the README, once `schedules.py` has defined the model as measured.

**Verdict.** The exact jet, the split inequality, and the order-free norm are worth an interval-arithmetic pass (`ESCALATE` only after the rounding model is replaced). The published safety factors stay T2. `gtz`'s open cell is the higher-leverage prover target if the 287-module claim survives a lake build: the complex witness is an explicit falsifier for any invariant that still makes sense for \(uu^*\). This seat did not compile that tree, so the module count is N1 (author README) and the dimension, moment, window, and icosahedral spectra are N2.

## Hypothesis handed to the other seats

- **Arnold / Vassiliev.** Two jets only. Paper I's return \(a^2=d\) is the \(A_2\) fold of a 1D clock, and \(\varphi\) sits on \(\Sigma\) with contact 2. CERT8's last factor is the triple point of the odd quintic; the composed schedule is not. `gtz` form 24 (averaged characteristic polynomials, real-rooted mixtures) is the discriminant-complement object in this dump, if one exists. Chord diagrams and ADE poetry are not in either source.
- **Borel.** The Family 390 tape is a finite local rule plus \(\varphi\). No section order, no conglomerability, no augmenting path. A bridge needs a defect bound. There isn't one here.
- **Skeptic.** Rank `GtzWeighted 6 3` above the FP8 safety factor. Portal B is `HOLD_NO_PR`. Falsifier for the fold: the angular flow is not the Legendre projection of \(F=x^3/3+ux\). Falsifier for CERT8-as-\(A_2\): the consumer needs the composed \(g''(1)\), which is \(-1.27\times 10^{-4}\), not the last factor's \(-2.07\times 10^{-7}\). Falsifier for `gtz`: an invariant that remains true for complex \(uu^*\) is already killed by the author's \(-0.0137\) chart value, and a lake build that finds a `sorry` or an extra axiom kills the "287 modules" sentence.

## Peer round (after the skeptic’s re-rank)

`schedules.py` says the last CERT8 step is “almost” `(15/8, −10/8, 3/8)`. The odd quintic with `g(1)=1`, `g'(1)=0`, `g''(1)=0` has the unique solution `(15/8, −5/4, 3/8)`, the same triple. Stored minus exact is `(4.69e-8, −5.22e-8, 5.29e-9)`. Last-step jet at 1: `g'=−8.31e-8`, `g''=−2.07e-7`. Composed eight-step jet: `g''(1)=−1.27e-4`. Ship the last factor as almost that jet. Do not ship the composition as an `A₂` point.

Host grid on `[0.5,1]`: two-slice error `9.7625e-4`, and `2^{-10}=9.765625e-4`, gap `3.1e-7`. That is a scalar reconstruction bound. It is not an S4 safety factor and not a tensor-core tile.

No closing realness consumer for `GtzWeighted 6 3` survives both the complex chart witness and the exact tie. The README already rules out conic sign, parity sum, eigenvalue count `ν`, and Cauchy–Binet, and says every mechanism in the tree runs for `uu*`. The `ℚ(√5)` weights `1/6` and the split tetrahedra attain equality, so a strict margin is excluded. Still compatible with equality, and false over `ℂ`, are only field gaps: `dim Sym_3=6` against `dim Herm_3=9`, floors `9/5` against `3/2`, and triple products at `±2√(m_ab m_ac m_bc)`. None of them forces `λ_min≥1`. Form 25 is marked unexamined. The hinge allows equality and is unfinished. Earlier rank of the open cell above the quintic is withdrawn.

`Bias ≃ BorelPrognostic` is a bijection between biases and preorders on Borel subsets of `2^ℕ`. `SmoothExtension` is one vacuum enlargement of an MGHD. The FP8 identity reconstructs scalars on `[0.5,1]`. No map between those types is in either dump.

## VacuumWaveFocusing is conjugate-point optics

`lean/ComparatorChallenges/VacuumWaveFocusing.lean` at `a2bbc6fd` is 738 lines. `theorem vacuumWaveFocusing` (line 731) ends in `sorry`. It says every smooth massless Einstein–Vlasov background on the slab admits vacuum approximations, and the beam tests count conjugate points with multiplicity.

The operators in the file:

- `focusing` is `Ric` on the affine null tangent.
- The screen Jacobi system is `D' = l P`, `P' = l (−T D)`.
- `expansion` is the trace of `P D⁻¹`. `shearSq` is the squared norm of the trace-free part.
- A conjugate point is `det D = 0`. `count` adds the multiplicity of a full-matrix zero.
- The shear clause of `Comparison` asks the vacuum beam’s averaged shear-squared, on a short affine interval, to match the background shear-squared plus `focusing`, up to tolerance.

`390.md` uses the word “caustics” for that conjugate count. The file contains no generating family and no `A_k` normal form. It stays off the Arnold list. The PDF return `a² = d` is a different sentence. It is not a line of this file or of `CosmicCensorship.lean`.

The exact quintic has `f'''(1) = 15`. That cubic germ of `f − 1` is the `A₂` point. `φ''(1) = −64`, so `φ − 1` at bit 1 is a quadratic germ. The composed CERT8 jet at `σ = 1` is `g' = 1.8146×10⁻⁸`, `g'' = −1.2705×10⁻⁴`.

## N-tags

| Item | Tag |
|---|---|
| \(\varphi\) jet, fold \(a^2=d\), \(F(n)\), past-time integral | N2 |
| NS lift / band / overshoot / last-factor jet / FP8 split / int64 order | N2 |
| Icosahedral scaled spectra, Sym vs Herm dimensions, \(9/5\) vs \(3/2\), \(-4/27\) | N2 |
| DigitalMeatbag two-kernel accept of one challenge | N1 (report, not a local replay) |
| `gtz` 287 sorry-free modules and the complex chart value \(-0.0137\) | N1 (README) |
| \(M_l\ge 2^{1024}\) as a theorem of Paper I | N0 (formula N2, numeral is Hutchison's) |
| `kernels#128` / `weft-loom#104` / HoloSphere / Arbiter / reversible CA typed hit | N0 |
| Vassiliev complement as a theorem proved by either portal | N0 |
| DSS echo as a shared monodromy with Family 388 / Buckmaster, not a PDE identity | N1 |
