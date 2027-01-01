# T0 — Buckmaster / Alpöge unforced 3D Navier–Stokes: full anatomy

Phase-1 discovery record for `buckmaster-deep-peel`. No Lean boilerplate, no PR draft, no scope shrink.

**Checked this turn against local files**, then folded against `HELIUM_FAST_MAP_AND_ISSUES.md`, `NEON_BUCKMASTER_MONUMENTAL_PEEL.md`, and `python3 -I -B verify_neon_bedrock_lpi491.py` (`ALL_NEON_BEDROCK_CHECKS_PASS`, rc 0).

Workspace root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/`.

Three objects that later posts keep collapsing into one “1.4 TB” must stay separate:

| Object | What it is | Size |
|---|---|---|
| Published certificate | HF tar `alpha1.tar.part00`–`part06` | **1,362,896,250,880 B** = 1.362896 TB = 1.23955 TiB |
| Run scratch `WORK` | leaves + tree parts while the GPU program runs | **~80 TB** (leaves ~65 TB, tree parts ~10 TB); estimates in `certificate/README.md` |
| Finished `WORK` after arrays are dropped | same README | **~0.2 TB** |

---

## 0. Git freeze (why issues `#26`–`#29` are still live)

`repos/navier-stokes/` log:

| Commit | What moved |
|---|---|
| `b86ec35` | Initial paper, Lean, README |
| `ad53419` (`ad53419de079eb8f95f60313473374624a348546`, 2026-11-20 08:33 −0500) | `lean/` — **last Lean commit** |
| `880fe03` | `certificate/nsorbit` (the verifying program) |
| `04d6f97` (2026-12-31) | Paper replaced by the 89-page PDF; README |

`lean/` has **2,271** `.lean` files. `CellLayerChallenge.lean` is **7,086** lines. No Lean line cited by `#26`–`#29` has moved since the issues were filed.

Paper file: `repos/navier-stokes/paper/finite-time-blow-up-navier-stokes.pdf`, **5,867,020 B**, **89 pages**, pdfTeX, CreationDate `Thu Dec 31 15:12:13 2026 CST`. Authors: Levent Alpöge and Tristan Buckmaster.

Data-list SHA-256 named in `LIMITS.md` §0 and the README: `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`.

Certified hardware (`LIMITS.md` §0, `CUDA.md` §c): **8× NVIDIA H200**, CUDA **13.0.1**, PyTorch 2.9.1+cu130, Python 3.13.5, NumPy 2.5.5, python-flint 0.9.0 / FLINT 3.6.0, Triton 3.5.1, glibc 2.39. CPU hosts are **Intel Xeon Platinum 8592+**. The run ended PASS on 30 December 2026 over all **80,670** data files.

---

## 1. The five Mastodon posts (thread `117883185303731119`)

Source: `THREAD_FULL.md`. All five are `@tristanbuckmaster`, 2026-12-31, replies chained to the root.

| Post | Id | Clock (UTC) | Exact claim |
|---|---|---|---|
| 1/5 | `117883185303731119` | 22:04:18 | Certificate for the unforced NS blow-up is public. Anthropic released the DSS profile on 16 Dec and the rest of the data on 27 Dec. Whole verification re-run at NYU and it passes. Thanks Shenglong Wang (NYU HPC). |
| 2/5 | `117883186605588655` | 22:04:38 | Data are **1.4 TB**: the profile, plus what controls its perturbations (weights and meshes for the coercive estimate, and the finite-rank part). The program checks every inequality in the proof with rigorous error bounds. Links: GitHub `tristanbuckmaster/navier-stokes`, HF `tristanbuckmaster/navier-stokes-certificate`, video `cims.nyu.edu/~tristanb/navier-stokes-blowup.mp4`. |
| 3/5 | `117883187321464619` | 22:04:49 | While waiting on Anthropic, public models (mainly Claude, also Gemini) plus the NYU cluster searched for the profile **without** the original code, seed, or profile, and produced an approximate solution from scratch. “Reaching the accuracy required by the certificate is later work.” |
| 4/5 | `117883188799616913` | 22:05:11 | Function-by-function audit of the verification program, many proofs in Lean. NVIDIA does not guarantee `exp` or matrix products, so the values from the run were checked number by number against proved error bounds. All passed. Repo: `navier-stokes-certificate-audit`. |
| 5/5 | `117883189451774314` | 22:05:21 | A second, GPU-free Julia verification is in progress. Repo: `navier-stokes-certificate-julia`. |
| Balling reply | `117883590243447854` | 23:47:15 | Points at Zimmermann `glibc244.pdf` and a screenshot of CUDA math-lib errors. Reply target is post 4/5. |

Nov 20 ancestor (`NOV20_THREAD.md`, `117649035783718539`, 2026-11-20 13:37 UTC): unforced Euler at `cims.nyu.edu/~tristanb/cc.pdf` and unforced NS at the same GitHub. The NS write-up is described there as unpolished and heavily LLM-assisted; “once the numerical profile is in hand, the proof follows a well-trodden computer-assisted path.”

---

## 2. DSS ansatz, scaling, symmetry, energy

### 2.1 Equations (paper pp. 1–3, extracted)

Viscosity is scaled to 1. Backward self-similar (CSS) fields \(u(t,x)=(T-t)^{-1/2}U(x/\sqrt{T-t})\) are ruled out, except zero, by Nečas–Růžička–Šverák and Tsai, under natural integrability. The object that remains is invariance under **one** scaling factor, possibly after a rotation.

A **profile** with period \(S>0\) and isometry \(R\in O(3)\) is a nonzero smooth pair \((W,q)\) on \(\mathbb{R}\times\mathbb{R}^3\) satisfying

\[
\partial_s W+\tfrac12 W+\tfrac12(y\cdot\nabla)W-\Delta W+(W\cdot\nabla)W+\nabla q=0,\qquad \operatorname{div} W=0,
\]

\[
W(s+S,y)=R\,W(s,R^{-1}y),
\]

\[
|W(s,y)|\le C_W(1+|y|)^{-1},\qquad |\nabla W(s,y)|\le C_W(1+|y|)^{-2}.
\]

(The gradient bound is redundant: Remark 1.2 derives it, and \(|\nabla^2 W|\le C(1+|y|)^{-3}\), from the pointwise bound on \(W\) plus interior NS estimates.)

Eulerian reconstruction, \(\lambda=e^{-S}\):

\[
u_T^*(t,x)=(T-t)^{-1/2}\,W\Bigl(\log\frac{T}{T-t},\,\frac{x}{\sqrt{T-t}}\Bigr),
\]

\[
u_T^*\bigl(T-\lambda(T-t),\,x\bigr)=\lambda^{-1/2} R\, u_T^*\bigl(t,\,\lambda^{-1/2} R^{-1}x\bigr).
\]

Log-time is \(s=\log(T/(T-t))\), similarity coordinate \(y=x/\sqrt{T-t}\). Discrete period in \(s\) is \(S\); discrete scaling factor is \(\lambda=e^{-S}\).

**Theorem 1.1.** One such profile implies finite-energy smooth blow-up on \(\mathbb{R}^3\) at time 1 and smooth blow-up on \(\mathbb{T}^3\) at some \(T\in(0,1]\), both at rate \((T-t)^{-1/4}\) in \(\dot H^1\) / \(H^1\):

\[
c(1-t)^{-1/4}\le\|\nabla u(t)\|_{L^2}\le C(1-t)^{-1/4},
\]

and the solution tracks \(u_1^*\) with a spectral gap \(\kappa\in(0,1/4)\):

\[
\|\nabla(u(t)-u_1^*(t))\|_{L^2}\le C(1-t)^{\kappa-1/4}.
\]

The rate is exactly that of the profile: \(\|\nabla u_T^*(t)\|_{L^2}=(T-t)^{-1/4}\|\nabla W(s)\|_{L^2}\), and \(\|\nabla W(s)\|_{L^2}\) is bounded above and below uniformly in \(s\) (Lemma 4.2). This matches Leray’s lower bound. In similarity variables the error decays as \(e^{-\kappa s}\).

Stability is **finite-codimension**: there is \(\varepsilon_0>0\) and a finite-dimensional space \(E\) of compactly supported divergence-free fields such that any divergence-free \(w_0\) with \(\|\nabla(w_0-W(0))\|_{L^2}\le\varepsilon_0\), after adding one element of \(E\), blows up as in (1.6). The paper states that this holds **whatever the spectrum of the linearization is** (p. 2). Theorem 1.1 does not ask for the unstable eigenvalues to be computed.

**Theorem 7.1** turns a certificate (approximate profiles, periods, further fields and numbers, Subsection 7.3) into a true profile with isometry \(I\), hence into Theorem 1.1 on both \(\mathbb{R}^3\) and \(\mathbb{T}^3\).

Fefferman’s statements (A) and (B) are disproved; (C) and (D) are proved, on \(\mathbb{R}^3\) and on \(\mathbb{T}^3\).

Hyperdissipative side door (paper p. 12, glyphs `501` / `500`): a steady rotating profile already gives unforced blow-up for \(\nu(-\Delta)^{501/500}\). The proposition `RotatingFractionalProfileExists` is `lean/FractionalChallenge.lean:63–72`: a smooth divergence-free steady field in one rigidly rotating frame, decay \(|D^j U|\lesssim(1+|y|)^{-(2\alpha-1+j)}\). The two implications, for \(1<\alpha<5/4\), are `fractional_breakdown_on_space` and `fractional_breakdown_on_torus` at lines **74–80**, both `sorry`. The definition is not a finished reduction. The \(\alpha=1\) NS profile is the glued glide, not this steady frame.

### 2.2 The \(\kappa=19\) glide that forces genuine DSS (Appendix C, pp. 72–76)

For this certificate the integer \(\kappa\) in (B.1) is **19**. Computed period \(\bar S\approx 0.36\).

Symmetries of \(\bar W\):

- rotation by \(2\pi/19\) about the \(y_3\)-axis;
- \(R_*\): rotation by \(\pi\) about the \(y_1\)-axis (swirl is odd across \(y_3=0\));
- half-period glide

\[
\bar W(s+\bar S/2,\, y)=R_{\pi/19}\,\bar W(s,\, R_{\pi/19}^{-1} y).
\]

Two patterns turn in **opposite** senses, each by \(2\pi/19\) per period. Harmonics with \(\iota_2=0\) depend on \(\varphi-2\pi\theta/19\); harmonics with \(\iota_1=\iota_2\) depend on \(\varphi+2\pi\theta/19\). \(R_*\) exchanges them. Every other harmonic is a product of one from each pattern.

Continuation (C.3): start from an axisymmetric steady state near \(g=0.502\) with a small force and swirl that changes sign across \(y_3=0\); superpose finite-amplitude rigidly rotating waves with azimuthal wave numbers **14 through 20**; kill the force; pass to the half-space \(y_3>0\); reach \(g=1/2\) on a second two-parameter family; glue the state to its \(R_*\) image (opposite sense) and restore the exact plane condition; refine until the wave number is the integer 19. Nine further discretizations produce \(\bar W\). Viscosity is an unknown in the first three, then is brought to 1; the period found in the fourth is frozen as \(\bar S\).

Geometric content, in the paper’s own words: above \(y_3=0\) the \(\varphi\)-dependent arms belong mainly to the pattern that turns with increasing \(\varphi\); below the plane, mainly to the other. No single rigid rotation matches both. The nonlinear collision sits near **\(r\approx 42\), \(|y_3|\approx 7\)** (Fig. 3(d)), with nineteen spiral arms (Fig. 4). Mean-over-\(\varphi\) has period \(\bar S/2\). \(\|\nabla\bar W(s)\|_{L^2}\) varies by less than a thousandth over a period. Far field decays as \(|y|^{-1}\). Weighted suprema of \(\bar W\), \(\operatorname{curl}\bar W\), \(\operatorname{curl}\operatorname{curl}\bar W\) peak for \(|y|\in[10,100]\).

Radial phase used for that decay:

\[
f(\rho)=\frac{2\pi}{\bar S}\log\Bigl(1+\frac{\rho^2}{r_c^2}\Bigr).
\]

### 2.3 Coercive weight, beat diamond, finite rank

Appendix B.2. Modes of a perturbation are the Fourier coefficients \(\hat v_\iota\) in the turning frame (B.12)–(B.13). The multiplier \(M\) is \(-\Delta\) plus, harmonic by harmonic, the divergence-free part of two skew terms (B.14). Frequencies (B.15):

\[
\Omega_p(\iota)=\cdots+\nu_p(\alpha)\,\kappa\,\iota_1.
\]

In the computation, \(\nu_p\) equals \(\pm 2\pi/(19\bar S)\). In the frame of the first pattern the frequency of harmonic \(\iota\) is \(4\pi\iota_2/\bar S\); in the frame of the second it is \(-4\pi(\iota_1-\iota_2)/\bar S\).

**Beat diamond** (C.4, p. 77): the weights \(\lambda_p,\mu_p\) of the multiplier act on harmonics **outside**

\[
\mathcal{D}_{j_*}=\{\,|\iota_2|\le j_*,\ |\iota_1-\iota_2|\le j_*\,\}.
\]

Outside \(\mathcal{D}_{j_*}\) every harmonic has frequency larger than \(4\pi j_*/\bar S\) in at least one of the two frames, and \(M\) turns that into positive terms \(\lambda_p|\Omega_p|\) and \(\mu_p|\Omega_p|\) in the quadratic form \(I_\iota\) (B.16).

**Proposition B.1, (B.20)** keeps the full pairing, skew terms included:

\[
\langle F, Mv\rangle_H-50\sum_i\beta_i\langle b_i, Mv\rangle_H\ \ge\ \int(I_\iota+J)\,dy\,d\theta.
\]

The paper then **drops** the skew contribution on the forcing fields by a support condition: “By the condition on \(j_*\) the modes of \(b_i\) vanish for every \(\iota\) with \(\operatorname{sgn}_p(\iota)\ne 0\) for some \(p\)” (p. 57), so \(\langle b_i, M_{\mathrm{skew}} v\rangle\) is zero and only \(\langle b_i, Mv\rangle\) without that piece has to be stored. That is a certificate design choice sitting on top of (B.20), which already contains the full pairing.

Constants fixed by the written conditions (p. 71): weight \(w_*=3/50\), and the numbers \(50\), \(1000\), \(400(1+2^{-18})\), plus stretching constants \(7/2\) and \(9/2\). Consequences written in the paper: \(c_1\ge 3/50\), \(c_0>81.64\), \(c_2>129\), hence

\[
c_L>98.3,\qquad M<0.01695,\qquad \varepsilon<0.0075.
\]

Finite rank: \(k=48\) real parameters in a box (`STATUS.md` glossary). Forcing fields \(b_i\), generators, and adjoints \(\psi_j\) (\(h=3\)) come from a block-Lanczos pass on the linearization (C.2), plus the time-translation null vector (C.4). `free_count.py` returns an integer \(b=k+\text{real-global}+\text{block0}+2\cdot\text{complex ports}+2\cdot\text{copies}\). The elimination must show that the number of negative directions is at most the number of side conditions (Julia stage 13: “must not exceed the number of directions that the side conditions fix”).

### 2.4 Mesh

Appendix C figure caption and `LIMITS.md` §0:

- **2,548** cells, squares of side **1.25 to 10,240**, covering the square \([0,40960]^2\) in the \((r,y_3)\) half-plane.
- Blocks \(\ell=0,\ldots,78\): **79** blocks. Largest \(J(K)\) on a cell is **31**. Sum of \(2J(K)+1\) over cells is **44,716**.
- Degrees \(Q\in\{9,11\}\).
- Support radius held as **165** exactly; nearest cell corner is **0.0758** away.
- Largest fronts (`LIMITS.md` §0): real \(n=152{,}642\) (\(k=28{,}307\)) and real \(n=76{,}080\) (\(k=46{,}335\)); complex \(n\) up to \(79{,}386\) (\(k=13{,}346\)).

Line numbers below are `nl -ba` of this tree (Helium round-2). An earlier draft of this file cited 72 / 106 / 285; those three are the neighbouring lines.

`weights/functions.py:73`, inside `check_weight_functions`:

```python
levels = wf["lev"]          # line 71
J = len(levels)             # line 72
require(J == 1, "there is not exactly one tail level")  # line 73
```

`weights/tail.py:106` is the scalar test-constant bound `0 < c <= wf["c"]*(1+1e-15)`. The forcing-mode gate is **line 110**:

```python
for n, l in forcing_modes:
    require(abs(l) <= levels[0] and abs(l - n) <= levels[0],
            "no mode of a forcing field lies in a piece")
```

`TailEnclosures.level` (`tail.py:64–65`) is `sum(v > L for L in self.levels)`. The zone predicate is **line 284** (the `require` opens at 283, the error string is 285):

```python
zone = np.asarray(table["zone"])[column]
require(((zone >= 1) & (zone <= len(levels))).all()
        and (np.asarray(table["top_block"]) == np.array(levels)[np.asarray(table["zone"]) - 1]).all(),
        "the modes are deactivated by levels: the last resolved block of a cell is l_zone")
```

`tail_tests` (`tail.py:367`, `:410`) sets `a = e.level(v_l)` and `active = cc.zone > a`. With the only legal weight `levels = [78]`, `level(v)` is 0 for \(v\le 78\) and 1 above, and `zone` is forced into `{1}`, so `top_block` is 78 on every cell. Then `active` is true on every cell for every resolved mode and false for every cell once \(v_l>78\). The zone column runs, and under `J=1` it is the constant function `zone ≡ 1`. It moves no port bytes. A smaller `top_block` needs `J>1`, which line 73 rejects before `certificate_cells` can accept it. Line 110 has no zone exception: a forcing harmonic above `levels[0]` is refused even if its spatial support misses the piece.

Per-piece supports are already stored (`tail.py:151–157`): `eps_support` and `mu_support`, one array per piece and per side \(\pm 1\).

Paper p. 53 (extracted): each \(b_i\) “vanishes for \(|y|\ge L_i\sigma_i/(1-\sigma_i)\)”, and the constraint cells “cover a square \([0,r_*]^2\) such that every forcing field vanishes for \(|y|\ge r_*\)” (Figure 6). `LIMITS.md` §0 holds the support radius of the `force_*` / `generator_*` fields as **165** exactly (nearest cell corner 0.0758 away). That 165 is the program’s held radius. The PDF does not print the numeral \(r_*=165\) on the sentence just quoted, so the identification is a reading. No cell count outside that square was computed here, and no tar-byte factor follows.

Diamond cardinality at \(L=78\), checked by `verify_neon_bedrock_lpi491.py`:

- \(|\mathcal{D}_{78}|=24{,}649=157^2\).
- Cell modes at \(J_{\max}=31\), \(L=78\): \(9{,}891\).
- Off-equator strip \(|l|\le 12\): \(3{,}925\) modes. Ratio \(157/25\).

The ratio is an integer count of Fourier labels. It is **not** a measured byte reduction of the tar.

---

## 3. The 1.362896 TB archive, file by file as far as the local tree goes

`papers/hf_tree.json` is a **10-entry** listing of the Hugging Face repo, not of the inner tar.

| Path | Bytes |
|---|---:|
| `alpha1.tar.part00` … `part05` | 195,000,000,000 each |
| `alpha1.tar.part06` | 192,896,250,880 |
| **seven parts** | **1,362,896,250,880** |
| `.gitattributes` | 2,504 |
| `README.md` | 1,064 |
| `SHA256SUMS.parts` | 588 |
| **HF tree** | **1,362,896,255,036** |

`papers/hf_README.md`: one tar, **80,670 data files**, unpacked needs another ~1.4 TB. Inner paths are **not** in `hf_tree.json`. Average size \(1{,}362{,}896{,}250{,}880/80{,}670\approx 16.90\) MB per file is an average only.

Named counts that the program itself requires (`nsorbit/data/read.py:59–60`, `checks/records/run_numbers_20261231.txt` line 5):

| Bucket | Count | Where enforced |
|---|---:|---|
| Port files | **75,799** | `PORT_FILES = 75799` |
| Hold / cell-column files | **1,334** | `HOLD_FILES = 1334` |
| Cell models | **2,548** | run-numbers line |
| Remainder \(80670-75799-1334-2548\) | **989** | arithmetic only |

\(75{,}799/80{,}670=93.9618\%\). The 989 are **not** a named class in `read.py`. Calling them “the profile” is an inference, not a counter.

Port files are cell-local cross-block matrices. `free_count.py` treats their columns as names of free variables and checks that coupled leaves share them (`equality_key` / name identity). They are variational data. The Lean theorem does not store their entries as axioms; the program checks inequalities that mention them.

Scratch, from `certificate/README.md`:

- All leaves together about **65 TB**, tree parts about **10 TB**, about **80 TB** for `WORK` on one machine.
- A leaves unit on 8 cards can need more than 1.5 TB of host RAM at once.
- Without the arrays, a finished `WORK` is about **0.2 TB**.
- Host RAM plan: at least 1.6 TB for 8 cards, “not known to be enough”.

Largest-front double-double lower-triangle sizes emitted by `verify_neon_bedrock_lpi491.py` (integer arithmetic on \(n(n+1)/2\) times a 16-byte pair, as coded in that script):

- real \(n=152{,}642\): **186,397,862,448 B**
- complex \(n=79{,}386\): **100,835,462,112 B**
- sum **287,233,324,560 B ≈ 287.23 GB**

That sum is a **stack bound** under the hypothesis that leaves are formed and absorbed in post-order and never sit on disk together. The README already records the same phenomenon from the other side: drop the arrays and `WORK` falls to ~0.2 TB. Neither number rewrites the published 1.362896 TB tar.

---

## 4. Three fluid architectures (do not merge them)

| Artifact | Authors / date | Mechanism | Force | Certificate |
|---|---|---|---|---|
| `repos/navier-stokes` | Alpöge–Buckmaster, paper 31 Dec 2026, 89 pp. | Unforced 3D NS, backward **DSS** profile, \(\kappa=19\) counter-rotating glide, on \(\mathbb{R}^3\) and \(\mathbb{T}^3\) | **zero** | 1.362896 TB + GPU program + Lean |
| `papers/cc_unforced_euler.pdf` | Alpöge–Buckmaster–**Coiculescu**, 55 pp., pdfTeX `Fri Nov 20 05:07:49 2026 CST`, 755,042 B | Unforced 3D Euler on \(\mathbb{T}^3\), odd periodic data, vorticity blow-up at the origin, **localized Craik–Criminale waves**, endpoint problem §§4–8 | **zero** | none; analytic |
| `repos/fluid_lean/affinecore` | README title | Forced **2D inviscid Boussinesq**, \(\kappa=1\), gradient blow-up | smooth force | comparator Lean, no TB archive |
| `repos/fluid_lean/boussinesq-blowup` | README title | Forced **2D inviscid Boussinesq**, all \(\kappa>0\) | smooth force | comparator Lean |
| `repos/fluid_lean/euler-blowup` | README title | Forced **3D incompressible Euler**, smooth compactly supported finite-energy data, \(\int_0^T\|\omega\|_\infty\,dt=\infty\) | smooth force | comparator Lean |

`cc_unforced_euler.pdf` contents: §1 intro, §2 wave and amplification (p. 10), §3 localized waves over a smooth parent (p. 21), §4 endpoint problem (p. 23), §5 localized wave to approximate solution (p. 26), §6 inductive step (p. 39), §7 common sequence (p. 41), §8 limit (p. 45), App. A Hölder inverse (p. 47). Viscosity is absent, so the compact-monodromy argument of Theorem 1.1 (viscous smoothing plus a discrete scaling) does not apply. Euler here is a multi-scale wave cascade, not a DSS profile on \(\mathbb{R}^3\).

`fluid_lean` READMEs: each proof is complete relative to its `Challenge.lean`, axioms only `propext`, `Classical.choice`, `Quot.sound`, and the equation has a smooth force. Helium’s file/line totals (3,748 Lean files, 1,230,649 lines: affinecore 1,181/110,602, boussinesq 1,453/312,944, euler 1,114/807,103) were **not** re-counted file by file this turn; the README theorems were.

---

## 5. CUDA audit versus `glibc244.pdf`

### 5.1 The screenshot is the wrong table, and the wrong CUDA

`papers/glibc244.pdf` is Zimmermann’s accuracy survey. The numbers on Balling’s screenshot (`exp=1.94`, `exp2=2.39`, `erfc=4.49`, `pow=2.60`) are **Table 1, binary32**. The certificate is **binary64**, \(u=2^{-53}\), and the run’s library is **CUDA 13.0.1**, while `glibc244` Table 3 is a black-box lower bound for **CUDA 13.3.1**. Table 3 is the right precision and the wrong build. The bounds the proof actually uses are the ones measured on this H200 run (`CUDA.md`).

`CUDA.md` measured maxima on values that enter a bound (23,130,175,184,996 values, 222 work units, 0 outside the allowed error), copied from Helium’s table which matches the file’s summary rows:

| Function | Allowed | Max measured on this run |
|---|---:|---:|
| exp | 3.1 u | 1.27 u |
| log | 3.1 u | 1.05 u |
| log1p | 4.0 u | 2.17 u (trial 2.55 u) |
| cosh | 4.0 u | 1.99 u |
| sin | 5.1 u | 1.96 u |
| cos | 5.1 u | 1.97 u |
| tan | 8.0 u | 2.28 u |
| asin | 5.1 u | 2.99 u (trial 3.07 u) |
| acos | 5.1 u | 2.39 u |
| pow | 5.1 u | 2.00 u |
| hypot | 8.0 u | 1.43 u |

`erfc` is in the glibc244 bin64 table at 4.51 ulp and is **absent** from the bound-path table above.

Lean-proved double-double evaluators exist beside the GPU libm: `theoremE` and `theoremSC` in `Audit/Common/FunctionCheck` (`CUDA.md` §b: both bounds count the reduction, the omitted series terms, and every rounding). The certified run did not call those evaluators in place of CUDA libm. It replayed CUDA’s outputs.

### 5.2 cuBLAS: what was counted

`CUDA.md` §§c–d. Three stages hand products to cuBLAS: `bounds_second_model`, `holds`, `cell_models`.

| Stage | Work units | Products | Real numbers checked |
|---|---:|---:|---:|
| `bounds_second_model` | 11 | 442,225 | 8,507,446,086,618 |
| `holds` | 6 | 790,561 | 2,471,333,260,560 |
| `cell_models` | 91 | 403,341 | 1,201,180,009,512 |
| **all** | **108** | **1,636,127** | **12,179,959,356,690** |

Arb replay (Arblib 1.7.0, Julia 1.12.6, 30–31 Dec 2026) took about **1,080 processor-hours**. Every checked number satisfied the entrywise bound. Zero failures, zero undecided.

`CUDA.md:209–213` tabulates the program lines whose products enter a bound:

| Stage | Program lines in the audit table |
|---|---|
| `bounds_second_model` | 6 |
| `cell_models` | 10, one of which only produces a proposal |
| `holds` | 9 |

Bound lines: \(6+9+9=24\), plus the one proposal line. The 108 work units and the 12,179,959,356,690 numbers are the replay of those lines on the certified run, not a second census. `LIMITS.md` says no NVIDIA document gives the error bound the pages assume, and that this run checks all 108 units.

### 5.3 Blind spots the audit itself writes down (`CUDA.md` §d “what it does not show”)

1. Intermediate products of the **original** run were not kept. The link to the audited run is bit-identical **final** arrays. Equal finals do not identify every intermediate product.
2. Factors are exported on the card. Places where every product vanishes are omitted, and the CPU checker cannot see a wrongful omission.
3. Sign of the diagonal at `holds/enclosures.py:741` when \(S\) is about \(J\cdot 2^{-1075}\) or smaller is tested only by the GPU repetition.
4. One proposing line (`models/cell_models.py:362`) is reported, not required.
5. At `holds/covers.py` line 211, a non-finite complex sine or cosine is accepted with no comparison when \(|\Im|\ge 700\). Count: **739,812** cosine values and **739,812** sine values. Of each: 40,100 truly overflow a double, 699,616 arguments sit outside the reference range, **96** are truly finite and should have been finite. `LIMITS.md` records that the program does not use these values on the polar pieces it actually evaluates. The 96 are a real hole in the comparison, and a claimed non-use by reading.
6. The two cuBLAS checks share a script. Arb and FLINT are assumed, including any internal double-precision matrix routine FLINT may call on small integers.
7. Complex products with a factor in \(\{0,1/2,1,2,i\}\) in stages `cell_suprema` and `leaves` were not tested; exactness is taken from the PyTorch source (`CUDA.md` §e).

`residue_product.py:27` sets `K_BLOCK_MAX = 131056`. The integer \(2^{17}-1=131071\) is the int32 product ceiling, not this assignment. `SPLIT_MODULI` 22, `INERT_MODULI` 18, `REAL_MODULI` 40. At 180 bits the verifier’s channel table is 20 split + 6 inert = **58** INT8 channels, against 100 naive and 75 Karatsuba. Quaternion \(\mathbb{H}(\mathbb{Z})/(p)\cong M_2(\mathbb{F}_p)\) on 53/53 odd primes \(p\le 251\) is a script fact about that ring. The NS hot path already uses the Gaussian split. The quaternion identity is off that path.

Elimination arithmetic that already replaces those GEMMs (`elimination/numeric.py`, `elimination/factor.py`, `elimination/stored_forms.py`):

- `numeric.py:28` sets `BITS = 90`. `stored_forms.py:42` sets `GRID_BITS = 92`.
- `eliminate_fronts` (`numeric.py:103`) and `Front` (`factor.py:650`) default `delta=1e-21`. `eliminate_block` (`block.py:182`) defaults `delta=1e-19`.
- `factor.py:773` builds `shift = self.pending + self.delta`. `factor.py:796` calls `diag_shift(..., shift, -1.0)`, so the pivot diagonal is moved by \(-(pending+\delta)\).
- `factor.py:1148` accepts the block only when `sur[:k] < self.delta`.
- On a surplus fault with `shift < 1e3 * delta`, `numeric.py:347–348` sets `shift = shift * SHIFT_STEP` with `SHIFT_STEP = 100.0` (`numeric.py:30`) and retries.

Binary64 satisfies \(\mathrm{fl}(1+10^{-21})=1\). The GPU factorisation does not use that format for the pivot update. It uses this \(\delta\)-shifted 90-bit residue factorisation. Julia stage 13 is the same shift, observed from a binary64 CPU path. A modulus \(P\ge 2^{131}\) is the width `residue_product.py` asks for after `REDUNDANT_BITS = 9` on a 122-bit payload when `bits` is near 122; it is exact for factors the planner has already aligned onto one exponent. It does not by itself absorb a dot product of unaligned binary64 values whose exponents span the binary64 range.

Elimination stages that already avoid cuBLAS are named in `CUDA.md` §c: five further stages use the program’s own kernel; Triton INT8 products are exact. The 12.18 trillion Arb numbers are exactly the three stages that still call cuBLAS.

---

## 6. Julia: 513 of 866, and the 353 that remain

Repo `repos/navier-stokes-certificate-julia/` contains `README.md`, `STATUS.md`, `status/stages.toml`, `status/make_status.py`. **No Julia source** is in the tree. `stages.toml` header: `date = 31 December 2026`, `conditions = 866`, `proved = 513`.

Of the 513, **185** were proved with the 31 Dec program. The other **328** (stages 1–5 and 38 conditions of stage 6) are carried from older versions by a **text-diff reading**. No test confirms the carry. Any later edit voids it (`STATUS.md`, “Results of earlier versions”).

Conditions are fields of Lean’s `CellSystemCondition` plus the structures it contains, plus **22** elimination base-point conditions. A field that only holds another structure is not itself counted.

| Stage | Content | Proved / total | Pending | Bottleneck, from `STATUS.md` |
|---|---|---:|---:|---|
| 1–3 | Mesh (2,548 cells), \(k=48\), weights; coercivity \(3/50\), side-condition weight \(1000\) | 133 / 133 | 0 | Complete; still needs final-version confirmation |
| 4 | Structure of stored fields | 102 / 102 | 0 | Same |
| 5 | Second-model bounds, **35,015** pieces | 55 / 55 | 0 | Same |
| 6 | Quadratic-form coefficients (~7×10^6 table entries tested, outside the 52) | 52 / 52 | 0 | Same. Stages 1–6 sum to **342 / 342** |
| 7 | Polynomial models on cells, pointwise estimates | 30 / 55 | **25** | 6 model-error conditions held in the run but are not counted: those constants are being improved for stage 10. Of 19 pointwise estimates, 8 have never been run on the certificate; 8 held only in a trial; 3 rested on stored numbers not yet proved |
| 8 | Forcing fields and generators approximated | 13 / 14 | **1** | The missing one was checked on a **smaller row set** than later stages use |
| 9 | Quadratic form of each cell | 0 / 130 | **130** | 105 lower bounds + 23 redundant pressure constants + 2 symmetry/order. Single-cell program never run whole. Last 2 conditions’ program is not joined into this version. Depends on 7, 8, 10, 13 |
| 10 | Row tests, symmetry-plane patches, unresolved labels, exterior | 98 / 115 | **17** | Row tests, 10 patches, and exterior (52) are proved. **17 unresolved-label conditions** remain. On **44** cells the first bounds were too coarse; sharper bounds pass those parts. The 17 still need stage-9 numbers |
| 11 | Forcing fields and generators | 0 / 45 | **45** | \(L^2\) norms and adjoint pairings are computed. The test run is pending |
| 12 | Residual and adjoints | 0 / 68 | **68** | Adjoint fields 42, residual 26. About half the portions are computed; most of the largest are not |
| 13 | Elimination and negative-direction count | 30 / 64 | **34** | 30 structure/base-point conditions proved. 33 elimination/count + 1 justification remain; the justification program is not joined. Sample matrices lose accuracy in binary64. **Pairs of binary64** (“double-double”) removed that loss on the samples tried. Full-cell elimination has run only on constructed data |
| 14 | Final inequalities | 0 / 33 | **33** | Implemented; constructed data only. Waits on 7–13 |
| **Sum** | | **513 / 866** | **353** | \(25+1+130+17+45+68+34+33=353\) |

Paper Appendix D.2 is the mathematical reason stage 13 meets a precision wall. Cell matrices and the tree elimination use the program’s own GPU ball arithmetic: a midpoint that is a **sum of two binary64** numbers, plus one binary64 radius. “This is needed for the factorizations of Subsection D.4, whose residuals have to be smaller than a shift that is in general of the order of \(10^{-19}\), and for some of them \(10^{-21}\), when the diagonal entries are of order one.”

`verify_neon_bedrock_lpi491.py` converts that sentence into integers: \(u/10^{-21}\) floors at **111,022**, and \(10^{-21}/2^{-106}\) floors at **81,129,638,414**. Binary64 is coarser than the shift the paper requires. The GPU program already uses double-double midpoints for this reason. The Julia stage-13 note is the same fact observed from the CPU side.

---

## 7. Open issues `#26`–`#29`, plus `#3` and `#7`

`issues_prs/ns_open_issues.json`: **11** open issues (`#1,#3,#5,#6,#7,#8,#9,#26,#27,#28,#29`). `ns_prs.json` is not re-summarized here beyond Helium’s finding that `#4` is the open README PR and `#10`–`#25` are closed unmerged research notes. Line cites below were re-read.

### `#26` — comparator gap. Real, structural, live

`lean/scripts/PrintAxioms.lean` prints **27** axioms/theorems (lines 3–29). The six `lean/comparator-*.json` files name **19** of them. Set difference, recomputed this turn:

Unchecked:

1. `Breakdown.isExtendedCertificate_withUnitWeight`
2. `Breakdown.isExtendedCertificate_atProfile`
3. `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm`
4. `Breakdown.CoerciveWeak.vortGradMap_secondDerivField`
5. `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak`
6. `Breakdown.certificate_breakdown_on_space`
7. `Breakdown.extended_certificate_breakdown_on_space`
8. `Breakdown.fractional_certificate_breakdown`

`comparator-cell-layer.json` sets `challenge_module` to **`CellLayerTheorems`**, whose body is `import Breakdown.CertCell.StatementDefs` plus three theorems ending in `sorry` (the usual challenge stub). The 7,086-line human-readable `CellLayerChallenge.lean` is **not** the module any comparator checks. If `StatementDefs` and `CellLayerChallenge.lean` drift, all six comparators still pass.

`CellSystemCondition` at `CellLayerChallenge.lean:7027–7046` has **15** fields: `cell`, `shape_valueSets`, `entry_conditions`, `enclosure_numbers`, `coerciveL2_ge`, `coercivePin_ge`, `certificate`, `instantiation`, `offset_expansion`, `shift_numbers`, `frozen_form`, `adjoint_quadratic`, `adjoint_links`, `potential_entries`, `adjoint_defect`. The paper (p. 71) says a block of conditions was “not written out in full.” This 15-field structure is the de facto spec on the Lean side.

Classification: the eight missing theorem names are bookkeeping **if and only if** their statements are implied by theorems that are checked. The `CellLayerChallenge` versus `StatementDefs` split is a real definitional-drift hole, not bookkeeping.

### `#27` — `small_third` versus (7.27). Lean is the weaker hypothesis

`ExtendedCertificateChallenge.lean:188–191` and `CellLayerChallenge.lean:6946–6949`:

```lean
small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
  + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax
    + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
    + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ 2
```

The actuator term is quadratic in `sizeBound`. Issue `#27` states that paper (7.27) on p. 33 has the corresponding term linear in \(\varepsilon\). The Lean clause was re-read; the PDF glyph of (7.27) was **not** re-typeset this turn. Direction: a quadratic hypothesis is harder to satisfy when `sizeBound>1` and easier when `sizeBound<1`. The Lean proof is sound for its own hypothesis. The bridge from the paper’s linear inequality to this clause needs `sizeBound ≤ 1` (issue text: \(\varepsilon\le 1\)), and that hypothesis is not written next to the clause.

Classification: soundness of Lean is intact; the paper-to-Lean bridge has a silent smallness assumption. Real documentation hole, not a counterexample to the theorem.

### `#28` — `target` / `targetGap` versus \(\bar\ell\)

`ExtendedCertificateChallenge.lean:84–85`:

```lean
def targetGap (q : Fin k → ℝ) (i : Fin k) : ℝ :=
  d.target q i - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile q σ) y)
```

Issue `#28`: the paper prescribes the perturbation alone, with \(\bar\ell\equiv 0\) in Appendix B (p. 69), while Lean’s `target` is profile plus perturbation. They agree only if `target := ℓ̄ + ℓ(W^a)` and the pin is continuous. Re-read the Lean definition; did not re-typeset p. 69 this turn.

Classification: silent reparametrization. Real for anyone transporting constants from the PDF into Lean. Not, by itself, an internal Lean contradiction.

### `#29` — `modelLabels`

`CellLayerChallenge.lean:5752–5760` filters a cell’s model harmonics to those that are nonzero somewhere on the cell rectangle (velocity, vorticity, strain, or vorticity gradient). Issue `#29`: paper B.3/B.4 does not state this filter. A harmonic that vanishes on the cell couples nothing, so the restriction is mathematically weak. It is still an unstated hypothesis if a reader tries to match the PDF to the Lean quantifiers.

Classification: spec completeness. Low mathematical risk, real audit risk.

### `#3` and `#7`

`#3`: axisymmetric probe of the jump in \(D\) inside (B.20). Proposal \(D=\tfrac12+|z|/(4|y|)\) near \(r=1,z=0\) gives \([\partial_z D]=1/(2r)\) and a surface integral \(\int_{z=0}|\nabla v_3|^2/(2r)\,dS\). This is an open mathematical question about whether the formal energy identity survives the plane \(y_3=0\), which is exactly where the two spiral waves collide. Not a comparator typo.

`#7` and `#9`: requests for an independent Arb/FLINT verifier, written before the tar existed. They do not record a run on the 1.362896 TB archive. The audit’s own Arb replay (§5.2) is a different program and covers only the cuBLAS products of one run.

---

## 8. What of the neon / helium injections is a fact, and what is still a hypothesis

Confirmed against source or against the zero-float script:

- Helium traps (1) git freeze, (2) binary32-versus-binary64 table mix-up, (3) `hf_tree.json` is 10 outer files, (4) Julia 513/866 with the stage table above, (5) forced `fluid_lean` versus unforced Craik–Criminale Euler versus unforced DSS Navier–Stokes, (6) `#7`/`#9` are pre-archive.
- Extra precision fact: the certified CUDA is **13.0.1**, so glibc244 Table 3 (CUDA 13.3.1) is not the library that ran.
- `require(J == 1)` and the level-78 forcing-mode gate are in the program. Proposition B.1 (B.20) keeps \(\langle b_i, Mv\rangle\). The zone column is read.
- Port files are 75,799 of 80,670. Scratch ~80 TB is README text, distinct from the tar.
- Paper D.2 shifts \(10^{-19}\) and \(10^{-21}\) at diagonal entries of order one. Stage 13 binary64 loss is in `STATUS.md` in those words.
- Script: 22 split and 18 inert moduli; 58-versus-100-versus-75 at 180 bits; quaternion splitting on 53/53 odd primes \(p\le 251\); front-byte integers above; \(u/10^{-21}>111022\).

Quarantine, pending adversarial calculation:

- “24 cuBLAS call sites” as a grep of the Python tree. Withdrawn as a census. `CUDA.md:209–213` does state 6 + 9 bound-lines + 1 proposal + 9 = 24 bound lines and one proposal. The replay of those lines is 108 units and 12,179,959,356,690 numbers.
- “989 files are the profile.” Remainder only.
- “Unlocking `J≥4` multiplies the archive down by 40× or to <100 MB.” The 157/25 mode ratio is real. Under `J=1` the zone column is `zone ≡ 1` and moves no port bytes. The byte claim is not a measurement.
- The identity \(\langle b_i,\chi M_{\mathrm{skew}}v\rangle=\langle b_i,[\chi,M_{\mathrm{skew}}]v\rangle\). Withdrawn. In (B.14) \(\lambda_p(y)\) and \(\mu_p(y)\) already sit inside the integral, multiplying \(\operatorname{curl}\hat v_\iota\) and \(\hat v_\iota\). The commutator step needs \(M_{\mathrm{skew}}b_i=0\), which is the diamond exclusion it was meant to remove. Why-peeler §11 records the same retraction.
- What matches (B.14) and p. 53 is support disjointness: the integrand factor \(\lambda_p(y)\operatorname{curl}\hat b_{i,\iota}(y)\) is zero wherever \(\lambda_p\) vanishes or \(b_i\) vanishes. `tail.py:151–157` stores the piece supports. Lines 73 and 110 still forbid using them to lower `levels[0]` off \(\operatorname{supp} b_i\). A Young absorption of an overlap into \(\lambda_p|\Omega_p|\,|\operatorname{curl}\hat v|^2\), paid from the \(3/50\) budget in (B.21), is the shape of an estimate. The margin of that budget on this certificate is unmeasured.
- “Streaming reduces 80 TB to 287.2 GB.” 287,233,324,560 B is a two-front stack bound. It is a scratch-peak ratio against the ~80 TB planning figure (about \(278.5\times\)). README’s ~0.2 TB finished `WORK` is the empirical cousin. Neither rewrites the tar.
- \(r_u=2\alpha-1\) as a transfer theorem for SQG, MHD, and 4D NS. The script checks the arithmetic of that formula on a list of \((\alpha,\beta)\). It is not a theorem in the 89-page paper. Theorem 1.1’s compact-monodromy proof is written for 3D NS.
- A functor from `AdelicModel` to this DSS profile. No such map was found in the NS sources. The shared shape that **is** in the sources is weighted coercivity modulo a counted finite-rank defect: (B.20)–(B.22) and the stage-13 count \(n_-\le b\).
- `K_BLOCK_MAX` is **131056** in `residue_product.py`, not 131071.

---

## 9. Anomaly list (open)

1. `CellLayerChallenge.lean` (7,086 lines, 15-field `CellSystemCondition`) is not the comparator challenge. `CellLayerTheorems.lean` imports library `StatementDefs`.
2. Eight `PrintAxioms` theorems sit in no comparator, including the three `*_breakdown_*` consequences that are the public-facing theorems in `Solution.lean`.
3. `small_third` is quadratic in `sizeBound`; the paper-to-Lean step wants \(\varepsilon\le 1\) and does not say so.
4. `targetGap` subtracts a pin of the profile; the PDF’s \(\bar\ell\) is a pin of the perturbation.
5. `modelLabels` non-vanishing filter is Lean-only.
6. `#3` surface term at \(y_3=0\) is the same plane on which the two opposite spirals are glued. Unresolved.
7. cuBLAS trust is one-run, final-array, card-export. 96+96 truly finite complex `cos`/`sin` were accepted without a numeric comparison.
8. glibc244 Table 1 is binary32; Table 3 is CUDA 13.3.1; the run is CUDA 13.0.1 binary64.
9. Julia has no source in the repo. 328 of 513 “proved” conditions are text-diff carryovers. Stage 9 (130) and stage 13 (34, precision) dominate the logical gap; stages 11–12 dominate raw compute.
10. `hf_tree.json` cannot split the 1.362896 TB into profile / weights / meshes / finite-rank. Only the program’s three counters plus a 989-file remainder are local.
11. `functions.py:73` locks `J=1`. `tail.py:110` locks every forcing mode into \(\mathcal{D}_{\mathrm{levels}[0]}\). `tail.py:284` and `:410` implement zones, and under the legal weight they compute `zone ≡ 1`. `tail.py:151–157` already stores `eps_support` / `mu_support`. Paper p. 53 gives each \(b_i\) a compact cutoff and a square \([0,r_*]^2\) outside which every forcing field vanishes. The program holds force/generator support radius 165 (`LIMITS.md` §0). No file in this tree counts how many of the 2,548 cells miss that square, and none shows that lowering the outer level preserves \(n_-\le b\).
12. Four sizes, not one: tar 1,362,896,250,880 B; scratch ~65 TB + ~10 TB; stripped `WORK` ~0.2 TB; live two-front stack 287,233,324,560 B.
13. The stage-13 shift operator already in the GPU program is the \(\delta\)-shifted 90-bit residue factorisation (`BITS = 90`, front default `delta=1e-21`, `shift = pending + delta`, surplus \(<\delta\), `GRID_BITS = 92`). Julia’s binary64 loss is that operator run in a format where \(1+10^{-21}\) rounds to 1.
12. `fluid_lean` and `cc_unforced_euler.pdf` are different theorems from this DSS Navier–Stokes result. Citations that treat them as the same mechanism are false.

---

## 10. File pointers used as ground truth

- Thread: `THREAD_FULL.md`, `NOV20_THREAD.md`
- Paper: `repos/navier-stokes/paper/finite-time-blow-up-navier-stokes.pdf` pp. 1–3 (1.2–1.7), p. 12 (501/500), pp. 54–57 (B.1–B.2, (B.20)), pp. 71–78 (C.1–C.4, D.2)
- Lean: `lean/FractionalChallenge.lean:63–72` (definition) and `:74–80` (`sorry`), `lean/scripts/PrintAxioms.lean:3–29`, `lean/comparator-*.json`, `lean/CellLayerTheorems.lean:1–20`, `lean/CellLayerChallenge.lean:5752–5760`, `:6946–6949`, `:7027–7046`, `lean/ExtendedCertificateChallenge.lean:84–85`, `:188–191`
- Program: `certificate/nsorbit/weights/functions.py:73`, `weights/tail.py:64–65`, `:106` (scalar `c`), `:110` (forcing modes), `:151–157` (supports), `:284` (zone predicate), `:367` and `:410` (`active`); `data/read.py:59–60`; `arith/residue_product.py:27` (`K_BLOCK_MAX = 131056`); `elimination/numeric.py:28` (`BITS = 90`), `:103` (`delta=1e-21`), `:347–348`; `elimination/factor.py:650`, `:773`, `:796`, `:1148`; `elimination/stored_forms.py:42` (`GRID_BITS = 92`); `elimination/block.py:182` (`delta=1e-19`); `certificate/README.md` disk paragraph
- Audit lines: `CUDA.md:209–213` (24 bound lines + 1 proposal)
- Audit: `CUDA.md` §§b–e (tables at the 222-unit math-lib result and the 108-unit cuBLAS result), `LIMITS.md` §0
- Julia: `STATUS.md` stage tables, `status/stages.toml`
- HF: `papers/hf_README.md`, `papers/hf_tree.json`
- Euler: `papers/cc_unforced_euler.pdf` p. 1 and contents
- Forced Lean: `repos/fluid_lean/{affinecore,boussinesq-blowup,euler-blowup}/README.md`
- Issues: `issues_prs/ns_open_issues.json` `#3,#7,#26–#29`
- Script: `verify_neon_bedrock_lpi491.py`
