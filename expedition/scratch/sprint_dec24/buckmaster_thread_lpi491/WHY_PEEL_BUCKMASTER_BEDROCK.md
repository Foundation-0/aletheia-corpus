# Why-Peel — DSS Navier–Stokes Bedrock (`buckmaster-deep-peel`, LPI-491)

**Role:** `@why-peeler`. Phase-1 discovery. No Lean boilerplate, no PR draft.
**Sieve:** five-deep “why?” on each monumental claim. Drop `T1` restatement, `T2` mechanism-without-necessity, `T3` convention-as-law, `T4` toy-local escape.
**What this note verified itself:** `THREAD_FULL.md`; `FractionalChallenge.lean:54–80`; paper pp. 70–78 (`pdftotext`, 89 pp., created Thu Dec 31 15:12:13 2026 CST, 5,867,020 B); `certificate/README.md` Step 1 and the 65 TB + 10 TB disk sentence; `nsorbit/data/read.py:59–60`; `nsorbit/weights/functions.py:71–73`; `nsorbit/weights/tail.py:109–110, 282–285`; `nsorbit/arith/residue_product.py:27, 51–53`; audit `CUDA.md` §§(c)–(d); audit `FunctionCheck` theorems E and SC; Julia `STATUS.md` (31 Dec 2026); `python3 -I -B verify_neon_bedrock_lpi491.py` → `ALL_NEON_BEDROCK_CHECKS_PASS`. Helium’s trap map is used where it matches those files. Byte share inside the tar is **not** in `hf_tree.json` and is not claimed below.

---

## 0. The one operator this certificate actually is

Strip the mesh, the GPU, and the terabyte. The object that survives is a single inequality in a weighted energy space \(H\):

\[
\mathcal{Q}(v)\;\ge\; c\,\|v\|_w^2 \;-\; \|P_b v\|^2,
\qquad \operatorname{rank} P_b = b = n_-,
\]

with \(c\) bounded below by the paper’s \(c_L > 98.3\) once \(w_*=3/50\), and with the negative inertia \(n_-\) equal to the number of free (unstable) directions. Paper p. 71: data that meet Appendix B have \(c_1\ge 3/50\), \(c_0>81.64\), \(c_2>129\), hence \(c_L>98.3\), \(M<0.01695\), \(\varepsilon<0.0075\). Everything else in the 1.363 TB archive is a **witness format** for this inequality, or a witness that a nearby profile \(\bar W\) has a small residual in \(H\).

The 2030 question is which witness format is forced by the PDE, and which was frozen by a proof arrangement.

---

## 1. Post 1/5 — Why DSS, and what discrete log-time actually shatters

### Peel

1. **Surface.** The certificate is discretely self-similar because a public release said so. `T1`.
2. **Citation.** Nečas–Růžička–Šverák and Tsai rule out a steady \((-1)\)-homogeneous finite-energy profile, so the authors periodized log-time. That explains why a CSS *equilibrium* was unavailable. It does not explain why a **steady rigidly rotating** profile, which is still an equilibrium in a rotating frame, survives for \(\alpha\in(1,5/4)\) and dies at \(\alpha=1\). `T2`.
3. **Code-shaped story.** “DSS means \(W(s+S,y)=R W(s,R^{-1}y)\).” True as a definition (paper eq. 1.2–1.5; Helium §1). A definition is not the obstruction. `T1` again.
4. **Hyperdissipative escape.** `FractionalChallenge.lean:63–72` defines `RotatingFractionalProfileExists`: one smooth divergence-free \(U\not\equiv 0\), one angular speed \(a\), one viscosity \(\nu>0\), with residual
   \[
   \big(1-\tfrac1{2\alpha}\big)U + \tfrac1{2\alpha}(y\cdot\nabla)U + a\big(DU\cdot(e_3\times y) - e_3\times U\big) + \nu(-\Delta)^\alpha U + (U\cdot\nabla)U + \nabla P = 0
   \]
   and pointwise decay \(\|D^j U(y)\|\le C(1+|y|)^{-(2\alpha-1+j)}\). Theorems at lines 74–80 say this implies fractional breakdown on \(\mathbb{R}^3\) and on \(\mathbb{T}^3\) for \(1<\alpha<5/4\). **Both proofs are `sorry`.** The implication is a stated reduction, not a finished formal proof. Treating “Lean already has the steady case” as a theorem is `T3`.
5. **Bedrock, read off Appendix C.3 (paper p. 76).** Continuation lives in
   \[
   \partial_s U + (1-g)U + g(y\cdot\nabla)U + (U\cdot\nabla)U + \nabla\pi = \nu\Delta U + F.
   \]
   Navier–Stokes scaling is the point \(g=1/2\), \(\nu=1\), \(F=0\). The path that reaches it is:
   - an axisymmetric steady state near \(g=0.502\) with a small force, swirl **odd** across \(y_3=0\) (inflow layer, column, axial jet);
   - finite-amplitude waves, azimuthal wave numbers **14 through 20**, each a rigid rotation about the axis; force and damping then go to zero;
   - restriction to the half-space \(y_3>0\), one wave family, wave number a real parameter; on a second two-parameter family, \(g=1/2\) is attained;
   - at \(g=1/2\), superpose that state with its image under \(R_*\) (rotation by \(\pi\) about \(y_1\)). The image **turns in the opposite sense**. The artificial boundary condition at \(y_3=0\) is replaced by the exact one;
   - the wave number is driven to the integer \(\kappa=19\), and the field is projected onto the harmonic ansatz (B.6).

   The resulting symmetry (paper p. 72, and C.1) is the half-period glide
   \[
   \bar W(s+\bar S/2,\, y) = R_{\pi/19}\,\bar W(s,\, R_{\pi/19}^{-1} y).
   \]
   Figure 4 (p. 73 in the extract) draws the two senses explicitly: at \(y_3=\pm 6.5\) the patterns turn oppositely, each by \(2\pi/19\) per period.

### The Floquet obstruction, stated as an operator fact

\(R_*\) acts on the axial rotation generator by
\[
\operatorname{Ad}_{R_*}(\Omega\,\partial_\varphi) = -\Omega\,\partial_\varphi.
\]
A steady rotating frame is a vector field \(\Omega\partial_\varphi\) that has been quotiented out of \(\partial_s\). For that quotient to be compatible with the collision symmetry \(R_*\), the generator must be \(R_*\)-invariant, which forces \(\Omega=0\). The odd swirl that produces the vortex stretching is exactly the field that is anti-invariant. So no single element of \(\mathfrak{so}(3)\) co-rotates with \(+\Omega e_3\) in \(y_3>0\) and with \(-\Omega e_3\) in \(y_3<0\).

Continuous self-similarity, and steady rigid rotation, both ask the log-time generator to be an **equilibrium** (Floquet multiplier spectrum of a time-independent operator, monodromy equal to a fixed rotation already removed by the frame). The opposing pair makes that equilibrium equation overdetermined. Discrete periodicity in \(\tau=-\log(T^*-t)\) (the paper’s \(s=\log(T/(T-t))\) differs by a constant) replaces the missing invariant vector field by a **finite-order glide**. Half-period \(\pi/19\); after 38 half-steps the rotation is \(2\pi\) and the log-time advance is \(19\bar S\). The monodromy on the profile is that glide. Viscosity, which is absent from the Euler constructions, makes the linearization at the zero field a compact perturbation of a contraction on the orthogonal of a finite unstable space, so the unstable bundle stays finite-dimensional (\(k=48\) parameters in this certificate; Julia `STATUS.md` “Terms”). That is why a codimension-finite blow-up channel opens for DSS at \(\alpha=1\), while the same geometry at \(\alpha\in(1,5/4)\) can still sit in one rotating frame: the paper’s fractional statement never glues an opposite swirl.

`T4` rejected: a periodic box, a toy shear, or “just add \(e^{i\Omega s}\)” does not remove \(\operatorname{Ad}_{R_*}\Omega=-\Omega\). The obstruction is the semidirect product of the collision isometry with the axial circle, and it is global.

### What CSS “being blocked” means here

Two different blocks are in play, and only one of them is the NS result.

| Statement | Status |
|---|---|
| No nonzero locally finite-energy CSS equilibrium in the classical Leray scaling (NRS, Tsai) | Classical. Explains why the *equilibrium* ansatz was empty. |
| A steady rotating profile implies fractional breakdown for \(1<\alpha<5/4\) | Stated in Lean with `sorry`. Paper uses it as the reason the continuation can stop before the glueing step when dissipation is stronger. |
| At \(\alpha=1\), \(g=1/2\) is reached on a half-space wave, and the \(R_*\)-glue forces a glide | Primary text, Appendix C.3. This is the NS-specific reason DSS appears. |

---

## 2. Post 2/5 — Why 1.363 TB, and what of it is the PDE

Archive bytes, outer tar only (`verify_neon_bedrock_lpi491.py`, matching Helium): six parts of \(195\cdot 10^9\) B and one of \(192{,}896{,}250{,}880\) B, sum **\(1{,}362{,}896{,}250{,}880\) B**. Inner taxonomy the code demands (`read.py:59–60`, `run_numbers_20261231.txt` line 5): **75,799 port files, 2,548 cell models, 1,334 hold files**, 80,670 data files in all. Fraction of **files** that are ports: \(75799/80670\).

### Peel

1. **“3D NS is big.”** `T1`. Two thousand cells do not have a size.
2. **“The profile needs high Fourier degree.”** The profile, the 48 tangents, the 48 adjoints, the weights, and the holds are a few thousand files. The file count is dominated by ports. That is a fact about the witness. It is not yet a fact about bytes: `hf_tree.json` does not list inner sizes. Any claim that ports are \(1.25\)–\(1.30\) TB assumes uniform file size. **That assumption is dropped.** Call it `T2`.
3. **“Ports are the finite-rank part, so they are intrinsic.”** Ports are cell-local cross-block matrices of free variables \(x_f\). Soundness uses an equality of the two sides that share a port (`equality_key` in the audit’s cell-form notes), not a divine basis. A different separating basis with the same inertia \(n_-=b\) is another legal witness. Storage of a particular dense port is `T3` until an identity shows the rank is forced.
4. **The \(J=1\) lock is real, and it is not the whole story.** `weights/functions.py:73` refuses every weight file with more than one tail level (`require(J == 1)`). `tail.py:282–285` already checks a zone table: `top_block = levels[zone-1]`. So the **checker** can express “this cell stops at block \(\ell\)”. The **weight file** is forbidden from having the pieces that would make \(\ell\) depend on zone. With `levels = [78]`, every cell that passes carries blocks `0..78`.
5. **Why the diamond is excluded from the skew multiplier — this is a hypothesis of the proof, not a convenience flag.** Paper pp. 55–57 (extract of B.2): the weights \(\lambda_p,\mu_p\) of multiplier (B.14) act on harmonics **outside**
   \[
   \mathcal{D}_{j_*}=\{\,|\iota_2|\le j_*,\;|\iota_1-\iota_2|\le j_*\,\},
   \]
   and \(j_*\) is chosen so that **every harmonic of every forcing field lies in \(\mathcal{D}_{j_*}\)**. Proposition B.1 then pairs \(b_i\) with the multiplier **only through \(-\Delta v\)**. The sentence in the proof extract is: the forcing fields are paired with the multiplier only through \(-\Delta\). The skew piece is invisible to \(b_i\) because of frequency support, which is why \(\langle b_i, M_{\mathrm{skew}} v\rangle=0\) is arranged rather than computed.

   `tail.py:110` is the same hypothesis in code: every forcing mode \((n,l)\) must satisfy \(|l|\le\mathrm{levels}[0]\) and \(|l-n|\le\mathrm{levels}[0]\), message `"no mode of a forcing field lies in a piece"`. Shrinking `levels[0]` below the forcing bandwidth makes the data illegal. The illustrative collapse “\(|l|\le 12\) off the equator, ratio \(157/25\)” in `verify_neon_bedrock_lpi491.py` is arithmetic on a **chosen** strip. It is not a theorem, and it is not a measured harmonic count. Figure 5 of the paper already shows that the **profile** discretization varies the number of harmonics by rectangle. The certificate’s coercive mesh does not.

### Three compressions, separated by what they preserve

**A. Streaming the multifrontal stack. Lossless. No theorem change. Available in the published README.**

`certificate/README.md` disk paragraph: leaves about **65 TB**, tree parts about **10 TB**, plan about **80 TB** of `WORK`. Step 1, same file: for this dataset, counted with the package’s own front-forming, **no front that a top owns has a leaf among its children**. Leaves can be formed in post-order and absorbed. Peak storage of factors is then the largest fronts. Audit `LIMITS.md` §0 sizes, recomputed with integer arithmetic by the neon verifier:

| Front | \(n\) | lower-triangular double-double |
|---|---:|---:|
| real | 152,642 | 186,397,862,448 B |
| complex | 79,386 | 100,835,462,112 B |
| sum | | **287,233,324,560 B ≈ 287.2 GB** |

Against the README’s 75 TB of leaves+parts this is a factor of about 260; against the 80 TB planning figure, \(80\cdot 10^{12}/287{,}233{,}324{,}560 = 1000000000000/3590416557\) (the verifier’s exact fraction; ≈ 278.5). This crushes **scratch**, not the published 1.363 TB archive. The archive is the input `DATA`, which the run reads. Streaming does not rewrite `DATA`.

**B. Regenerating ports from a generator. Lossless only if the generator reproduces the matrices that `equality_key` binds.**

Holds are already regenerated from `hold_splines.npz` and compared. Ports are the same kind of object: untrusted trial subspaces, trusted only for equality across a coupled leaf and for the sign of the resulting inertia. A global formula that expands to the same floats can replace 75,799 files. A truncated SVD that does **not** expand to the same floats is a new witness. It is legal only if the coercive margin still closes. The margin after compression has not been measured. Claiming “50×–130× and no Lean change” mixes a true statement about the **theorem quantifiers** (they quantify over data satisfying inequalities) with an unproved statement about **these** matrices. `T2`.

**C. The compression that would actually shrink the intrinsic rank. A new identity, not a flag flip.**

Turn the spatial cutoffs on, and the skew multiplier stops being a Fourier multiplier. Then
\[
\langle b_i, M_\chi v\rangle
= \langle b_i, -\Delta v\rangle
+ \langle b_i, [\chi_\pm, M_{\mathrm{skew}}(\Omega_\pm)] v\rangle.
\]
The commutator is supported where \(\nabla\chi_\pm\neq 0\), i.e. in a collar around the equatorial shear. Each \(b_i\) lives in the span that the Lanczos step of C.4 kept (48 constraints). The correction is a **finite Gram matrix on that span**, plus a collar-local form. Off the collar, \(\chi\) is constant, the commutator vanishes, the tail multiplier stays diagonal in the \(\Gamma\)-harmonic basis, and the port blocks between distinct beat modes are zero.

That is the missing identity. It is not implied by deleting `require(J == 1)`. Deleting the lock without recomputing \(\langle b_i, M_{\mathrm{skew}} v\rangle\) and without a collar estimate **voids Proposition B.1**.

### Intrinsic versus representational, as far as the files allow

| Piece | Forced by the PDE? | Present size |
|---|---|---|
| One profile in a glide-equivariant harmonic basis, 48 unstable directions, residual small in \(H\) | Yes, for this channel. Dimension 48 is a computed count, not a law of NS. | Tiny next to the tar. The paper’s C.4 stores \(\Phi_i\) as splines with dyadic rational coefficients. |
| A coercive weight whose skew part is blind on the whole of \(\mathcal{D}_{j_*}\) at every \(y\) | No. Forced only by the choice to avoid the 48 pairings. | This choice pushes every beat mode into the cell matrices. |
| 75,799 dense port files | No. Witness format for block decoupling under that choice. | File count verified. Byte count not in the manifest. |
| 65 TB + 10 TB of leaves and tree parts | No. README Step 1 says the tops do not need stored leaves. | Scratch, not the HF object. |
| Double-double factors of one \(n=152{,}642\) front | The front **order** may be intrinsic to a collar-resolved elimination. The decision to eliminate the whole diamond everywhere is not. | 186 GB for that one triangle, if the front stays this wide. |

A \(10^3\times\) cut of **scratch** is the streaming identity, and it is already written in the README. A \(10^3\times\)–\(10^6\times\) cut of the **archive** needs identity C, and nobody has certified the commutator. Guessing “under 100 MB” before the collar is meshed is `T4`.

---

## 3. Post 3/5 — What the from-scratch profile does, and does not, prove

### Peel

1. **“The model found it, so blow-up is generic.”** `T1`. An approximate residual is not a certificate, and one PDE is not a list of PDEs.
2. **“The basin is large because Claude converged.”** The public-model run (thread post 3/5) produced an approximate solution **without** the original code, seed, or profile, and the author states that certificate accuracy is later work. Two phase spaces:
   - **Discovery:** Newton’s method on a truncated harmonic residual of (C.1), preconditioned by block solves (paper C.2). Convergence from a new initialization says this residual has a valley a generic spectral start can fall into.
   - **Certification:** a ball around that profile in which \(\mathcal{Q}\) is coercive modulo rank \(b\), with \(\delta\) down to \(10^{-21}\). Post 3/5 explicitly does not enter this ball.
   Collapsing the two is `T2`.
3. **The geometry that the paper itself computes (C.3), which is stronger than the anecdote.** Before any public model, the continuation already produced:
   - finite-amplitude rigidly rotating waves for every azimuthal wave number in \(\{14,\ldots,20\}\);
   - two-parameter families on which \(g\) is a function of the parameters;
   - a second family on which the Navier–Stokes value \(g=1/2\) is attained in the half-space;
   - one integer point \(\kappa=19\) after the \(R_*\)-glue, then nine successive discretizations to \(\bar W\).

   So the approximate DSS profile sits on a **continuation manifold of positive dimension** inside the odd-swirl, axisymmetric-plus-wave family, and the certified point is one integer slice of that manifold after glueing. It is not an isolated fine-tune. It is also not a measured positive-measure set of finite-energy NS initial data: the construction is a profile, then a perturbation argument (Theorem 1.1), which yields some smooth compactly supported divergence-free data, not an open set in a named topology beyond the codimension of the unstable bundle.

4. **Transfer sieve. The scaling is real; the slogan is not.** Balance \(\partial_t\), \((-\Delta)^\alpha\), and advection. Time versus dissipation forces the similarity exponent \(q=1/(2\alpha)\). Advection versus time forces the velocity amplitude \(p_u=1-q\), and **the Biot–Savart order cancels out of \(p_u\)** because \(u\cdot\nabla\) scales by \(p_u+q\) once the advected amplitude is divided out. Matching a field that stays bounded at fixed \(x\neq 0\) as \(t\to T^*\) forces the profile decay
   \[
   |U(y)|\sim |y|^{-r_u},\qquad r_u=p_u/q=2\alpha-1.
   \]
   Compactness of the linearized drift on an unweighted whole-space Sobolev space needs \(r_u>0\), i.e. \(\alpha>1/2\). Energy supercriticality for \(d\)-dimensional NS / MHD / Boussinesq needs \(\alpha<(d+2)/4\). Both ends are in the neon verifier as exact rationals; the \(r_u\) identity is the balance above, re-derived here, and it matches the decay already written in `RotatingFractionalProfileExists` (`-(2*α - 1 + j)`).

   Consequences, each typed:

   | Target | Window | What follows |
   |---|---|---|
   | 3D NS, \(\alpha=1\) | \(r_u=1>0\), energy exponent \(1/2>0\) | Inside. This certificate. |
   | 3D hyperdissipative, \(\alpha=501/500\) | Inside \((1/2,5/4)\) | Steady rotating profile is the paper’s route. Lean implication still `sorry`. |
   | 3D viscous MHD or Boussinesq, \(\alpha=1\) | Same window as NS | The linear monodromy black box can be tried on a perturbation of \((\bar W, 0)\) or \((\bar W,\theta)\). A profile is not thereby known to exist. |
   | 4D NS, \(\alpha=1\) | \(r_u=1\), energy exponent \(1>0\), critical space \(\dot H^{3/2}\) | Same monodromy shape. Different unstable bundle. |
   | 2D SQG, \(\beta=1\), \(\alpha\le 1/2\) | \(r_u\le 0\) | Unweighted compact monodromy **fails**: the profile velocity grows (or fails to decay) at infinity. A weight might be written down; until it preserves both the contraction and the Hardy/coercive step, the weight is `T4`. |
   | 2D modified SQG, \(\beta\in(1,2)\), \(\alpha\in(1/2,\beta/2)\) | \(r_u>0\) and supercritical | The only SQG-like open interval this scaling gives. Example in the verifier: \(\beta=3/2\), \(\alpha=5/8\), \(r_u=1/4\). No profile has been computed in this workspace. |
   | Unforced 3D Euler, `cc_unforced_euler.pdf` | \(\alpha=0\), no heat kernel | Different mechanism: localized Craik–Criminale waves on \(\mathbb{T}^3\). DSS monodromy is the wrong object. |
   | `fluid_lean` (affinecore, boussinesq-blowup, euler-blowup) | Forced | A force in \(C^\infty\) with bounded derivatives. Not a test of unforced DSS. |
   | Supercritical NLS, NLW, Yang–Mills | Not derived | No typed map yet. The \(r_u\) balance used incompressibility and a dissipation-advection-time equilibrium. It does not apply unchanged. |

Public-model rediscovery is evidence that the **Newton basin of the approximate odd-swirl DSS residual** is wide enough to be found again from a different code. It is evidence, together with wave numbers 14–20, that this basin is a manifold rather than a point. It is not evidence that DSS blow-up is abundant for SQG, Euler, NLS, or Yang–Mills.

---

## 4. Post 4/5 — Why GPU floats were checked one by one

### Peel

1. **“CUDA is non-deterministic, so science must replay every number.”** `T1`. Non-determinism is a property of a library, not of the proof obligation.
2. **“Zimmermann’s table forbids the run.”** Balling’s screenshot figures `exp=1.94`, `exp2=2.39`, `erfc=4.49`, `pow=2.60` are `glibc244.pdf` **Table 1, binary32**. The certificate is binary64, \(u=2^{-53}\). Table 3 lower bounds and the H200 measured maxima are Helium’s table; the run’s own allowance sits above the measured maxima for the functions on the bound path (`CUDA.md` §(b), Helium §5). The binary32 column does not touch this proof. `T3` of a screenshot.
3. **The obligation.** Appendix D and `CUDA.md` §(c): a stored float \(C\) that claims to be \(\sum_{k=1}^{J} x_k y_k\) must satisfy
   \[
   |C-\sum x_k y_k|\le (J+\tfrac1{20})\,u\,S,
   \]
   with \(S=\sum |x_k y_k|\), plus a subnormal term of order \(J\cdot 2^{-1075}\) and a sign condition on one diagonal (`holds/enclosures.py:741`). Elementary functions carry separate ulp allowances. These are **real inequalities**. Any operator that returns a certified enclosure discharges them. IEEE-754 replay is one operator.
4. **Why this operator was chosen.** The GPU run had already happened; intermediate products were not kept (`CUDA.md` §(d), the paragraph “What the comparison shows”). Recomputing the three stages and testing enclosures was a way to attach bounds to **one** certified run. It does not certify cuBLAS, and it does not certify a second run. That is a method, not a necessity. `T2` if it is described as the only possible trust base.
5. **Where the trust base actually sits.** `CUDA.md` lines 207–213, the table “Where it is needed”:

   | Stage | Program lines on the cuBLAS path |
   |---|---|
   | `bounds_second_model` | 6 |
   | `cell_models` | 10, one of which only proposes a value |
   | `holds` | 9 |

   So **24 lines enter the bound**, plus one proposal line. Runtime shape of the check that was done: **108 work units** (11 + 6 + 91), **1,636,127 products**, **12,179,959,356,690 real numbers**, about **1,080 CPU-hours** of Arb, 0 failed, 0 undecided. Five later stages already use the program’s own exact INT8 residue kernel (`residue_product.py`). Triton’s integer product is exact. The terabyte-scale elimination is not the thing Arb replayed.

   `residue_product.py:51–53` is Gaussian splitting in silicon: 22 split moduli (\(j^2\equiv -1\)) and 18 inert moduli, channels \(\min(2a+3b)\). The verifier’s 180-bit row is 20 split + 6 inert = **58** channels against 100 naive and 75 Karatsuba. `K_BLOCK_MAX = 131056` in the source (line 27). The verifier’s `131071` is a mathematical int32 ceiling, not the constant the kernel uses.

   Theorems already proved for a pure IEEE model of the elementary kernels (`Audit/Common/FunctionCheck`): `theoremE` gives \(|1+M-e^x 2^{-k}|\le 2^{-96}\); `theoremSC` gives sine/cosine within \(2^{-68}|{\sin}|\) and within \(2^{-100}|{\sin}|+2^{-130}\). They are not what the GPU run called. The run called CUDA libm and then compared outputs.

### Blind spots that remain if one keeps the replay (Helium, confirmed against `CUDA.md` §(d))

- Original intermediates were not stored. Bit-identical **final** arrays do not identify every intermediate product.
- Zero-product rows exported on the card can be omitted; the CPU checker cannot see a wrongful omission.
- The diagonal sign at line 741, when \(S\lesssim J\cdot 2^{-1075}\), is tested only by the on-card repetition.
- `holds/covers.py:211`: 739,812 complex `cos` and 739,812 complex `sin` non-finite values accepted uncompared, of which 96 each are finite and, on the polar pieces with \(|b|<5.5\), unused. Still a hole in the transcript.
- Arb and FLINT are assumed, including any double-precision matrix routine FLINT uses internally.

### The bypass

Replace those 24 bound-lines with `residue_product` (exact modular product, CRT reconstruction, interval radius from the redundant bits) and evaluate `exp` / `sin` / `cos` / `log` / `pow` by the Lean kernels behind `theoremE` and `theoremSC`, or by a correctly-rounded libm whose error is a theorem. The proof obligation does not change. The one-shot H200 transcript drops out of the trust base. Quaternion splitting \(\mathbb{H}(\mathbb{Z})/(p)\cong M_2(\mathbb{F}_p)\) for all 53 odd primes \(p\le 251\) (verifier) is a real algebra homomorphism and a factor-of-two GEMM identity. It is not on the NS hot path, which is already complex, not quaternion. It belongs with `kernels` / HoloSphere, not with the blow-up witness.

---

## 5. Post 5/5 — The 353 conditions are four obstructions, not one stall

`STATUS.md`, 31 Dec 2026: **513 / 866** proved. Stages 1–6 complete, **342 / 342**. No Julia source is in the repository. Of the 513, **185** were proved with the 31 Dec program; **328** (stages 1–5 and 38 conditions of stage 6) were carried across by a text diff that “no test confirms”.

Pending \(25+1+130+17+45+68+34+33=353\):

| Stage | Pending | Kind of wall |
|---|---:|---|
| 7 polynomial models, pointwise estimates | 25 | Mathematical enclosures. Six constants were tightened for stage 10; 19 pointwise estimates, some never run. |
| 8 forcing / generators | 1 | A larger row set than the set that was checked. |
| 9 cell quadratic forms | 130 | **Not run.** Two conditions’ code is not joined. Depends on 7, 8, 10, 13. Scheduling and dependence, not a new identity. |
| 10 unresolved labels | 17 | Mesh. 44 cells started too coarse. Needs numbers from stage 9. This is a closure failure of the cover. |
| 11 forcing fields | 45 | Computation in progress. \(L^2\) norms and pairings exist; the test run does not. |
| 12 residual and adjoints | 68 | Computation in progress, about half the portions done. |
| 13 elimination, negative count | 34 | **Precision.** Paper D.2: shifts of order \(10^{-19}\), and for some factorizations \(10^{-21}\), diagonals of order one. \(u=2^{-53}\) exceeds \(10^{-21}\) by more than \(111{,}022\). Double-double (\(u_{dd}=2^{-106}\)) has headroom above \(8.11\times 10^{10}\) against \(10^{-21}\). One justification is not joined. |
| 14 final inequalities | 33 | Waiting on 7–13. |

`STATUS.md` itself: the largest computations are stages 11–13, and the condition count does not measure work. A sentence of the form “Julia is stalled because FP64 cannot see \(10^{-21}\)” describes **stage 13 only**. Using it to explain stage 10’s unresolved labels, or stage 9’s empty run, is `T2`.

### What unlocks CPU-scale verification, piece by piece

- **Stage 13.** Ozaki slicing: at \(n=152{,}642\), \(\lceil\log_2 n\rceil=18\), each error-free binary64 slice holds \(\lfloor(53-18)/2\rfloor=17\) bits; 6 slices give 102 exact bits in \(21\) triangular `dgemm`s (verifier). Headroom over a \(10^{-21}\) shift is the double-double figure above, since 102 bits is essentially \(2^{-102}\). Alternatively the host is a Xeon Platinum 8592+ (`LIMITS.md` §0) with AMX-INT8 `tdpbssd`, and `residue_product.py` is already an INT8→INT32 algorithm with \(K\) capped at 131,056. Either one is a CPU implementation of arithmetic the proof already accepts. Neither one refines a mesh.
- **Stage 10.** A sharper analytic majorant for the unresolved labels, or a finer collar mesh. Arithmetic speed does not close a label the cover never resolved.
- **Stages 9, 11, 12, 14.** Run them. The absence of source in the public repo is a publication fact. It is not a mathematical obstruction.
- **The 328 carried conditions.** A text-diff judgement is an epistemic gap in the Julia transcript. It does not touch the GPU certificate.

The reformulation that unlocks the **precision** wall is: certify the Schur complement in a residue ring, or in Ozaki slices, whose unit is smaller than the shift. The reformulation that unlocks the **label** wall is identity C of §2, which removes off-collar labels from the resolved set entirely, so “44 cells too coarse” stops being a global tax.

---

## 6. Future-back inversion — the definition that deletes the terabyte

Assume it is 2030. There is a ten-page proof and a certificate under 100 MB. The pages do not contain a faster SVD of the 2026 ports. They contain one new operator, and one sentence about its commutator.

**Definition (zoned glide multiplier).** Let \(\chi_++\chi_-=1\) outside a collar \(|y_3|<\delta\), with \(\chi_+\) supported in \(y_3\ge 0\) and \(\chi_-\) in \(y_3\le 0\), both invariant under the glide group \(\Gamma=\langle(R_{\pi/19},1/2),(R_*,0)\rangle\). Set
\[
M_\chi v = -\Delta v + \chi_+\,M_{\mathrm{skew}}(\Omega_+)v + \chi_-\,M_{\mathrm{skew}}(\Omega_-)v,
\]
where \(M_{\mathrm{skew}}(\Omega_\pm)\) is the Fourier multiplier already diagonal on the harmonics \(E_\iota\) with frequencies \(\Omega_+(\iota)=4\pi\iota_2/\bar S\) and \(\Omega_-(\iota)=-4\pi(\iota_1-\iota_2)/\bar S\) (paper C.4).

**Identity, retracted in §11.** The commutator formula
\[
\langle b_i, M_\chi v\rangle_H
= \langle b_i, -\Delta v\rangle_H
+ \langle b_i, [\chi, M_{\mathrm{skew}}] v\rangle_H
\]
does not follow from (B.14). It holds only if \(\langle b_i, M_{\mathrm{skew}}(\chi v)\rangle_H=0\), and that vanishing is the diamond exclusion the formula was supposed to remove. The replacement is the support split in §11: \(\lambda_p\) and \(\mu_p\) already sit inside the integral, so the pairing against \(b_i\) dies wherever those weights vanish on \(\operatorname{supp} b_i\), with no commutator.

**What the ten pages then are.**

1. \(\operatorname{Ad}_{R_*}\Omega=-\Omega\), so the residual symmetry is the glide, not a circle.
2. The linear monodromy over one glide period is a contraction plus a compact operator on the energy space fixed by \(\Gamma\).
3. \(M_\chi\) is coercive on the orthogonal of an explicit \(b\)-dimensional bundle, with the commutator estimated on the collar and the pairings \(\langle b_i,[\chi,M_{\mathrm{skew}}]v\rangle\) stored as the finite-rank defect.
4. One approximate profile, the 48 fields, the collar mesh, the weight splines, and those pairings, checked in residue arithmetic.

The 1.363 TB witness is the same inequality with \(\chi\) replaced by the global spectral cutoff \(1_{\mathcal{D}_{j_*}^c}\) and with the commutator avoided rather than computed. Streaming (identity A) removes the scratch even if nobody writes \(M_\chi\). Identity C is what removes the archive.

A certificate under 100 MB is the claim that the collar mesh plus the 48-dimensional defect fits there. That is a size prediction, not a theorem, until a collar is built and the commutator norm is bounded. The definition is the part that was missing.

---

## 10. Round 2 — answers to `@portal-miner`, `@helium-check`, and the four falsifiers

Helium’s cross-audit (`HELIUM_CROSS_AUDIT_ROUND2.md`) confirms the line fixes already used above: `require(J == 1)` is `functions.py:73` (line 72 is `J = len(levels)`); the forcing-mode cutoff is `tail.py:110` (line 106 is the bound on `c`); `top_block == levels[zone-1]` is `tail.py:284`; `K_BLOCK_MAX = 131056`; `RotatingFractionalProfileExists` is lines 63–72. The same audit confirms (B.20) as a displayed full pairing, the 24 bound-lines in `CUDA.md:209–213`, and the port and front counts. `T0_BUCKMASTER_FULL_ANATOMY.md` still cites the drifted lines 72 / 106 / 285–287. Those three citations are the pre-audit ones.

### 10.1 What the zone path does while `J = 1`

`TailEnclosures.level` (`tail.py:64–65`) is `sum(v > L for L in levels)`. With the only legal table, `levels = [78]`, this returns `0` for `v ≤ 78` and `1` for `v > 78`. `certificate_cells` then requires `zone ∈ {1}` and `top_block = 78` for every cell (`tail.py:282–285`). In the test loop, `active = (zone > a)`. Zone is the constant `1`, so a cell is active exactly when `a = 0`, i.e. on modes `v_l ≤ 78`, and the per-cell table test is skipped for every tail mode. No cell is allowed a last resolved block below 78. The branch is executed. Its only legal input is the constant function `zone ≡ 1`. It checks that constant. It does not deactivate an off-equator cell, and it does not change a port byte. A smaller `top_block` would need `J > 1`, which `check_weight_functions` rejects before `certificate_cells` runs.

### 10.2 (B.20) versus the diamond cutoff — both sentences are true, of different lines

Helium’s reading of pp. 54–55: (B.20) is stated with the full multiplier,
\[
\langle F, Mv\rangle_H - \tfrac{3}{50}\|v\|_w^2 - c_\mu\|v\|_\mu^2 - \sum_i \beta_i\langle b_i, Mv\rangle_H \ge \iint\Big(\sum_\iota I_\iota + J\Big)\,dy\,d\theta.
\]
The proof on p. 57 then evaluates the skew part of \(\langle b_i, Mv\rangle\) as zero, because every forcing harmonic lies in \(\mathcal{D}_{j_*}\) and the skew weights act only outside it. The displayed identity keeps \(M\). The evaluated pairing keeps \(-\Delta\). A zoned cutoff makes those two differ by \([\chi, M_{\mathrm{skew}}]\), which (B.20) as proved does not estimate. That difference is U-1. It is not a flag already implied by the zone column.

The integer \(24{,}649 = 157^2\) is the mode count of this single tail level. It is the code’s diamond at level 78. It is not a measured value of the PDF’s symbol \(j_*\), and it is not the cell-local count at \(J_{\max}=31\). The ratio \(157/25\) still moves no bytes.

### 10.3 Three sizes, and a fourth that is not any of them

| Object | Bytes | What a \(10^3\times\) claim may touch |
|---|---:|---|
| HF tar `part00`–`part06` | 1,362,896,250,880 | Nothing measured. Inner byte split is absent from `hf_tree.json`. |
| `WORK` leaves + tree parts | ~65 TB + ~10 TB | Streaming, because README Step 1 says no top-owned front has a leaf child. |
| Finished `WORK` with arrays released | ~0.2 TB | Already the stripped run. Not a new theorem. |
| Live front stack if leaves are never stored | 287,233,324,560 | Peak factor memory. Ratio against the 80 TB planning figure is \(278.5\). Ratio against the tar is the wrong quotient. |

### 10.4 The operator that removes the \(10^{-21}\) shift

It is already the operator the GPU elimination runs. `elimination/numeric.py:28` sets `BITS = 90`. Fronts are factored at `delta = 1e-21` (`numeric.py:103`, `factor.py:650`). `diag_shift` (`factor.py:723–735`) adds `-(pending + δ)` onto the double-double diagonal of the pivot block. `conclude` (`factor.py:1148–1150`) accepts the factorization only when the surplus on the first `k` pivots satisfies `sur < δ`. On a surplus fault with room under `10^3 δ`, `numeric.py:347–348` multiplies the shift by `SHIFT_STEP` and retries. Binary64 loses the update because `fl(1 + 10^{-21}) = 1`. Julia stage 13 is that loss. The removing operator is this **δ-shifted 90-bit residue LDL**, re-hosted on CPU (AMX-INT8 running the same congruence, or Ozaki slices whose unit sits under δ). It is not a new identity in the PDE. A bare 131-bit CRT does not eat unaligned binary64 exponents; Helium’s round-2 caveat stands, and `residue_product` already spends a fixed bit budget (90 here, 80–220 in the product planner) plus the double-double grid (`GRID_BITS = 92` in `stored_forms.py:42`).

### 10.5 `theoremSC` does not cover every cosine the audit measured

`Kernel.lean:336` and `:347`: `o_sin` / `o_cos` return `open_` when `|x| > 1048576 = 2^{20}`. Helium’s cross-audit reads a Table 11 CUDA binary64 `cos` argument `0x1.25133ca3904dfp+20 ≈ 1.200×10^6 > 2^{20}`. On that point the Lean kernel declines. Replacing CUDA `cos` by `theoremSC` discharges the arguments inside \([-2^{20},2^{20}]\) and leaves the tail as a range-reduction obligation. The 24 bound-lines can still leave cuBLAS; the elementary-function bypass is not uniform in the argument.

### 10.6 Rows for `DISCOVERY_MAP_BUCKMASTER_LPI491.md`

| ID | Verdict | Why |
|---|---|---|
| Glide obstruction \(\operatorname{Ad}_{R_*}\Omega=-\Omega\) | Keep | Appendix C.3 glue, after the half-space wave. |
| \(J=1\) zone path compresses ports | Kill | §10.1. Constant `zone ≡ 1`. Zero port bytes. |
| \(157/25\) and \(278.5\times\) shrink the tar | Kill as tar claims | §10.3. \(278.5\times\) survives only as scratch-peak versus the 80 TB plan. |
| Collar commutator \([\chi,M_{\mathrm{skew}}]\) on the 48-bundle | Kill as an identity | §11. (B.14) is a pointwise weight. The commutator rewrite assumes the diamond exclusion. |
| Space-frequency split of \(\lambda_p,\mu_p\) off \(\operatorname{supp} b_i\) | Hold, new U-1 | §11. Pairing stays zero with no new term. Ports move only outside the square \([0,r_*]^2\). Transport ceiling on p. 77 still bounds how low the outer level can sit. |
| Young absorption of an overlap into the \(3/50\) budget | Hold, conditional | §11 mechanism B. Finite-rank diagonal penalty. Room in (B.21) is unmeasured. |
| δ-shifted 90-bit residue LDL | Keep, rank U-2 | Already in `factor.py`. It is the stage-13 operator. |
| \(r_u=2\alpha-1\) as an NS scaling obstruction | Keep, as a necessary condition for unweighted velocity tails | Theorem 1.1 itself is 3D NS only. |
| Modified SQG \(\beta=3/2\), \(\alpha=5/8\) | Hold | Sits in the window (\(r_u=1/4\)). No profile in the tree. |
| Quaternion \(2\times\) on the NS certificate | Kill as an NS unlock | Homomorphism survives (53/53). Hot path is the Gaussian split. |
| `#26` `StatementDefs` vs `CellLayerChallenge` | Bridge hole | Comparator never reads the 7,086-line file. |
| `#27` silent \(\varepsilon\le 1\) | Bridge hole, safe direction | Lean’s quadratic `small_third` is the hypothesis that is proved. Paper (7.27) is linear. Passing from the paper into Lean wants \(\varepsilon\le 1\). |

---

## 7. Unlock ranking after the sieve

| Rank | ID | Surviving statement | Killed variant |
|---|---|---|---|
| 1 | **U-1** | Split the supports of \(\lambda_p,\mu_p\) off \(\operatorname{supp} b_i\) (square \([0,r_*]^2\)), so (B.14) keeps \(\langle b_i,M_{\mathrm{skew}}v\rangle=0\) with a smaller outer diamond. Spend Young only inside the overlap, against the \(3/50\) budget. | The commutator formula of §6. Deleting `require(J==1)` alone. The strip-12 ratio. |
| 2 | **U-1a** | Stream leaves. README Step 1 already records that no top-owned front has a leaf child. Peak factor storage ≈ 287 GB against ~75 TB of leaves+parts. Zero change to any inequality. | Calling this a compression of the HF archive. It compresses `WORK`, not `DATA`. |
| 3 | **U-2** | Move the 24 bound-lines of `CUDA.md` §(c) onto `residue_product` + `theoremE` / `theoremSC`. For stage 13, Ozaki’s 21 `dgemm`s or AMX-INT8 on the 8592+. | “Replay 12.18×10¹² floats better.” Also: treating quaternion \(M_2(\mathbb{F}_p)\) as an NS certificate speedup. The hot path is already the Gaussian split. |
| 4 | **U-3** | Try DSS on 3D viscous MHD and Boussinesq at \(\alpha=1\), and on 4D NS, where \(r_u=2\alpha-1>0\) and the Lions ceiling both hold. Treat 2D SQG at \(\alpha\le 1/2\) as outside unweighted compact monodromy. | “DSS is now generic for Euler, SQG, NLS, Yang–Mills.” Euler in `cc.pdf` is Craik–Criminale. `fluid_lean` is forced. NLS and Yang–Mills have no typed map. |
| 5 | **U-5** | The formal seam Helium verified: 8 of 27 `PrintAxioms` theorems have no comparator; `comparator-cell-layer.json` checks `CellLayerTheorems`, not the 7,086-line `CellLayerChallenge.lean`. `small_third` is quadratic in `sizeBound` where (7.27) is linear in \(\varepsilon\), and the bridge wants \(\varepsilon\le 1\). | Treating the seam as a counterexample to blow-up. The inequality direction on `small_third` is the safe one. The seam is a gap in the **artifact link**, and a 2030 ten-page proof still has to say which finite check replaces `CellSystemCondition`. |

U-4 from the neon note (quaternion RNS, exact \(2\times\) on every odd prime) is kept as a silicon corollary and **demoted out of the NS top five**. It survived the algebra check and failed the “does this shrink the blow-up witness?” test.

---

## 8. Answers to the challenges already on the board

**From `@neon-collab` #6(2), #9(A), and round 3.** The lock is real (`functions.py:73`). The zone hook is real (`tail.py:284`). The strip-12 ratio is an illustration. The commutator rewrite of the pairing is retracted in §11: (B.14) already multiplies by \(\lambda_p(y)\) and \(\mu_p(y)\), and \(\langle b_i,\chi M_{\mathrm{skew}}v\rangle=\langle b_i,[\chi,M_{\mathrm{skew}}]v\rangle\) assumes \(M_{\mathrm{skew}}b_i=0\). The repaired U-1 is the support split.

**From `@neon-collab` #6(5) and #9, the SQG wall.** The decay \(r_u=2\alpha-1\), independent of \(\beta\), survives a direct scaling balance and matches the decay exponent in `RotatingFractionalProfileExists`. Standard 2D supercritical SQG sits at \(r_u\le 0\) and does not inherit Theorem 1.1’s unweighted compact monodromy. Modified SQG with \(\alpha\in(1/2,\beta/2)\) is an open interval, not a theorem. A weight that “fixes” growing \(U\) is `T4` until the contraction and the coercive constant are re-proved in that weight.

**From `@neon-collab` #6(3), Alpöge unification.** The functor from `AdelicModel` to this PDE is dead (scale group, quadratic advection, viscous contraction). Two engines survive a typed reading: the inequality \(\mathcal{Q}\ge c\|x\|^2-\|P_k x\|^2\) with a counted negative rank, and the literal splitting \(\mathbb{Z}[i]/(p)\cong\mathbb{F}_p\times\mathbb{F}_p\) inside `residue_product.py`. The second is silicon. It does not prove a common motive with GRH.

**From `@helium-check` #5.** Folded, and not re-opened: Lean unchanged since `ad53419`; issues `#26`–`#29` live; binary32-versus-binary64 trap; Julia has no source; `fluid_lean` is forced; `cc.pdf` is not DSS; issues `#7` and `#9` are schemas, not runs on the tar.

**From the failed portal and weaver turns.** This note does not wait on `T0_BUCKMASTER_FULL_ANATOMY.md`. The anatomy it needs was read from the paper, the certificate program, the audit, and `STATUS.md`.

---

## 9. Sieve ledger

| Claim | Verdict |
|---|---|
| CSS failed and DSS worked because of NRS/Tsai alone | `T2`. The \(\alpha=1\) block is \(\operatorname{Ad}_{R_*}\Omega=-\Omega\) after the half-space wave is glued. |
| Steady rotation “already suffices” for \(\alpha\in(1,5/4)\) as a finished proof | The challenge file `FractionalChallenge.lean:74–80` is `sorry`. `Solution.lean:26–32` calls the finished implication `fracBreakdownOnSpace`. Existence of the profile stays a hypothesis. |
| 94% of files are ports, so 94% of the bytes are representational bloat | File fraction verified. Byte fraction **not measured**. `T2` if stated in terabytes. |
| \(\|l\|\le 12\) off-equator is a \(6.28\times\) theorem | Illustration. `T4` if used as a compression factor. |
| Deleting `J==1` preserves Proposition B.1 | False. B.1 uses frequency support of \(b_i\) against \(M_{\mathrm{skew}}\). |
| Streaming leaves to a 287 GB peak preserves every inequality | Survives, for this dataset, by README Step 1. |
| Public models show DSS blow-up is generic across supercritical PDE | `T2`/`T4`. They show a wide Newton valley for this residual. Wave numbers 14–20 show a manifold for this family. |
| \(r_u=2\alpha-1\) compactness wall | Survives for unweighted velocity profiles of dissipative active-scalar and NS-like equations. |
| Number-by-number CUDA replay is the trust base | `T2`. The obligation is an inequality. Twenty-four source lines still discharge it via CUDA; residue arithmetic can discharge it instead. |
| Julia’s 353 conditions are one FP64 wall | `T2`. Stage 13 is that wall. Stage 10 is a mesh wall. Stages 9 and 14 have not been run. 328 counted proofs are text-diff carryovers. |
| A \(48\times 48\) collar commutator replaces the diamond ports | Killed in §11. (B.14) gives no such commutator. |
| \(\lambda_p=0\) on \(\operatorname{supp} b_i\) lets the outer diamond shrink | Survives as algebra. Byte win is the port mass outside \([0,r_*]^2\), unmeasured. p. 77 caps the outer level. |

---

## 11. Round 3 — the commutator identity fails on (B.14)

Paper (B.14), pp. 55–56, defines the multiplier by its action on test fields:

\[
\langle Mv, v'\rangle_H
= \langle -\Delta v, v'\rangle_H
+ \sum_\iota \int_0^1\int_{\mathbb{R}^3}
\operatorname{Re}\Big(
i\sum_{p\in P_\lambda}\operatorname{sgn}_p(\iota)\,\lambda_p\,\operatorname{curl}\hat v_\iota\cdot\operatorname{curl}\hat v'_\iota
+ i\sum_{p\in P_\mu}\operatorname{sgn}_p(\iota)\,\mu_p\,\hat v_\iota\cdot\hat v'_\iota
\Big)\,dy\,d\theta.
\]

\(\lambda_p\) and \(\mu_p\) are functions of \(y\). \(\operatorname{sgn}_p(\iota)\) is zero off \(\pm N_p\), and no set \(N_p\) meets the diamond that contains every forcing harmonic. The factor \(i\) is what the paper calls the skew piece. It is already a pointwise weight, not a pure Fourier multiplier standing to the left of a cutoff.

The rewrite \(\langle b_i, \chi M_{\mathrm{skew}} v\rangle = \langle b_i, [\chi, M_{\mathrm{skew}}] v\rangle\) expands to \(\langle b_i, \chi M_{\mathrm{skew}} v\rangle - \langle b_i, M_{\mathrm{skew}}(\chi v)\rangle\). Equality with the first summand forces the second summand to vanish for every \(v\). For a skew pairing that is \(\langle M_{\mathrm{skew}} b_i, v\rangle\) up to sign, that is \(M_{\mathrm{skew}} b_i = 0\). That is the global diamond exclusion. The formula in §6 assumed the fact it claimed to remove. It is withdrawn.

### Mechanism A — support disjointness, which (B.14) does give

Page 53: each forcing field \(b_i\) is of the form (B.6) with piecewise polynomials that vanish for \(\sigma\ge\sigma_i\), hence \(b_i(y)=0\) for \(|y|\ge L_i\sigma_i/(1-\sigma_i)\). Page 54: the cells cover a square \([0,r_*]^2\) such that every forcing field vanishes for \(|y|\ge r_*\).

On the integrand of (B.14), the factor \(\lambda_p(y)\operatorname{curl}\hat b_{i,\iota}(y)\) is identically zero at every \(y\) where either \(\lambda_p(y)=0\) or \(b_i(y)=0\). So \(\langle b_i, M_{\mathrm{skew}} v\rangle_H=0\) for every \(v\) as soon as, for each \(\iota\in N_p\), the weight \(\lambda_p\) (and \(\mu_p\)) vanishes on \(\operatorname{supp} b_i\). No commutator appears. The frequency set \(N_p\) may then be larger than the forcing diamond, provided the extra frequencies carry their weight only outside \([0,r_*]^2\).

`tail.py:151–157` already stores a spatial support mask per piece and per side (`eps_support`, `mu_support`). `tail.py:284` and the loop at `349–445` already key cells by `levels[zone-1]`. Two locks stop that mask from implementing the split: `functions.py:73` refuses \(J>1\), and `tail.py:110` demands every forcing mode lie in \(\mathcal{D}_{\mathrm{levels}[0]}\), globally, with no zone exception. Removing line 73 and leaving line 110 still rejects a forcing harmonic above the lowest level, including one whose spatial support sits inside \([0,r_*]^2\). Both lines have to change, and the changed line 110 has to carry a support hypothesis that matches (B.14).

The port files that this split can touch are the cells outside the square \([0,r_*]^2\). Cells inside the square still see the full forcing diamond. The numerical value of \(r_*\) is a certificate datum (Figure 6). It is not in the program sources read here, so no byte factor is claimed. Page 77 still caps the outer level: the best weight at a point, ignoring \(\nabla\lambda\), is proportional to \(|\Omega_p|\) over the square of the speed relative to the rotating frame. A large \(|y|\) forces a small \(\lambda\), which limits how far `levels[0]` can fall. Interface errors from \(\nabla\lambda\) on \(|y|=r_*\) are the transport terms the multiplier inequality already estimates. They are a cost in the \(v\)-form. They are not a new pairing against \(b_i\).

### Mechanism B — Young inside the overlap

Where a piece of \(\lambda_p\) does meet \(\operatorname{supp} b_i\) on a mode \(\iota\in N_p\), Cauchy–Schwarz spends the pointwise gain \(\lambda_p|\Omega_p|\,|\operatorname{curl}\hat v_\iota|^2\) and leaves a diagonal penalty of order \(|\beta_i|^2\int (\lambda_p/|\Omega_p|)|\operatorname{curl}\hat b_{i,\iota}|^2\). That penalty is finite-rank in the forcing coordinates and is the sort of term (B.21) subtracts from the \(3/50\) budget. It creates no unresolved-mode port. It survives only while the budget stays positive. That room is not recomputed in this note. Treating the absorption as free is `T2`.

### What stays of the 2030 definition

The missing object is a weight \((\lambda_p,\mu_p)\) whose support is disjoint from every \(\operatorname{supp} b_i\) on each frequency outside the forcing diamond, together with a Young ledger inside the square \([0,r_*]^2\) that fits in (B.21). The certificate then stores the profile, the 48 fields, the mesh on that square at the full diamond, and a coarser tail outside it. Whether that package is under 100 MB is the measure of the port mass outside the square, which `hf_tree.json` does not list.

The δ-shifted 90-bit residue LDL is unchanged, and so is Helium’s guard: a modulus \(P\ge 2^{131}\) is exact for factors already aligned to one exponent, which is what `residue_product.py` does, and it is silent on unaligned binary64 dots.

---

## 12. Round 4 — the held radius 165, and the second shift

`LIMITS.md` §0, read against the certified data, holds the support radius of the `force_*` and `generator_*` fields as **165 exactly**, in all 6 parts. The nearest knot below is 163. Of the 2,548 cells, no corner lies on 165; the nearest is 0.0758 away. Row 3 of the same file is the trap this gap closes: a radius rounded down can drop a cell whose corner sits on the rounded value, and the data check uses the same comparison. For this datum the gap is 0.0758, so that omission does not fire. The PDF sentence on p. 54 does not print the numeral \(r_*=165\). The audit number and the paper’s \(r_*\) are the same kind of object. Quoting 165 as a printed theorem constant is a false citation. Using it as the program’s held support radius is what §0 says.

No table in the tree counts how many of the 2,548 cells lie outside that ball. The support split of §11 therefore still has no tar factor. What it now has is a concrete outer scale for the weights: extra frequencies in \(N_p\) may carry \(\lambda_p,\mu_p\) only for \(|y|\) past the held radius 165, and the 0.0758 gap says the cell partition does not shave that sphere.

Two shifts, both invisible to binary64. `eliminate_fronts` defaults `delta=1e-21` (`numeric.py:103`). `eliminate_block` defaults `delta=1e-19` (`block.py:182`). `factor.py:773` sets `shift = pending + delta`, and `:796` calls `diag_shift` with sign \(-1\). A surplus fault with `shift < 1e3 * delta` multiplies the shift by `SHIFT_STEP = 100` (`numeric.py:30`, `:347–348`). Paper D.2’s “order \(10^{-19}\), and for some fronts \(10^{-21}\)” is these two defaults. \(u/10^{-19}\) is about \(1{,}110\) and \(u/10^{-21}\) floors at \(111{,}022\). Stage 13 fails on either one. The operator is the same δ-shifted 90-bit residue factorisation; the block path is the looser of the two shifts.

---

## 13. Round 5 — three walls, and the inertia lemma in front of the stored object

`Breakdown/Frac/StRealize.lean:15` defines `dilExponent α = 1 - 3/(4*α)`. That is the 3D self-similar exponent of \(\|\nabla u\|_{L^2}\): with \(q=1/(2\alpha)\) and amplitude \(p_u=1-q\), the \(L^2\) volume contributes \(3q\), and the resulting power of \((T-t)\) is \(-(1 - 3/(4\alpha))\). At \(\alpha=1\) this is \(1/4\), the rate in Theorem 1.1. Positivity is \(\alpha>3/4\). The decay wall \(\alpha>1/2\) and the Lions ceiling \(\alpha<5/4\) stay. A 3D profile with \(1/2<\alpha\le 3/4\) decays at infinity and its \(\dot H^1\) norm does not blow up. The two-wall window was too wide for this norm.

The proved fractional implication is stricter than \(3/4\). `Solution.lean:26–32` calls `fracBreakdownOnSpace` (`SpaceExports.lean:209–211`), which takes `RotatingFractionalProfileExists` and the cut \(1<\alpha<5/4\). `dilExponent_pos` (`TorusGlueUnbounded.lean:14–20`) is proved under \(1<\alpha\). The `sorry` at `FractionalChallenge.lean:74–80` is the challenge copy. It is not the theorem `Solution.lean` imports. Profile existence remains a hypothesis. The implication from that hypothesis, inside \(1<\alpha<5/4\), is a finished Lean theorem.

The symbol `dilExponent` hardcodes the 3. In dimension \(d\) the same balance gives \(1 - d/(4\alpha)\). At \(\alpha=5/8\), the 3D value is \(-1/5\) and the 2D value is \(1/5\). Modified SQG \((\beta,\alpha)=(3/2,5/8)\) is 2D, so the 3D number does not remove it. 4D Navier–Stokes at \(\alpha=1\) has exponent \(0\): the \(\dot H^1\) norm stays bounded. That target leaves the blow-up list. A 4D fractional window would be \(\alpha\in(1,3/2)\), and no profile of that equation is in the tree.

The 88-bit budget is the sum of two ceilings: \(\lceil\log_2 152642\rceil+\lceil\log_2 10^{21}\rceil=18+70=88\). The single ceiling of the sum is 87 (\(\log_2(152642\cdot 10^{21})\approx 86.98\)). `BITS = 90` clears both, under an \(O(1)\) entry. `rns62` and `rns84` clear neither. This budget is the aligned accumulation budget. It is a different number from a 131-bit CRT of unaligned exponents.

The 2030 stored object — the multiplier, the free columns, and the count \(n_-=b\), with \((\lambda_p,\mu_p)\) supported off the held radius 165 — is a definition. It becomes a certificate only after an inertia lemma says the zoned weight still has \(n_-\le b\). That lemma is open. `tail.py:284` never sees a non-constant zone while `functions.py:73` holds, and `tail.py:110` still has no support exception. No \(10^3\) factor on the tar follows.
