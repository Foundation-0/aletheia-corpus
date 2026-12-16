# Cross-Track Exact-Operator Braiding (SOP-22b + Law 5): Moran–Cordella Riesz Simplex (`math0#134`) × Terence Tao ISP (`math0#135`)

You are an autonomous frontier mathematical researcher applying The Aletheia Method: **Law 5 Exact-Operator Cross-Pollination (Stage A label-stripping -> Stage B bare coordinate-free operators -> ZERO vocabulary smuggling!)**, **Law 2 Steelman before Falsifying**, **Law 3 Exact-Z/Q Adversarial Verification**, **SOP-22b Braiding (including destructive-interference falsification checks!)**, **SOP-27 Recursive Why-Peeling (L0->L5)**, and **LPI-95 5-Lens Neighbor Excavation (`U-1..U-5`)**.

## Primary Ground-Truth Sources on Disk (Read ALL Relevant Sections First!)
1. Moran–Cordella (`math0#134` + `frontier_riesz_open_strike`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/SOP27_WHY_PEEL_RIESZ_SIMPLEX.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_sop27_riesz_unlocks.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/REPORT_RIESZ_OPEN_STRIKE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/verify_riesz_open_strike.py`
   - Also check if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/SOP27_WHY_PEEL_RIESZ_OPEN_STRIKE.md` exists by the time you start!
2. Terence Tao ISP (`math0#135` + `frontier_tao_beyond_companion` if landed):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/verify_sop27_isp_unlocks.py`
   - Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/` if present!

Write ALL outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/`.
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
DO NOT run `lake build` or exceed 1 GiB RAM.

## Stage A -> Stage B Bare-Operator Extraction & Four Falsifiable Exact-Operator Braids

First strip ALL domain labels ("electrostatics", "Riesz energy", "charges", "inverse spectral problem", "shielding") down to bare typed mathematical objects and test **ALL FOUR** exact-operator braids (plus discover any 5th braid that emerges organically from the algebra!):

### Braid 1 (Carathéodory–Toeplitz / Fejér–Riesz / KMS Moment Identity for Planar Riesz Hessian $\det H$)
- **Observation:** In Moran–Cordella (`T2` + `math0#134`), at any planar equilibrium $p$ with positive barycentric/force weights $\mu_k > 0$ ($\sum_{k=1}^N \mu_k = 1$) and unit directions $u_k = z_k/|z_k| = e^{i\theta_k} \in \mathbb{T}$ ($z_k = a_k - p$):
  1. Force balance is the **1st trigonometric moment vanishing**: $c_1(\mu) := \sum_{k=1}^N \mu_k e^{i\theta_k} = 0$ (zero first moment of the discrete probability measure $\mu$ on $\mathbb{T}$!).
  2. The Hessian anisotropy parameter is the **2nd trigonometric moment**: $c_2(\mu) = Z(p) := \sum_{k=1}^N \mu_k e^{2i\theta_k} = \sum_{k=1}^N \mu_k \frac{z_k}{\overline{z_k}}$, and $\det H / (\alpha\kappa)^2 = (d-1)^2 - d^2 |c_2(\mu)|^2$ (with $d = (\alpha+2)/2$)!
- **EXACT BRIDGE TO TAO ISP (`math0#135`):**
  - The pair $(c_1(\mu), c_2(\mu)) = (0, Z)$ lies in the **Carathéodory–Toeplitz moment body** $\mathcal{C}_2(\mathbb{T}) = \{T_2(\mu) \succeq 0\}$ whose boundary/extremals are governed by **Fejér–Riesz spectral factorization, Schur–Cohn / Szegő orthogonal polynomials, Blaschke products, and the exact KMS Toeplitz cone** of `math0#135`!
  - **TESTABLE EXACT THEOREMS TO PROVE OR FALSIFY:**
    1. Derive the exact **$3\times 3$ Hermitian Toeplitz matrix** $T_2(\mu)$ with $c_0 = 1, c_1 = 0, c_2 = Z$ and its Schur complement (`1 - |Z|^2 >= 0` -> exact Fejér–Riesz factorization of $\det H$!). What is the EXACT **minimum support size $N$** (Carathéodory rank!) realizing any $(c_1=0, c_2=Z)$?
       - Show rigorously: for $N = 2$, $c_1 = 0 \implies u_2 = -u_1 \implies |c_2| = 1$ (rank-1 Toeplitz wall!); for $N = 3$, $\mathrm{rk}(T_2) \le 3$ and the affine decomposition $u_k^2 = Z + b z_k + c \overline{z_k}$ with $|b| < |c|$ forces a **unique Blaschke/Carathéodory phase geometry**! Does Carathéodory–Toeplitz rank + Schur–Cohn directly explain BOTH:
         (a) why $N=3$ triangles have universal `0` physical cusps, AND
         (b) why $N=4$ convex quads break the Carathéodory rigidity to unlock $M_2^{\text{convex}}(4) \ge 3$?
    2. **HIGHER-ORDER TOEPLITZ MOMENTS $c_3(\mu), c_4(\mu)$ AND THE THIRD DERIVATIVE $D^3 U$ (CUSP CONDITION!):** Express the exact planar cubic derivative $D^3 U(p)$ (and the cusp / fold / butterfly singularity tensor!) in terms of the **3rd and 4th trigonometric moments** $c_3(\mu) = \sum \mu_k e^{3i\theta_k}$ and $c_4(\mu)$ (weighted by $r_k^{-1}$)! Test whether the **Carathéodory–Toeplitz / Fejér–Riesz / KMS polynomial determinant** $T_3(\mu) \succeq 0$ gives an exact universal algebraic inequality connecting Hessian degeneracy $|c_2| = (d-1)/d$ to the cubic cusp tensor $c_3$ — i.e., **the exact KMS / Schur–Cohn operator from Tao ISP directly proves or bounds Riesz cusp bifurcations**!!

### Braid 2 (Universal `(-1/3)`-Convexity SOS & Lemma 6.1 Applied to Tao ISP Matrix/Spectral Bounds — AND Vice Versa!)
- **Observation:** In Moran–Cordella (`math0#134`), `|M_r''|` is universally `(-1/3)`-convex for ALL $r \in (-1, 3/2)$ via the 3-term exact SOS $\frac{(1+r)^2}{1+r} + \frac{(2-r)^2}{2-r} = 3$, sharpening Lemma 6.1 to $(1+r)\mathbb{E}[y^2]$. Meanwhile in Tao ISP (`math0#135`), both the Hermitian KMS extremal $W^*(M,\varepsilon) = 2(U_M(x)-1)$ and the non-normal companion block $W_{\text{comp}}^{\text{strict}}$ optimize spectral-radius / singular-value power means $\left(\frac{1}{D}\sum \sigma_i^{2r}\right)^{1/r}$ and Chebyshev/U_M moment inequalities!
- **TESTABLE QUESTION (Steelman + Kill Gate!):**
  - Apply the exact `(-1/3)`-convexity / sharpened Lemma 6.1 inequality to the **singular-value / eigenvalue power means** of the Tao ISP companion & KMS perturbation matrices $Y$ (`M_r(\sigma^2)` for $r \in (-1, 3/2)$, especially $r=1/2$ nuclear norm, $r=1$ Frobenius norm, $r=3/2$ Schatten-3, $r\to 0$ log-determinant!).
  - Does this give a **provably sharper exact-$\mathbb{Q}$ lower bound** on $\|Y\|_{\text{op}}$ from $\det(Y)$ and $\mathrm{tr}(Y^\top Y)$ (or tighten Tao's perturbation budget / `W*(M, eps)` / `D` lower bound), OR is it equivalent to/weaker than standard AM-GM/Schur inequalities? Be 100% honest (Law 4 & `SOP-22b` destructive-interference check)!
  - Conversely: does Tao's **KMS quadrinomial / Fejér–Riesz positive-polynomial dual** tighten the **Fiber-Deficit** (`32.045` vs `3.170`) or optimal Hölder-`sup` vs Carathéodory-`inf` gap in Moran–Cordella Open Q3?!

### Braid 3 (Exact-$\mathbb{Q}$ Companion-Block / Schur–Cohn Shielding Unification for Both Polynomial Families!)
- **Observation:**
  - In `math0#135`, Pure-$\mathbb{Q}$ companion blocks + exact Sylvester/Schur–Cohn tests eliminate $\mathbb{Q}[i]$ & floats (`D_R = D_C`) for Tao's ISP target polynomials and KMS quadrinomials $P_{M,t}(z) = t z^{M+2} - z^{M+1} - z + t$.
  - In `math0#134` + `T3`, regular $D$-simplex companion equilibria obey exact rational polynomials $Q_{D,m,d}(t) = B(t)^a (1-mt)^b - A(t)^a (1+lt)^b = 0$ (e.g. $9t^3 - 6t^2 + 13t - 3 = 0$ at $D=4, m=2, \alpha=2$), and the fold curve $\sigma_m$ is where a root pair collides on $(0, 1/m)$!
- **TESTABLE QUESTION:**
  - Via the Cayley / Möbius transform $t \in (0, 1/m) \leftrightarrow w \in \mathbb{D}$ (or $z = (1-2mt)/(1) \in (-1,1)$), map the regular-simplex ray polynomial $Q_{D,m,d}(t)$ onto the **Schur–Cohn / companion-matrix stability operator** of `math0#135`!
  - Does the **Schur–Cohn / Bézout-Sylvester matrix inertia** (the exact same positive-definite rational Cholesky / Hermitian inertia engine from `math0#135`!) simultaneously certify:
    (a) root counts of $Q_{D,m,d}(t)$ in $(0, 1/m)$ and the exact algebraic fold discriminant $\Delta(Q_{D,m,d}) = 0$ (giving an **exact algebraic characterization** of the transcendental-looking fold threshold $\sigma_m$ for rational $d = a/b$!), AND
    (b) whether there is a direct **companion-matrix realization** whose eigenvalues/perturbation threshold literally encodes the Riesz simplex bifurcation?!

### Braid 4 (Shared Structural Obstruction / Parity & Codimension Theorem — AND Honest Falsification of Spurious Analogies!)
- Compare the **exact obstruction triples** $(R, T, C)$ of BOTH tracks side by side:
  - `math0#135`: odd-degree real-matrix parity wall $D^*_{\text{int}}(2M+1, \varepsilon) \ge 2M+4$ + non-normal companion beat strictly below $W^*(M,\varepsilon)$ iff $(M/(M-1))^2 < 2 \iff M \ge 4$.
  - `math0#134`: `D=2` complex-conformal incenter collapse (`codim = 0`) vs `D >= 3` trace-free symmetric isotropy obstruction `codim = (D-2)(D+1)/2 > 0` + `N=3` affine rigidity vs `N=4` convex-quad 3-minimum escape (`M_2^{convex}(4) >= 3`) + harmonic flat-origin index $(-1)^{D+\lfloor D/2\rfloor}\binom{D}{\lfloor D/2\rfloor}$.
- **Explicit Law-5 / `SOP-22b` Filter:** Separate **GENUINE exact-operator unifications** (proven by explicit exact-$\mathbb{Q}$ algebraic maps / identities / inequalities!) from **DESTRUCTIVE INTERFERENCE / FALSE ANALOGIES** (log explicitly every candidate bridge that FAILS exact-operator transfer!).

## Verification, `SOP-27` Self-Peel & Deliverable Discipline
1. Write a clean zero-shared-code exact-$\mathbb{Z}/\mathbb{Q}$ verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/verify_braid_riesz_x_tao.py` (**0 bare `assert`s**, exact `Fraction`/`SymPy`, deterministic SHA-256 JSON certificate `BRAID_RIESZ_X_TAO_CERT.json`).
2. Verify `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao` (`PASS`, `PYCACHE=0`).
3. Write the full `SOP-27` Recursive Why-Peel (`L0->L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + Braid Verdict Matrix (`PASS` / `FALSIFIED` / `DESTRUCTIVE_INTERFERENCE`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO.md`
4. Write a concise final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao_receipt.txt` (`<= 25` lines) summarizing every verified exact-operator bridge, every falsified/pruned analogy, verbatim key identities, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, and Law-4 tags (`N0/N1/N2`).
