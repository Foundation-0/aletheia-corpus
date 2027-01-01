# NEON Independent Cross-Family Audit: De Gregorio Spectral Index & Motives Razor

**Referee:** `neon-infer-physics` (zero-shared-code pure-stdlib verifier `neon_audit_degregorio.py`, `python3 -I -B`, GPU idle).

## Executive Verdicts

| Target Theorem | Novelty | Audit Verdict | Formalization Note |
|---|---|---|---|
| **1. De Gregorio Unstable Index ($n-1$ on $H^{3/2}$) & $H^2$ Count ($n-1-2\lfloor n\theta_*\rfloor$)** | **Genuine `N2`** | **`SURVIVED_ESCALATE_MATH0_PR`** | Expand 1-line step $h_k'\le C'$ via quotient rule (not $h_k\le C$) |
| **2a. Motives Razor §II ($\min D_0 = \min(g,N)$ + Stepanov witness)** | **`N1`** (self-graded) | **`SURVIVED_ESCALATE_MATH0_PR`** | Field-independent; 0 bugs over $\mathbb{Q},\mathbb{F}_2,\mathbb{F}_3$ ($n=3,4,5$) |
| **2b. Motives Razor §III ($\mathcal{O}_{\mathbf{P}^1}(n-1)$ multiplication flattening $e=0$)** | **`N1`** (self-graded) | **`SURVIVED_ESCALATE_MATH0_PR`** | State $J_3$ surjectivity explicitly for full 3-point jets vs scalar $B_3=k$ |

---

## 1. Primary Audit: Periodic De Gregorio Spectral Index (`BUCKMASTER_PDE_INVERSION_REPORT.md`)

### (a)–(b) Exact PDE Fourier Links, Skew-Weight Cancellation & Rational Certificates
Re-derived $L\eta = C_0\eta - S H\eta - (S/n)\eta_x + nC_0\partial_x^{-1}H\eta$ directly from $\omega_t + u\omega_x = u_x\omega$, $u_x = H\omega$ at $\omega_*=-\sin(nx)$ ($u_*=\sin(nx)/n$):
- **Links (`PASS`):** Direct Fourier matrix entries match $o_s = -(s-1)^2/(2s)$, $b_s = (s^2-1)/(2s)$ identically for $n=2..5, |k|\le 25$; class-$0$ columns $k=\pm n$ ($s=1$) vanish identically, leaving a bounded triangular extension of two skew rays $K_2$ with zero off-axis spectrum.
- **Skew cancellation & central coupling (`PASS`):** Exact rational checks verify $w_{s+1}o_s + w_s b_{s+1} = 0$, $-o_s b_{s+1} = c_s = f_s f_{s+1}$, $b_x b_y = f_x f_y = D = (2+p)/4$, and $1/f_t = (t-1)^{-2} + \frac{3}{2}(t-1)^{-1} + \frac{1}{2}(t+1)^{-1}$.
- **Imaginary-axis sign & winding number (`PASS`):** Re-derived $Q(i\tau)/(i\tau)$ from scratch: $ab=DAB$ kills the real constant in $\Im Q$, yielding $\Re(Q/z)$ verbatim. Proved all-$x\in(0,1)$ polynomial positivity: $(x+1)^4(x+3)-x(x+2)^3 = x^5+6x^4+12x^3+10x^2+5x+3>0$ and $(2+xy)(x+1)-y(x+2) = x(4+x-x^2)>0$. Hence $\Re(Q/z)<0$ on all of $i\mathbb{R}$, semicircle+axis increments are $+3\pi-\pi=2\pi$, giving **exact root count $1$** in $\Re z>0$ (real, simple; no complex eigenvalues).

### (c) Independent High-Precision $\theta_*$, Barrier Certificate & $n=2..9$ Cross-Check
- **Independent 16-term Laurent series (`PASS`):** Solved $(h(s)-1)h(s+1)=C(s)$ from scratch in exact $\mathbb{Q}[[1/s]]$; terms $0..9$ match the report's $P(s)/32768$ identically.
- **Exact barrier for ALL $s\ge 4$ (`PASS`):** Shifted polynomial expansion at $s=4+t$ cancels $t^9..t^{18}$ identically to $0$ and yields strictly positive integers on all $t^0..t^8$ for both upper and lower barriers plus $H_-(4+t)>1$.
- **60-digit `Decimal` & exact `Fraction` $\theta_*$ (`PASS`):** Independent bisection yields $\theta_* = 0.222056183900900592104604219060\dots$, strictly inside the 18-digit enclosure $(222056183900900592, 222056183900900593)/10^{18}$. Exact 128-step `Fraction` intervals give $10^{21}F(\text{lo})\in[319.90, 323.58]$ (report `[319,324]`) and $10^{21}F(\text{hi})\in[-2755.54, -2751.86]$ (report `[-2756,-2751]`).
- **Direct finite-matrix determinant check $n=2..9$ (`PASS`):** Without using the CF, 2-term determinant recursion on truncated $M=1200$ weighted matrices confirms sign changes across every $\lambda_x$, matching $H^{3/2}$ index $n-1$ and $H^2$ dim $n-1-2\lfloor n\theta_*\rfloor = [1,2,3,2,3,4,5,6]$ for $n=2..9$ (including the tight $2/9>\theta_*$ crossing at $n=9$, $\lambda_{1/5}=0.4819 < 1/2 < \lambda_{1/4}=0.5201$).

### (d) Analytic, Domain & Regularity Audit (Hunting for Hidden Gaps)
- **Carleman skew-adjointness & maximal domain:** Verified $\sum 1/\sqrt{c_{s+j}} = \infty$, deficiency telescope $\sum_0^N |v_j|^2 \le a_N |v_N v_{N+1}|$ rules out $\pm 1$ defect vectors, and the central coupling is rank-2 bounded, so $\mathcal{D}_{\max}(L_r)=\mathcal{D}(K_x)\oplus\mathcal{D}(K_y)$.
- **Asymptotic continuation & Hausdorff moment operator:** Verified $r_t(z/f_t+r_{t+1})=1+O(t^{-3})$, Lipschitz constant $|1+z/t|^{-2}\le 1+1/(2t)<1+1/t$ on compact subsets of $\Re z > -1/4$, Casoratian uniqueness $W_{j+1}=-W_j \Rightarrow W\equiv 0$, and Cayley/Poisson extension $|R_s|\le 1$ to $\Re z>0$. Directly implemented the positive Hausdorff measure operator via additive convolution in $u=-\ln r$ ($d\nu/du = (u+\frac{3}{2})e^{-(s-1)u}+\frac{1}{2}e^{-(s+1)u}\ge 0$), matching complex CF $R_s(i\tau)$ across $\tau\in[0.7,2.0]$.
- **Sobolev cutoff & strict floor formula:** $|\hat\eta_{s+j}| \asymp |u_j|/\sqrt{f_{s+j}w_{s+j}} \asymp j^{-2-\lambda_x} \Rightarrow \eta\in H^s \iff s<3/2+\lambda_x$. Because $\lambda_x>1/2$ is strict, $n-1-2\lfloor n\theta_*\rfloor$ holds unconditionally even without proving $\theta_*\notin\mathbb{Q}$.
- **Minor exposition note (NOT a mathematical error):** In the $H^2$ monotonicity proof, "$0\le(\log h_k)'\le(\log C)'$ and then $0\le h_k'\le C'$" skips the quotient-rule step (since $h_k>C$ near $s=1^+$!). The true 1-line justification uses $h_k\ge 1$ and $h_k'\ge 0$ directly: $h_{k+1}' = C'/h_k(\cdot+1) - C h_k'(\cdot+1)/h_k(\cdot+1)^2 \le C'$. With exact $C'(s)=(s-1)(2s^2+5s+5)/(s+1)^2$, the $F_k'$ upper bound is verified $\le -0.5192 < 0$ across $[0, 0.30]$.

### (e) Prior-Art Novelty Check (`N2` Confirmed)
- **Jia–Stewart–Šverák (ARMA 2019):** nonlinear stability around ground state $-\sin(x)$ ($n=1$).
- **Lei–Liu–Ren (2020), Chen–Hou–Huang (2019), Castro–Córdoba (2008):** global well-posedness / blowup profiles / nonlocal CLM — distinct problem.
- **Guo–Jiu (arXiv:2506.02800, 2025):** stability/instability near $-\sin(2\theta)$.
- **Pascual-Caballo (arXiv:2610.03287, 2026):** proves existence of **one** real unstable eigenvalue $\lambda_n\in(0.56,0.6)$ (matching $\lambda_{\max}\in[0.564,0.596]$) via Fuchsian ODE + interval arithmetic for Hadamard nonlinear instability. Does **not** prove the complete spectrum across all $n-1$ fibers, absence of non-real eigenvalues via Hausdorff moments, exact $H^{3/2}$ index $n-1$, or exact $H^2$ dimension $n-1-2\lfloor n\theta_*\rfloor$. **Genuine `N2`.**

---

## 2. Secondary Audit: Motives Razor §§II–III (`MOTIVES_BEDROCK_RAZOR_REPORT.md`)

- **§II (`min D_0 = min(g, N)`):** Proof via $P^1$-compression and survivor counting is completely field-independent. Independently tested **360 random complete flag triples** over $\mathbb{Q},\mathbb{F}_2,\mathbb{F}_3$ ($n=3,4,5$) with `0` violations, verified all equality constructions $0\le g\le 2N$ hit $D_0=\min(g,N)$ exactly, and confirmed the sparse Stepanov witness $(n=3,p=2,(0,2,3))$ has full rank $3$ but singular $2\times 2$ prefix.
- **§III ($\mathcal{O}_{\mathbf{P}^1}(n-1)$ multiplication flattening $e=\dim W-(2n-1)=0$):** Re-checked the two-form shift proof $F^{-1}G=(I-S)^{-1}$ line-by-line (zero characteristic restriction; no division by $2$). Independently verified $e=0$ for genuine jets and $e>0$ for flag-preserving deformations over $\mathbb{Q},\mathbb{F}_2,\mathbb{F}_3$ ($n=3,4,5$), reproduced $\mathbb{F}_3$ $n=3$ dims `[5,6,6]` and $\mathbb{F}_3[t]/t^4$ `0/16` scalar extensions, and exhausted all normalized $\mathbb{F}_2$ $n=3$ triples (`64` with $e=0$, `0` non-progression exceptions).
- **Clarification for formalization:** When using a scalar third ring $B_3=k$, $e=0$ certifies jets at $(0,\infty)$ plus third-point scalar evaluation; full 3-point jets require $J_3$ surjective (so $c_1/c_0-1$ is a uniformizer).

## 3. Replay Receipt

`CUDA_VISIBLE_DEVICES="" python3 -I -B neon_audit_degregorio.py` -> `NEON_INDEPENDENT_AUDIT=ALL_PASS` (`rc=0`).
