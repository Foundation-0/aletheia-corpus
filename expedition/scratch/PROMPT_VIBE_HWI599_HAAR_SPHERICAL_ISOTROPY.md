Design, build, and execute a self-contained, exact-`ℤ`/`ℚ` (Python stdlib ONLY: `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`, `itertools` — ZERO floats in exact assertions, ZERO third-party packages, ZERO bare `assert`s) Stage-1 scientific discovery & falsification suite in `$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy/` testing **Exact Dyadic Haar Octave $1/f^\alpha$ Critical-Slope Invariants and Exact Spherical $t$-Design / Welch–Sidelnikov Isotropy Bounds**.

### Scientific Objective & Exact-Operator Formulation (Zero Metaphor)
Operationalize two exact mathematical operators behind scale-free spectral balance and spherical directional symmetry:
1. **Exact Dyadic Haar Octave Variance Operator ($V_j$):** For any length-$N = 2^M$ rational signal $x \in \mathbb{Q}^N$, the unnormalized integer/rational Haar detail coefficients at dyadic scale $j \in \{0, \dots, M-1\}$ (block length $2^j$) are $d_{j,k} = \frac{1}{2^j} \sum_{r=0}^{2^j - 1} (x_{2^{j+1}k + r} - x_{2^{j+1}k + 2^j + r})$, with exact octave energy $E_j(x) = \sum_{k=0}^{2^{M-1-j}-1} 2^j d_{j,k}^2 \in \mathbb{Q}_{\ge 0}$ and mean squared detail per coefficient $V_j(x) = \frac{1}{2^{M-1-j}} \sum_k d_{j,k}^2$.
   - **Exact Parseval Identity:** $\|x - \bar{x}\mathbf{1}\|_2^2 = \frac{1}{2} \sum_{j=0}^{M-1} E_j(x)$ identically over $\mathbb{Q}$ (`0/1` residual for EVERY signal!).
   - **Exact $1/f^\alpha$ Octave-Ratio Law (`α = 0` white, `α = 1` pink critical, `α = 2` Brownian):**
     Construct exact deterministic dyadic-orthogonal Haar syntheses $x^{(\alpha)}$ with exact scale energy $E_j = 2^{j(\alpha - 1)}$ (equivalently mean per-coefficient detail variance $V_{j+1}/V_j = 2^{\alpha - 1}$ or exact energy ratio $E_{j+1}/E_j = 2^{\alpha - 1}$ — define clearly and keep 100% algebraically consistent!), proving:
     - **Critical Pink-Noise Invariance ($\alpha = 1$):** Exact octave energy $E_j$ is **strictly scale-invariant** ($E_{j+1} / E_j = 1$ across ALL octaves $j = 0 \dots M-2$!), uniquely dividing UV-dominated white noise ($\alpha = 0 \implies E_{j+1}/E_j = 1/2 < 1$) from IR-dominated Brownian drift ($\alpha = 2 \implies E_{j+1}/E_j = 2 > 1$)!
     - **Exact Dyadic-Shift / Scale-Zoom Invariance:** Coarsening a critical $\alpha = 1$ Haar cascade by 1 dyadic octave (`2×` block averaging) preserves the remaining octave energy profile identically (`0/1` drift), whereas white ($\alpha = 0$) and Brownian ($\alpha = 2$) shift by exact factor $1/2$ and $2$!
2. **Exact Welch–Sidelnikov Spherical $t$-Design Isotropy Operator ($W_{2k}(U)$):**
   - For any $N$ unit vectors $u_1, \dots, u_N \in S^{d-1}$ (`d = 3, 4`), define exact $2k$-th frame potential $W_{2k}(U) = \frac{1}{N^2} \sum_{i=1}^N \sum_{j=1}^N (u_i^\top u_j)^{2k}$ and exact isotropic lower bound $B_{2k}(d) = \frac{(2k-1)!!}{d (d+2) \cdots (d+2k-2)}$ (so $B_2(d) = 1/d$, $B_4(d) = \frac{3}{d(d+2)}$, $B_6(d) = \frac{15}{d(d+2)(d+4)}$).
   - **Exact Universal Tight-Frame / $t$-Design Bound:**
     - Prove exact **Welch-2 excess** $W_2(U) - \frac{1}{d} = \frac{1}{N^2} \|S - \frac{N}{d} I_d\|_F^2 \ge 0$ (`S = ∑ u_i u_iᵀ`), hitting exact `0/1` iff $U$ is an exact tight frame (spherical 2-design)!
     - Verify exact rational spherical designs over $\mathbb{Q}$ (ZERO floats!):
       - In $d = 3$: regular octahedron ($N = 6$, exact 3-design: $W_2 = 1/3$ exact, $W_4 = 1/3 > 1/5$ fails 4-design!), regular cube / scaled $(\pm 1, \pm 1, \pm 1)/\sqrt{3}$ (work in exact rational squared inner products or exact rational $d=4$ 24-cell / `D_4` root system!),
       - In **$d = 4$ (EXACT RATIONAL `24-cell` / $D_4$ root system, $N = 24$ vertices $(\pm 1, \pm 1, 0, 0)$ normalized by $1/2$ in squared norm — EVERY inner product $u_i^\top u_j \in \{-1, -1/2, 0, 1/2, 1\} \subset \mathbb{Q}$!):** Prove in exact $\mathbb{Q}$ that the `24-cell` is an **exact spherical 5-design**:
         - $W_2 = 1/4 = B_2(4)$ (`0/1` excess!),
         - $W_4 = 3/(4 \cdot 6) = 1/8 = B_4(4)$ (`0/1` excess!),
         - AND $W_6 > B_6(4) = 15/(4 \cdot 6 \cdot 8) = 5/64$ (exact nonzero excess proving the `24-cell` is a tight 5-design that strictly fails to be a 6-design — contrasting with the `120`-vertex `600-cell` which reaches an 11-design in $\mathbb{Q}(\sqrt{5})$!).
       - Even better: implement exact **$\mathbb{Q}(\sqrt{5})$ arithmetic** (`QSqrt5(a, b)` for $a + b\sqrt{5}$ with $a, b \in \mathbb{Q}$ — pure Python stdlib, ZERO floats!) and construct ALL **120 unit vertices of the 4D `600-cell`** (8 axis vertices $(\pm 1,0,0,0)$, 16 half-cube vertices $(\pm 1/2, \pm 1/2, \pm 1/2, \pm 1/2)$, and 96 even permutations of $(\pm \varphi/2, \pm 1/2, \pm \varphi^{-1}/2, 0)$!) and prove in **EXACT $\mathbb{Q}(\sqrt{5})$**:
         - All 120 vertices satisfy $\|u_i\|_2^2 = 1$ identically,
         - $W_2 = 1/4 = B_2(4)$ (`0` excess),
         - $W_4 = 1/8 = B_4(4)$ (`0` excess),
         - $W_6 = 5/64 = B_6(4)$ (`0` excess),
         - $W_8 = 7/128 = B_8(4)$ (`0` excess),
         - $W_{10} = 21/512 = B_{10}(4)$ (`0` excess — **exact spherical 11-design verified algebraically in $\mathbb{Q}(\sqrt{5})$!**),
         - AND $W_{12} > B_{12}(4) = 33/1024$ (exact nonzero excess showing 11-design sharpness!).
   - **Matched Anisotropic & Random-Null Controls:** Compare the exact `24-cell` & `600-cell` frame potentials against 15 deterministic seeded non-isotropic rational spherical clouds (stereographic points on $S^3 \cap \mathbb{Q}^4$ with exact $\|u_i\|^2 = 1$): prove `W_{2k}(null) > B_{2k}(4)` on **`15/15` (`100%`)** of matched nulls!
3. **Suite E — Honest Scope & Falsification Boundary (Anti-Overclaim Gate):**
   - Explicitly test and verify two honest boundaries:
     (i) **Haar Smoothness Blindness:** A smooth deterministic ramp/polynomial has steep IR energy decay ($E_{j+1}/E_j \gg 2$) so Haar $\alpha = 1$ criticality is NOT a universal signal-quality optimum (pure smooth linear/quadratic trends beat pink noise on smoothness!).
     (ii) **Task-Anisotropy Boundary:** On an intentionally rank-1 / anisotropic directional readout $y = v^\top u$, an isotropic spherical design (`24-cell` / `600-cell`) wastes $(d-1)/d = 3/4$ of its variance orthogonal to $v$ (exact Rayleigh fraction $1/4$ vs $1$ for an aligned directional basis!), proving isotropy is optimal specifically under unknown/uniform $O(d)$ query distributions, NOT fixed known directions!

### Strict Verification & Hygiene Requirements
1. Write ONLY inside `$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy/`:
   - `verify_hwi599_isotropy.py` (ZERO bare `assert`s! Structured check dicts, exit nonzero on `failures > 0`.)
   - `HWI599_HAAR_SPHERICAL_ISOTROPY_CERT.json` (deterministic `sort_keys=True`, NO timestamps/host paths!)
2. Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm `failures=0` and bit-identical JSON SHA-256 across all 3 runs!
3. Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy"` and confirm `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
4. Write a concise key=value receipt to `$HOME/Projects/expedition/scratch/hwi599_haar_spherical_isotropy_receipt.txt`:
   `TOTAL_CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `HAAR_PARSEVAL_DRIFT=0`, `PINK_OCTAVE_RATIO=1`, `CELL24_EXACT_5DESIGN=PASS`, `CELL600_EXACT_11DESIGN_QSQRT5=PASS`, `CELL600_W12_SHARP_EXCESS=PASS`, `NULL_DOMINANCE=15/15`, `HONEST_BOUNDARIES=PASS`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`.
