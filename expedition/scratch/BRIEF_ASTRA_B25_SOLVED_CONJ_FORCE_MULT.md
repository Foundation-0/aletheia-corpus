VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: Strict C11 + exact-Q cone-bilinear certifier & odd 1-Lipschitz non-simplex sphere-cover optimizer in Foundation-0/incentre-lattices pushing Kalai's open asymptotic sphere-covering constant L strictly above 67/130 (m=4..8), paired with a real SmolLM2-135M spherical vector-quantization worst-case vs MSE benchmark.
WHY_FRONTIER_ULTRA: Closing the 4x gap in L in [67/130, pi*e/4] (explicitly left open in 1337isnot1337/solved-conjectures results/simplex-sphere-cover/limit.md) requires discovering new high-dimensional parity/Walsh/D4/E8 cone deformations with exact rational orthogonal-reflection bilinear certificates B(x,y)=x.y+C(x.Ry)>=0 across all generator pairs.
ANTI_ROTE_CONFIRMATION: Zero standalone -certs repos, zero rote Lean theorem factories, and zero textbook re-codification; attacks a genuinely open N1/N2 discrete-geometry constant and benchmarks its zero-LUT antipodal quantization transfer on live SmolLM2-135M tensors.

# Astra 6.3 Ultra Build Brief (B25): Breaking the `67/130` Non-Simplex Sphere-Cover Frontier (`LPI-45` $\times$ `incentre-lattices` $\times$ `SmolLM2-135M`)

## 1. Frontier Motivation & Exact Mathematical Baseline
In the December 12 wave of `1337isnot1337/solved-conjectures` (`main@4480a4d4a`, `LPI-45`), [`results/simplex-sphere-cover/limit.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/portal-solved-conjectures/results/simplex-sphere-cover/limit.md) refutes Kalai's regular-simplex sphere-covering optimality conjecture in every dimension $n \ge 5$ and proves the existence of a common asymptotic diameter-deficit constant $L$ for $(n+1)$-covers of $S^{n-1}$ and $B^n$:
$$u_n = 1 - \frac{L}{n} + o(1/n), \qquad L = \frac{c^2}{2}, \qquad c = \lim_{n\to\infty}\sqrt{n}\,b_n = \sup_{m\ge 1}\sqrt{m}\,a_m, \qquad \frac{67}{130} \le L \le \frac{\pi e}{4}.$$
Here $a_m$ is the supremum of margins $a>0$ for $m$ odd $1$-Lipschitz functions $f_1,\dots,f_m:\mathbb{R}^m\to\mathbb{R}$ with $\max_i |f_i(x)| \ge a\|x\|$ (equivalently, $m$ antipodal pairs of sets $E_i, -E_i$ covering $S^{m-1}$ with $x\cdot y \ge -C$ inside each $E_i$, giving $a_m^2 \ge (1-C)/2$ and $L \ge m(1-C)/4$).
- Upstream (`limit.md` §3) achieved $L \ge 67/130 \approx 0.515385$ (beating regular simplex $1/2$) using a single $m=4$ parity-deformed hypercube $(w_s)_j = s_j(1+\tau\epsilon_s\eta_j)$ at $\tau = 1/8$, $\eta=(1,1,-1,-1)$, certified by bilinear forms $B(x,y) = x\cdot y + C(x\cdot R y) \ge 0$ over full and partial cone generators.
- **Open Frontier Gap:**
  1. Even inside the exact $m=4$ upstream family, $\tau = 1/8$ leaves rational slack (`Case 2` margin `19/1040 > 0`; e.g., $\tau = 129/1000$ already yields $L = 1049923/2033282 \approx 0.516369$).
  2. For even $m \in \{4, 6, 8\}$, parity-deformed cube full-generator pairs have ceiling $L_{\mathrm{pair}}(m,\tau) = \frac{1+(m-1)\tau^2}{2(1+\tau^2)}$ (reaching `0.546` at $m=8,\tau=1/8$ and `0.676` at $m=8,\tau=1/4$ if partial-generator cones are controlled!), and the gap between `67/130 ≈ 0.5154` and $\pi e/4 \approx 2.138$ spans $>4\times$!
  3. Because each certified $m$-block yields a deterministic zero-LUT **$2m$-cell antipodal spherical partition** of $S^{m-1}$ with strictly smaller worst-case diameter than the regular simplex / cross-polytope, it directly bridges `Foundation-0/incentre-lattices` (hypercube reflection geometry) to `Moissanite-Labs/siliquant` (spherical quantization in $d=4,8$, `PRQ` Portal 573, and `openai/math` `O1` `thm:robust-cut-rank`).

## 2. Target Repository & Branch Contract
- **Repo & Worktree:** `Foundation-0/incentre-lattices` (`[REDACTED_SECRET:unix_home_path]/Projects/incentre-sphere-cover`, branch `feat/nonsimplex-sphere-cover-frontier` already cleanly created off `origin/main`).
- **Branch:** `feat/nonsimplex-sphere-cover-frontier` (PR to `Foundation-0/incentre-lattices`; ZERO upstream PRs to `1337isnot1337/solved-conjectures` — keep any certified $L > 67/130$ theorem cleanly packaged for future condensed folding only).
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` ALWAYS; RTX 3080 has hardware fault), offline HF cache via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`), peak RSS `< 1.3 GiB`, natural concise prose with `0` internal tracking IDs (`LPI-*`, `B25`, `SOP-*`, `CS-*`, `P573`) in committed files or PR body.
- **Study Location:** `studies/nonsimplex_sphere_cover/` (strictly self-contained; do not disturb existing HTML site, `formal/`, or unrelated studies).
- **Zero Rote Lean / Zero Weights in Git:** Do NOT write rote Lean files; keep `WEIGHTS=0` (use local Hugging Face cache / synthetic + cached `SmolLM2-135M` tensors without committing any model binary).

## 3. Concrete Technical Deliverables
### Part A — Frontier Open-Problem Solver & Exact-$\mathbb{Q}$ Cone-Bilinear Certifier (`N1/N2`)
1. **Strict C11 Fast Search & Margin Optimizer (`src/sphere_cover_opt.c`):**
   - Compile clean under `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic` AND pass `-fsanitize=address,undefined`!
   - Implement fast vectorized search over:
     - **Family 1 ($m=4$ refined):** exact optimal $\tau$, asymmetric partial-generator weights, and general $O(4)$ cone reflections $R$ on the deformed 4-cube + $D_4$/24-cell antipodal covers.
     - **Family 2 ($m=5,6,7,8$ higher-dim blocks):** parity-deformed cubes, **Walsh–Hadamard / Hamming(8,4) / Reed–Muller coset-shifted 8-cubes**, and multi-level nested orthant decompositions (specifically addressing the partial-generator cross-term bottleneck as $m$ grows from $4 \to 6 \to 8$).
     - **Family 3 (Direct odd 1-Lipschitz margin proxy):** piecewise-linear / max-over-antipodal-hyperplanes odd 1-Lipschitz maps $f_i(x) = \max_k \min_\ell (u_{i,k,\ell}\cdot x)$ with exact branch-and-bound / spherical polytope vertex verification of $\min_{\|x\|=1}\max_i |f_i(x)|$.
2. **Exact-$\mathbb{Q}$ Independent Certificate Replay (`verify_exact_q.py`):**
   - Stdlib-only (`fractions.Fraction`, zero bare `assert`s, identical JSON across `python3 -I -B`, `-I -O -B`, `-I -B -W error`).
   - Independently verifies (WITHOUT trusting C11 floating point):
     - **Exact Cover Proof:** Every orthant / simplicial cone of $\mathbb{R}^m$ is covered by the non-negative conical hull of declared generators with exact rational witnesses.
     - **Exact Bilinear Positivity:** For EVERY pair of cones $(s, r)$ in the same antipodal class $E_i$ and EVERY pair of generators $(x, y)$ (full-full, full-partial, partial-partial), checks an exact rational symmetric orthogonal matrix $R \in O(m,\mathbb{Q})$ ($R^T R = I$ exact in $\mathbb{Q}$!) satisfying $B(x,y) = x\cdot y + C(x\cdot R y) \ge 0$ strictly/non-negatively in $\mathbb{Q}$!
     - **Baseline Reproduction:** First reproduces upstream `67/130` (`m=4, tau=1/8`) identically as a regression anchor, then certifies the new highest exact rational constant $L_{\mathrm{new}} = p/q > 67/130$ (targeting $L_{\mathrm{new}} \ge 0.55+$ if achievable in $m \in \{4..8\}$, or certifying the exact supremum & exact partial-generator obstruction if single-tier deformations hit a sharp wall!).
3. **Finite-$n$ $(n+1)$-Cover Witness Table ($n=5,6,7,8,9,12,16$):**
   - Compute exact guaranteed $(n+1)$-cover diameters $2u_n$ via the block-repetition formula (`limit.md` §2) AND direct small-$n$ deformation, comparing head-to-head against Kalai's regular-simplex diameter $D_n = \sqrt{2 + 2\sqrt{\frac{rs}{(r+1)(s+1)}}}$ and upstream `limit.md`.

### Part B — Zero-LUT Antipodal Sphere-Cover Quantization Benchmark on Real `SmolLM2-135M`
1. **Deterministic Spherical Vector Quantizer (`src/antipodal_quant.c` + `bench_smollm2_sphere.py`):**
   - Convert the certified $m=4$ and $m=8$ odd 1-Lipschitz antipodal covers into fast zero-LUT spherical encoders (`m` antipodal pairs $\to 1 + \log_2 m$ bits/direction + norm scale, plus optional 2-level residual refinement).
   - Extract real weight matrices (`q_proj`, `k_proj`, `v_proj`, `o_proj`, `mlp.down_proj`) and real prompt KV-cache keys/values from `SmolLM2-135M` (CPU-only, peak RSS `< 1.3 GiB`).
   - Benchmark head-to-head at matched bits-per-element against:
     1. Axis-aligned orthant / cross-polytope ($2m$ cells),
     2. Regular simplex ($(m+1)$ cells, matched via block packing),
     3. $D_4$ (24-root shell) / $E_8$ (240-root shell, matched rate) and Gaussian random codebook (`PRQ` Portal 573 baseline),
     4. `openai/math` `O1` (`thm:robust-cut-rank`) bit-width $\times$ rank lower-bound curve!
   - Report BOTH **worst-case spherical diameter / 99.9th-percentile outlier error** AND **mean cosine / MSE / downstream attention-logit KL**!

## 4. Honest Law-4 Kill Gates & Verification Checklist
- **Kill Gate 1 (Math Frontier):** Every claimed improvement $L_{\mathrm{new}} > 67/130$ MUST pass exact-$\mathbb{Q}$ cone-cover + $R^T R=I$ + $B(x,y) \ge 0$ verification across 100% of cone pairs. If single-tier $m=6,8$ cube deformations fail a partial-partial pair, emit the **exact rational counterexample pair** and diagnose the geometric obstruction honestly rather than fudging tolerances!
- **Kill Gate 2 (ML Transfer):** Explicitly distinguish minimax covering diameter (worst-case outlier bound) from average-case spherical MSE. If parity-deformed $2m$-covers beat simplex/cross-polytope on p99.9/worst-case error while losing to $D_4/E_8$ on mean MSE, report that exact Pareto trade-off honestly as `MIXED` / `OBSTRUCTION` where warranted!
- **Engineering Gates:**
  - `cc -std=c11 -Wall -Wextra -Werror -pedantic` + ASan/UBSan PASS (`0` warnings/leaks).
  - `3x` isolated Python replay (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical JSON.
  - Peak RSS `< 1.3 GiB`, `WEIGHTS=0`, Aletheia `--safety-scan` PASS (`0` secrets, host paths, bare asserts, caches).
  - Write compact findings receipt (`<=35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B25_INCENTRE_SPHERE_COVER_DEC12.md` + full technical report (`studies/nonsimplex_sphere_cover/REPORT.md`), open ONE clean PR on `Foundation-0/incentre-lattices`, and wait for green CI (`gh pr checks`).
