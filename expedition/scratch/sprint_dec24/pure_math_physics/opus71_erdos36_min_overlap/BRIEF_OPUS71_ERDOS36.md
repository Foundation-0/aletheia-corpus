# Frontier Pure-Mathematics Brief — `OPUS-71`: Erdős Problem #36 (Minimum Overlap Constant $\mu$) — Exact Structure, 2-Point vs 3-Point Relaxation Wall & Clean-Room Record Strike

## Background & Clean-Room Boundary (STRICT)
Paul Erdős's Minimum Overlap Problem (1955, Erdős Problem #36) asks for the asymptotic constant
$$\mu = \inf_{\substack{f: [0,1] \to [0,1] \\ \int_0^1 f(x)\,dx = 1/2}} \sup_{t \in [-1,1]} \int_{\mathbb{R}} f(x)\bigl(1 - f(x+t)\bigr)\,dx$$
(extending $f = 0$ outside $[0,1]$; equivalently in Haugland 1996 / White 2022 `arXiv:2201.05704`, $M(f) = \sup_{t} \int f(x)(1-f(x+t))\,dx$, or with $g(x) = 1 - f(x)$ on $[-1,1]$ normalized to $\int f = 1$).
Recent computer-assisted records (published/publicly reported benchmarks as of Dec 2026):
- Ethan Patrick White (2022, `arXiv:2201.05704`): $\mu \ge 0.380096...$ via an exact continuous LP/Fourier-moment dual framework.
- Subsequent public computer-assisted refinements (Leeham / AlphaEvolve / Wetch Dec 2026):
  $$0.380627425 < \mu < \frac{10919977028984812147789295189227209}{28672000000000000000000000000000000} \approx 0.3808585738345707361812673$$
  (residual gap $\approx 0.00023115$, using a 14,337-cell step upper witness and a hybrid White-style lower bound).

**STRICT CLEAN-ROOM LICENSE RULE:**
- `justinwetch/erdos-36-minimum-overlap` has **NO OSI license** — **DO NOT clone, download, read code from, or copy ANY witness data or code from `justinwetch/erdos-36-minimum-overlap`**!
- All code, witnesses, proofs, dual certificates, and verifiers you produce MUST be **100% original clean-room mathematics** built strictly from first principles and standard published mathematics (Erdős 1955, Moser 1959, Haugland 1996/2016, Swinnerton-Dyer, White `arXiv:2201.05704`).

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`

## Core Scientific Mission (Why-Peel to Bedrock + Push the Record!)
We want genuine, refereed-grade pure-mathematics progress — NOT a superficial re-implementation! Attack the problem along three tightly coupled axes:

### Axis 1 — Exact Variational & Dual Structure (Why Does the `0.000231` Gap Exist?)
1. Derive from first principles the exact minimax/duality structure of Erdős #36:
   - Exact equivalence between the discrete finite-$n$ problem $M(n)/n$ and the continuous functional $M(f) = \sup_{t \in [-1,1]} \int_{\mathbb{R}} f(x)(1-f(x+t))\,dx$ (Haugland 1996; verify exact normalization conventions carefully — zero factor-of-2 errors!).
   - Exact symmetry reductions (even vs odd-centered $f(1-x) = f(x)$ vs $f(1-x) = 1 - f(x)$ — **PROVE** which symmetries preserve or do NOT preserve the infimum, and check whether the extremizer MUST be symmetric or whether symmetry-breaking is possible!).
   - Exact characterization of White's (2022) lower-bound mechanism (`arXiv:2201.05704`): strip all notation to its exact bare operator! What precise information about $f: [0,1]\to[0,1]$ does White's quadratic/LP dual use?
2. **The 2-Point vs 3-Point Relaxation Test (Direct Cross-Pollination With Our Corpus!):**
   - White's lower bound constrains only 2-point correlations $R(t) = \int f(x)f(x+t)\,dx$ via $L^2$/Fourier positivity + linear box bounds on $f \in [0,1]$ (and partition/interval averages).
   - **Critical Question:** On finite discretizations $N$ (and in the continuous limit), is there a **STRICT GAP** between:
     - (a) the **pure 2-point** (autocorrelation / Fourier-positivity + interval-mass) lower bound,
     - (b) a **3-point** (triple-correlation / Sherali-Adams / Boolean triangle inequality $f_i + f_j + f_k - f_i f_j - f_i f_k - f_j f_k \le 1$, $f_i f_j f_k \ge 0$, or $(1-f_i)(1-f_j)(1-f_k) \ge 0$, or 3-point PSD matrix) lower bound, and
     - (c) the true $[0,1]$-valued minimum overlap $\mu$?!
   - Compute exact small-$N$ and medium-$N$ rational relaxations (`fractions.Fraction` / `int`, or solve via scipy/HiGHS floating-point ONLY as an oracle to discover dual multipliers, then **CERTIFY EVERY LOWER AND UPPER BOUND IN EXACT `fractions.Fraction` / `int` ARITHMETIC** with ZERO floating-point trust in the final proof!).

### Axis 2 — Frontier Record Strike (Beat `0.380627425` From Below AND/OR Beat `0.3808585738345707...` From Above — Clean-Room Exact Rational Certificates!)
Attempt BOTH directions seriously (if either breaks the public record with a 100% self-contained exact rational certificate, that is an extraordinary `N2` breakthrough; if a barrier prevents beating the record within CPU budget, prove the exact mathematical barrier / scaling law honestly under Law 4!):
1. **Lower-Bound Strike (Target: $\mu > 0.380627425$ or Exact Sharpness Theorem of the Dual Family):**
   - Can an exact rational dual certificate combining White's quadratic/LP dual with **3-point / higher-order / adaptive partition / non-uniform test functions** beat `0.380627425`? Or can you compute the exact continuous/asymptotic limit of White's pure 2-point formulation and prove whether `0.380627425` is already near the 2-point ceiling (or where the slack actually lives)?
2. **Upper-Bound Strike (Target: $\mu < 0.3808585738345707361812673$):**
   - Notice that an upper bound ONLY requires ONE explicit finite piecewise-constant function $f: [0,1] \to [0,1] \cap \mathbb{Q}$ with $\int_0^1 f = 1/2$ (even non-uniform breakpoints!) whose piecewise-linear overlap function $(f * (1-f))(t)$ is evaluated **EXACTLY in `fractions.Fraction` / `int` at EVERY breakpoint $t = b_i - a_j$** (since $f * (1-f)$ is continuous and piecewise linear between differences of breakpoints, its global supremum on $[-1, 1]$ is attained EXACTLY at a finite set of rational knots — ZERO analytic assumptions, 100% elementary exact arithmetic!!).
   - **Key Insight:** Uniform grids of size $N$ waste resolution on flat $0/1$ plateaus and smooth regions! What happens if you optimize a **non-uniform adaptive breakpoint** step function (or high-resolution symmetric step function via fast primal-dual / mirror-descent / bundle / subgradient / LP optimization in Python/NumPy on CPU, then rationalize to exact `Fraction` / `int` and certify EVERY knot exactly)?!
   - Test honestly how low a clean-room exact rational upper witness can reach within CPU limits (keep CPU light: `--jobs 4` max, ZERO GPU usage, `CUDA_VISIBLE_DEVICES=""`), and analyze the exact active-shift geometry $S^* = \{t : M_f(t) = \max M_f\}$ and convergence exponent $\mu_N - \mu \sim C N^{-\alpha}$!

### Axis 3 — Exact-Operator Bridge to Our Corpus (Zero Smuggling, Law 5)
Map the exact bare operator (minimax autocorrelation under box constraints $0 \le f \le 1$, $\int f = 1/2$) against our corpus (`Foundation-0/math0` 3-point SDP `math0#527`, `quotient-lp`, `OPUS-70` positivity-vs-integrality wall, `incentre-lattices`): prove exact bridges where operators match, and prove exact obstructions where they differ!

## Mandatory Verification & Reproducibility Gate (R4 + Zero-Float Certificates)
1. Write a clean, publication-grade `MANUSCRIPT.md` with complete, rigorous proofs, exact citations (`arXiv:2201.05704`, Haugland 1996/2016, Erdős 1955, Moser 1959), and honest Law-4 novelty tags (`N0` / `N1_prov` / `N2` only if verified against full literature).
2. Write **zero-float exact-arithmetic verification suite**:
   - `verify_erdos36.py` — **100% exact `int` / `fractions.Fraction`** certification of ALL claimed theorems, exact upper/lower rational witnesses (if any record or clean-room certificate is produced), exact piecewise-linear knot-supremum certification (proving every interval between consecutive knots is linear so checking all knots certifies the global supremum on all of $\mathbb{R}$!), symmetry/counterexample theorems, and 2-point vs 3-point separation witnesses! Zero bare `assert`s, clean `--jobs` CLI exit-2 checks (including Unicode digits like `²`, `٣`, huge ints), zero `/home/` or model/CLI names.
   - `mutate_erdos36.py` — comprehensive mutation suite (`>= 40` meaningful mathematical + guard mutations, **100% killed, 0 survivors, 0 misattributed, 0 exception-only**).
   - `run_r4.py` — `--write` and `--check` (3 modes `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, empty stderr, source gate, writes/checks `R4_RECEIPT.json` and `SHA256SUMS.txt`).
   - Remember: NO embedded 64-hex digests inside `MANUSCRIPT.md` or `OPUS71_ERDOS36_REPORT.md` (digests live ONLY in `SHA256SUMS.txt` and `R4_RECEIPT.json`).
   - Note: You MAY use NumPy/SciPy (from `$HOME/.venvs/aletheia-gpu/bin/python3` if needed, `CUDA_VISIBLE_DEVICES=""`) strictly in a separate *discovery* script to search for candidate witnesses/duals, PROVIDED that `verify_erdos36.py`, `mutate_erdos36.py`, and `run_r4.py` run purely on **stdlib Python 3 (`int` / `fractions.Fraction`, zero floats, zero third-party deps)** so any independent reader can verify the entire theorem & certificate offline with zero external libraries!
3. Write concise executive report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/OPUS71_ERDOS36_REPORT.md` (`<= 70` lines) summarizing every proved theorem, exact rational bounds achieved (honestly comparing vs `0.380627425` and `0.3808585738345707361812673`), novelty tags, `run_r4.py --check` results, and exact open next strikes.
4. Keep host clean: `--jobs 4` max, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`, delete any temporary `/tmp` scratch files before exiting.
