# Cross-Org Braid Strike (`SIL-2I-01` — `Foundation-0/hawking#3` 600-Cell `11`-Design × `Moissanite-Labs/siliquant` 4D Quaternionic `2.00 bpw` Codebook)

## Mission (Zero Astra Quota — High-Pareto Cross-Org Braid!)
Build an add-only, exact-$\mathbb{Q}(\sqrt{5})$ + strict C11 + Pure-`Init` Lean 4 PR to `Moissanite-Labs/siliquant` (branch `feat/600cell-2i-spherical-11design-codebook`, directory `studies/600cell-2i-spherical-11design-codebook/`) executing the cross-org convergence between:
- **`2I` (600-cell, 120 unit quaternions on $S^3 \subset \mathbb{H}$):** exact spherical $11$-design on $S^3$ (even zonal moments `1, 1/4, 1/8, 5/64, 7/128, 21/512`, coordinates purely in $\mathbb{Q}(\sqrt{5})$: 8 axis permutations of $(\pm 1,0,0,0)$, 16 half-integers $(\pm\frac{1}{2},\pm\frac{1}{2},\pm\frac{1}{2},\pm\frac{1}{2})$, and 96 even permutations of $(\pm\frac{\phi}{2}, \pm\frac{1}{2}, \pm\frac{\phi^{-1}}{2}, 0)$ where $\phi = \frac{1+\sqrt{5}}{2}$);
- **Hadamard-rotated 4D Spherical Quantization (`SiliQuant`):** Quantizing 4-weight blocks $w \in \mathbb{R}^4$ using either pure `2I` (`120` codewords = `1.727 bpw`) or byte-aligned dual-shell `2I` (`2 × 120 + 16 = 256` states = exact **`2.000 bpw`**!) paired with exact rational Walsh–Hadamard rotation $H_4 = \frac{1}{2}\begin{pmatrix}1&1&1&1\\1&-1&1&-1\\1&1&-1&-1\\1&-1&-1&1\end{pmatrix}$ to isotropize axis-aligned outlier weights onto $S^3$!

## Strict Hygiene & Verification Rules
- **Target Repo (Add-Only, `0` New Repos, `WEIGHTS=0`):** Shallow-clone `Moissanite-Labs/siliquant` into `/tmp/work_2i_siliquant` (`git clone --depth 5 -q https://github.com/Moissanite-Labs/siliquant.git /tmp/work_2i_siliquant`). Inspect `main` AND open PRs (`gh pr list --repo Moissanite-Labs/siliquant --state open --json number,headRefName,files`) first to guarantee **zero** path overlap!
- **Low RAM & Zero GPU (`K-06`):** `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`. Pure-`Init` Lean 4 ONLY (`Init.Data.Int.Basic` only, `0` Mathlib, `0` `sorry`, `#print axioms` = `[]`, named `leanchecker --fresh SixHundredCellCodebookCert` `RC=0` under `250 MiB` RSS; NEVER call `leanchecker --help`!).
- **C11 & CodeQL Safety:** `-std=c11 -pedantic -Wall -Wextra -Werror` clean under `-O3` and `-O1 -fsanitize=address,undefined`. ALWAYS widen integer operands explicitly (e.g. `(int64_t)a * (int64_t)b`) BEFORE multiplication so CodeQL emits **zero** widening-multiplication alerts!
- **R4 Parity:** `0` bare `assert`s in Python; 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical JSON SHA-256 with C11.
- **`apros` Public Writing (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly; British spelling, concise, grounded, honest scope, zero internal IDs (`B62`/`SIL-2I-01`/`VIBE-E1`/`LPI-*`/`SOP-*`), zero `[REDACTED_SECRET:unix_home_path]` paths, zero AI/model names.

## 4 Exact Mathematical & Engineering Deliverables (Inside `studies/600cell-2i-spherical-11design-codebook/`)

1. **Exact-$\mathbb{Q}(\sqrt{5})$ 600-Cell (`2I`) Geometry, Covering Radius, & `11`-Design Quadrature Certifier (`python/verify_600cell_codebook.py`):**
   - Generate all `120` vertices of `2I` in exact integer pairs $(a, b) \leftrightarrow \frac{a + b\sqrt{5}}{4}$ (zero floating point!).
   - Certify exact unit norm ($v \cdot v = 1$), exact pairwise inner-product spectrum $\{1, \pm\frac{\phi}{2}, \pm\frac{1}{2}, \pm\frac{\phi^{-1}}{2}, 0, -1\}$ (counts `1, 12, 20, 12, 30, 12, 20, 12, 1` summing to `120`!), exact spherical **`11`-design** moments ($2k = 0..10$) vs degree-12 miss (`133/4096` vs `132/4096`), and exact **Voronoi covering cosine** (minimum over $S^3$ of $\max_{v \in 2I} u \cdot v = \frac{\phi + 1/\phi}{\dots}$ -> compute exact rational/$\mathbb{Q}(\sqrt{5})$ circumradius of a regular tetrahedral cell of the 600-cell: exact edge length $\phi^{-1}$, exact cell center dot product $\cos \theta_{\mathrm{cov}} = \sqrt{\frac{5 + \sqrt{5}}{8}} \approx 0.9510565$ -> worst-case angular error $\theta_{\mathrm{cov}} \approx 18^\circ$, strictly beating `24`-cell `D_4` (`45°`) and `2O`!).
   - Construct an exact **`binary64` tie-breaking / $\phi$-rounding trap**: show a concrete rational vector on a Voronoi facet bisector between two `2I` vertices where `binary64` $\sqrt{5}$ rounding assigns the wrong nearest codeword (breaking antipodal/group symmetry!), while exact $\mathbb{Q}(\sqrt{5})$ comparison $(a_1 - a_2) + (b_1 - b_2)\sqrt{5} > 0 \iff$ exact integer sign test decides the exact Voronoi cell with zero error!

2. **Falsifiable Matched-Null Quantization Ablation & Hadamard Failure-Mode Cancellation (`Law 3` & `SOP-22b`):**
   - Compare **exact nearest-codeword 4D MSE & cosine distortion** at matched bit-budgets (`<= 2.00 bpw` per block excluding shared scale, using deterministic seeded synthetic blocks, `WEIGHTS=0`) across:
     1. **`2I` 600-cell (`120` pts, `1.727 bpw`)** and **Dual-shell `2I` (`256` states = `2.000 bpw`, optimal exact radial shell ratio!)**;
     2. **`D_4` 24-cell (`24` pts)** & **`2O` (`48` pts)** lower-design spherical groups;
     3. **Uniform 4D scalar `int2` hypercube (`4^4 = 256` states = `2.000 bpw`)**;
     4. **Matched-cardinality random `120`-point $S^3$ Monte Carlo codebook** (10 deterministic seeds).
   - Test across **3 input distributions**: (a) isotropic Gaussian `N(0, I_4)`, (b) anisotropic / correlated `PC-WSC` Hessian-weighted blocks, and (c) **heavy-tailed single-coordinate outlier blocks** (e.g. `(10, 0.1, -0.1, 0.05)`) **WITH vs WITHOUT exact $H_4$ Walsh–Hadamard pre-rotation**!
   - **Honest Kill Gate:** Report exact distortion improvements where `2I` + $H_4$ wins AND report honestly if pure `int2` or scalar clipping wins on unrotated axis-aligned outliers (testing whether $H_4$ rotation cancels the heavy-tail failure mode cleanly!).
   - Adversarial non-vacuity suite (`>= 60` mutants: broken unit norm, duplicate codeword, tampered $\mathbb{Q}(\sqrt{5})$ dot product, wrong Voronoi argmax, broken $H_4$ orthogonality, non-antipodal codebook) -> `100%` rejected (`0` false accepts!).

3. **Strict C11 Exact $\mathbb{Q}(\sqrt{5})$ Quantizer & Codebook Verifier (`src/sixhundred_cell_cert.c`):**
   - Strict `-std=c11 -pedantic -Wall -Wextra -Werror` (`-O3` and `-O1 -fsanitize=address,undefined`), zero widening-multiplication warnings/CodeQL issues, exact integer $\mathbb{Q}(\sqrt{5})$ sign comparison + 600-cell inner-product & Voronoi nearest-neighbor verifier + $H_4$ exact orthogonal check (`>= 20M` checks/s, bit-exact with 3-mode Python!).

4. **Pure-`Init` Lean 4 Zero-Axiom Theorems (`lean/SixHundredCellCodebookCert.lean`):**
   - Narrow `Init` imports ONLY (`Init.Data.Int.Basic`), `0` Mathlib, `0` `sorry`, `#print axioms` = `[]`, named `leanchecker --fresh SixHundredCellCodebookCert` `RC=0` under `250 MiB` RSS!
   - Prove exact algebraic theorems over exact integer $\mathbb{Q}(\sqrt{5})$ pairs `(a, b)`:
     - Exact $\mathbb{Q}(\sqrt{5})$ multiplication, norm, and sign-decision soundness (`a + b√5 > 0` iff exact squared integer inequality holds without floats!);
     - Exact unit-norm & pairwise dot-product quantization of the three `2I` orbits (8-axis, 16-half-integer, 96-golden);
     - Exact Walsh–Hadamard $H_4$ orthogonality ($H_4^\top H_4 = I_4$, preserving exact $\ell_2$ norm $4\|H_4 x\|^2 = 4\|x\|^2$!);
     - Exact covering-cosine domination (`2I` covering $\cos^2 \theta = \frac{5+\sqrt{5}}{8} > \frac{1}{2}$ of `D_4` 24-cell, proved via cleared integer $\mathbb{Q}(\sqrt{5})$ inequality!) & exact Voronoi tie-break witness!

## Delivery
Push `feat/600cell-2i-spherical-11design-codebook` to `Moissanite-Labs/siliquant`, open a clean PR (do NOT merge; run `gh pr checks` once after ~15s), clean `/tmp/work_2i_siliquant`, and write a compact `<= 30`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SIL_2I_600CELL_CODEBOOK_DEC13.md` with PR URL, HEAD SHA, exact ablation table (`2I` vs `int2` vs `D_4` vs random + $H_4$ cancellation), Lean theorem count + axioms + peak RSS, C11 throughput + ASan/UBSan status, mutant kill count, and verification JSON SHA-256.
