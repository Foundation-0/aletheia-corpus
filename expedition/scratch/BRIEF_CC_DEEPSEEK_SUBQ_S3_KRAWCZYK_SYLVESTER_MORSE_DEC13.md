# Cross-Org Braid Strike #3 (`SUBQ-S3` — `commandcode` / `deepseek-v4-pro` — Krawczyk Interior Uniqueness × Exact Sylvester Inertia × Morse Parity)

## Mission (4M-Weave Ranked Strike #3 — Zero Astra Quota, East Asian `deepseek-v4-pro` Peer!)
Build an add-only, exact-$\mathbb{Q}$ + strict C11 + Pure-`Init` Lean 4 PR to `Foundation-0/spectral-inertia` (branch `feat/krawczyk-sylvester-morse-braid`, directory `studies/krawczyk-sylvester-morse-braid/`) uniting three verified bare operators (`O2 × O1 × O9`) surfaced by our 4M-context cross-org weave:
1. **Krawczyk exact rational uniqueness boxes** (certifying a unique critical point $x^* \in B$ with exact interval Jacobian/Hessian $\mathbf{H}(B)$);
2. **Exact-$\mathbb{Q}$ interval Bareiss / Sylvester inertia** (`(n_+, n_0, n_-)` via exact rational principal-minor intervals & LDLᵀ pivot enclosures with **zero** floating-point arithmetic, certifying constant nondegenerate Morse index uniformly over the entire box $B$ so no hidden $\det H = 0$ fold can cross inside $B$!);
3. **Exact Poincaré–Hopf Morse-index parity balance** ($\sum_{x^* \in \Omega} (-1)^{\mathrm{ind}(x^*)} = \chi_{\mathrm{field}}$, e.g. `7` index-1 + `4` index-2 = `−3` for $n=4$ positive-charge Maxwell equilibria!) paired with explicit interior grid-sampling blind spots where discrete grid probes predict the wrong inertia while exact interval Sylvester catches the true sign flip!

## Strict Rules & Hygiene
- **Read-Only Reference Receipts (Strictly RO, `WEIGHTS=0`):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B55_SPECTRAL_SWITCHING_DYADIC_DEC13.md` (dyadic Sylvester inertia)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B63_POINTCHARGES_MAXWELL_N4_GLOBAL_DEC13.md` ($n=4$ Maxwell exact `11` equilibria, `7` index-1 + `4` index-2 = `-3`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SUBQ_SAVANT_4M_CROSSORG_WEAVE_DEC13.md` (Strike #3 specification & kill gate)
- **Target Repo (Add-Only, `0` New Repos):** Shallow-clone `Foundation-0/spectral-inertia` into `/tmp/work_s3_inertia` (`git clone --depth 5 -q https://github.com/Foundation-0/spectral-inertia.git /tmp/work_s3_inertia`). Inspect `main` AND open PRs (`gh pr list --repo Foundation-0/spectral-inertia --state open --json number,headRefName,files`) first to guarantee **zero** path overlap!
- **Low RAM & Zero GPU (`K-06`):** `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`. Pure-`Init` Lean 4 ONLY (`Init.Data.Int.Basic` only, `0` Mathlib, `0` `sorry`, `#print axioms` = `[]`, named `leanchecker --fresh KrawczykSylvesterMorseCert` `RC=0` under `250 MiB` RSS; NEVER call `leanchecker --help`!).
- **C11 & CodeQL Safety:** `-std=c11 -pedantic -Wall -Wextra -Werror` clean under `-O3` and `-O1 -fsanitize=address,undefined`. ALWAYS explicitly cast operands to `(int64_t)` or `(__int128)` BEFORE multiplication so CodeQL emits **zero** widening-multiplication alerts!
- **R4 Parity & `apros` (`SOP-24`):** `0` bare `assert`s in Python; 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical JSON SHA-256 with C11. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and apply Raz's voice (British spelling, concise, grounded, honest scope, zero internal IDs like `SUBQ-S3`/`B55`/`B63`/`SOP-*`/`LPI-*`, zero `[REDACTED_SECRET:unix_home_path]` paths, zero AI/model names).

## 4 Exact Deliverables (Inside `studies/krawczyk-sylvester-morse-braid/`)

1. **Exact-$\mathbb{Q}$ Interval Krawczyk + Interval Sylvester/Bareiss Inertia Engine (`python/verify_krawczyk_morse.py`):**
   - Implement exact rational interval arithmetic (`[lo, hi]` with `fractions.Fraction`) for 2×2 and 3×3 symmetric Hessian enclosures $\mathbf{H}(B)$ over dyadic boxes $B$.
   - Implement exact rational **interval Sylvester leading-minor & signed-pivot inertia classifier**: given $\mathbf{H}(B)$, compute exact interval enclosures for $\Delta_1 = H_{11}$, $\Delta_2 = H_{11} H_{22} - H_{12}^2$, $\Delta_3 = \det H$ (and permutation-pivoted inertia when $0 \in \Delta_1$ or $0 \in \Delta_2$ via exact Sylvester law of inertia $P^\top H P$!), certifying that **every matrix $M \in \mathbf{H}(B)$ shares the exact same nondegenerate inertia $(n_+, 0, n_-)$** (`det M != 0` uniformly across $B$)!
   - **Exact Grid-Blind-Spot & Fold-Crossing Falsifier (Kill Gate):**
     1. Construct explicit rational 3D harmonic/electrostatic and polynomial potential families where a uniform grid probe (`>= 1,000` sample points!) sees positive-definite / single-inertia Hessians everywhere on the grid, yet an interior rational point inside a sub-box exhibits a **negative leading minor / flipped Morse index** (`grid_pred != certified_inertia`) — proving why interval Sylvester certification catches hidden opposite-parity equilibria that grid sampling misses!
     2. Certify exact **Poincaré–Hopf index-parity accounting** on multi-equilibrium harmonic/electrostatic benchmark families (including an exact harmonic `tr H = 0` 3D witness family with `7` index-1 + `4` index-2 = `-3`, plus an explicit fold-creation pair `(+1) + (-1) = 0` verifying topological invariance of the index sum across saddle-node bifurcations!).
     3. Construct a concrete **`binary64` near-degenerate Sylvester cancellation trap** where floating-point $\det H$ flips sign (misclassifying index-1 as index-2 and breaking Poincaré–Hopf parity from `-3` to `-1`!), while exact rational Bareiss/Sylvester certifies the exact index and parity!
   - **Adversarial Non-Vacuity Suite (`>= 65` mutants):** Overlapping/degenerate box with `0 ∈ Δ₃` masquerading as certified, swapped Morse index breaking `sum (-1)^ind = χ`, non-harmonic `tr H != 0` disguised as harmonic, bad Krawczyk contraction factor `‖I - Y H‖ >= 1`, `binary64`-poisoned determinant — `100%` rejected (`0` false accepts!).

2. **Strict C11 High-Throughput Exact Verifier (`src/krawczyk_sylvester_morse.c`):**
   - Strict `-std=c11 -pedantic -Wall -Wextra -Werror` (`-O3` and `-O1 -fsanitize=address,undefined`), zero widening-multiplication CodeQL hazards, exact `__int128` interval Sylvester inertia + Krawczyk contraction norm (`‖I - Y H‖_∞ < 1`) + harmonic trace + Poincaré–Hopf parity verifier (`>= 20M` checks/s, bit-exact with 3-mode Python!).

3. **Pure-`Init` Lean 4 Zero-Axiom Theorems (`lean/KrawczykSylvesterMorseCert.lean`):**
   - Narrow `Init` imports ONLY (`Init.Data.Int.Basic`), `0` Mathlib, `0` `sorry`, `#print axioms` = `[]`, named `leanchecker --fresh KrawczykSylvesterMorseCert` `RC=0` under `250 MiB` RSS!
   - Prove exact algebraic theorems over exact integers:
     - Exact 2×2 & 3×3 Sylvester determinant sign-constancy over interval enclosures (`lo > 0` or `hi < 0` rules out $\det = 0$ uniformly across the box);
     - Exact harmonic trace obstruction ($\operatorname{tr} H = 0$ & $\det H \neq 0 \implies$ neither all-positive nor all-negative eigenvalues: index must be `1` or `2` in 3D, linking directly to Morse parity!);
     - Exact Poincaré–Hopf fold-invariance lemma (adding a saddle-node pair of opposite indices `(1, 2)` leaves `(-1)^1 + (-1)^2 = 0` invariant, and `7*(-1) + 4*(+1) = -3`!);
     - Exact interval Krawczyk contraction monotonicity & exact witness of the grid-sampling blind spot and `binary64` parity flip!

## Delivery
Push `feat/krawczyk-sylvester-morse-braid` to `Foundation-0/spectral-inertia`, open a clean PR (do NOT merge; run `gh pr checks` once after ~15s), clean `/tmp/work_s3_inertia`, and write a compact `<= 30`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CC_DEEPSEEK_SUBQ_S3_KRAWCZYK_MORSE_DEC13.md` with PR URL, HEAD SHA, exact grid-blind-spot & `binary64` parity-flip witnesses, Lean theorem count + axioms + peak RSS, C11 throughput + ASan/UBSan status, mutant kill count, and verification JSON SHA-256.
