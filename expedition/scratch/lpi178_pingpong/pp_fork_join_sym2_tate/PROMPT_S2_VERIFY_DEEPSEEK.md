# Multi-Architecture Ping-Pong — Stage `S2_VERIFY_DEEPSEEK` (Independent Verifier, 3x R4 Auditor & Clean math0 PR Stager)

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge`
- Target branch: `feat/sym2-spectral-defect-and-tate-dim3-bridge`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S2_VERIFY_DEEPSEEK.md`!

## Visible Prior Stage Outputs
- Stage `S0_FORK_MISTRAL` (vibe/mistral-5-0-flash [Blinded Fork A: Spectral-Defect Asymmetry & Exact Sym^2 E Moment Tomography]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S0_FORK_MISTRAL.md`
- Stage `S0_FORK_ASTRA` (codex/gpt-6.3-astra [Blinded Fork B: Hodge-Primitive NS(E x E) Master-Key Transfer & Obstruction]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S0_FORK_ASTRA.md`
- Stage `S1_JOIN_OPUS` (claude/claude-opus-5-5 [Fork-Join Synthesizer & Pure-Init Lean 4.36.0 Prover]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S1_JOIN_OPUS.md`

## Problem Specification
# Blinded Fork-Join Frontier Strike — Candidate B: $\mathrm{Sym}^2 E$ ($\mathrm{GL}_3$) & Tate $\dim = 3$ via the Master-Key Spectral Defect

## Context & Problem Statement
From our HARD layer-peeling of `openai/math` PR #10 (`da599f2c`, Weak BSD for rank-1 / abelian varieties) and our kernel-verified Lean 4.36.0 formalizations in:
- `Foundation-0/math0#275` (Universal Curvature-Rigidity Bridge: CAT(0) filtration-Gram cone + 2nd-moment spectral defect)
- `Foundation-0/math0#279` (`scratch/pr_stage` already merged/PR'd; exact source & receipts at `scratch/portals/openai_math_pr10/astra_hard_peel/HARD_PEEL_1K_REPORT.md` and `scratch/portals/openai_math_pr10/opus_manuscript_peel/MANUSCRIPT_386_HARD_PEEL.md`)
- `scratch/lpi186_holospheric_recursion/REPORT_HOLOSPHERIC_RECURSION_DEC20.md` (Candidate B, ranked #3, score 224)

The bare Master Key extracted from PR #10 consists of:
1. **Square-completion + $k^2$-scaling torsion-free injectivity** (for positive-definite symmetric forms on a lattice / free module, killing $k$-torsion by exact integral scaling without dividing by primes).
2. **Sharp 2nd-moment spectral defect inequality:** for an orthogonal decomposition / $d$-dimensional spectral operator with a $k$-dimensional defect subspace and uniform off-diagonal/concentration cap $c$, the variance/defect bound is $\frac{2kc^2(d+2)}{d-k+2}$ (proved sharp in `math0#279`).
3. **Quadratic-form squeeze** $g \le q = g + \Delta \le c$ on filtration-Gram / Néron–Tate height cones.

## Core Scientific Question (Law 2 Steelman + Law 3 Adversarial Falsification)
Can this Master Key transfer cleanly from **degree-2 $\mathrm{GL}_2$ ($L(E, s)$, rank/Néron–Tate height on $E$)** to **degree-3 self-dual $\mathrm{GL}_3$ ($\mathrm{Sym}^2 E$, $a_p(\mathrm{Sym}^2 E) = a_p(E)^2 - p$ for $p \nmid N$)** and the **Tate conjecture / Néron–Severi lattice on $E \times E$ ($\dim = 3$ for non-CM, $\dim = 4$ for CM)** — OR does degree-3 self-duality / Sato–Tate moment structure create a **sharp, exact minimal obstruction**?

Specifically investigate ALL three linked fronts:
1. **Exact Symmetric-Square Trace & Moment Identities:**
   - Using exact integer/rational arithmetic (`int`, `fractions.Fraction`, ZERO floating-point claims), analyze the symmetric-square Frobenius traces $b_p = a_p(E)^2 - p$ (normalized $x_p = b_p / p \in [-1, 3]$ with Sato–Tate moments $\mathbb{E}[x_p] = 0$, $\mathbb{E}[x_p^2] = 1$, $\mathbb{E}[x_p^3] = 1$, $\mathbb{E}[x_p^4] = 3$ for non-CM vs CM where $x_p \in \{-1\}$ half the time and $4\cos^2\theta - 1$ half the time with $\mathbb{E}[x_p^2] = 2$, $\mathbb{E}[x_p^3] = 2$, $\mathbb{E}[x_p^4] = 7$!).
   - Compare the 2nd-moment spectral defect bound $\frac{2kc^2(d+2)}{d-k+2}$ (which sees only $m_2$, blind to $m_3 \neq 0$ asymmetry!) against the **signed / skewed 3rd-moment & 4th-moment structure** of $\mathrm{Sym}^2 E$ (since $x_p \in [-1, 3]$ is asymmetric around $0$, unlike $a_p/\sqrt{p} \in [-2, 2]$!).
2. **Néron–Severi & Tate $\dim = 3$ Quadratic-Form / Hodge-Index Bridge on $E_1 \times E_2$:**
   - On $S = E \times E$, the algebraic Néron–Severi group $\mathrm{NS}(E \times E)$ has signature $(1, \rho - 1)$ with $\rho = 3$ (non-CM: basis $F_1 = \{0\}\times E$, $F_2 = E\times\{0\}$, $\Delta$ diagonal, intersection Gram matrix $\begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}$ of determinant $+2$ and eigenvalues $\{2, -1, -1\}$!) and $\rho = 4$ (CM by $\mathbb{Z}[\omega]$ with $\omega^2 - t\omega + n = 0$, determinant $-D = t^2 - 4n < 0$, signature $(1,3)$!).
   - Notice: unlike the positive-definite Néron–Tate height pairing on $E(\mathbb{Q})$, the intersection pairing on $\mathrm{NS}(E \times E)$ is **Lorentzian / hyperbolic** (signature $(1, \rho-1)$, Hodge Index Theorem)! Can the square-completion + $k^2$-scaling torsion-free injectivity key transfer to the **Hodge-primitive orthogonal complement** $H^\perp \subset \mathrm{NS}(E \times E)$ (which IS negative-definite, so $-Q|_{H^\perp}$ IS positive-definite!!), AND what is the exact discriminant / sharp defect constant on $H^\perp$ for non-CM ($\rho=3$, $H = F_1 + F_2$ or $F_1 + F_2 + \Delta$) vs CM ($\rho=4$)?
   - Prove the exact **isogeny / endomorphism rank-gap criterion**: how a nonzero endomorphism $\phi \in \mathrm{End}(E)$ of degree $d$ and trace $t$ embeds as a cycle $\Gamma_\phi$ in $\mathrm{NS}(E \times E)$ whose Hodge-primitive projection has exact rational norm proportional to the CM discriminant $\Delta_\phi = 4d - t^2 > 0$ (strictly positive $\iff \phi \notin \mathbb{Z}$, exact Cayley–Hamilton / Cauchy–Schwarz equality on $E \times E$)!
3. **Exact Empirical Verification on Explicit Elliptic Curves:**
   - Compute exact point counts $a_p(E)$ and $b_p = a_p^2 - p$ for primes $p \le 500$ (or $1000$) on canonical non-CM curves (`11a1`, `14a1`, `37a1`, `389a1`) AND CM curves (`27a1` $y^2=x^3-432$ CM by $\mathbb{Z}[\zeta_3]$, `32a1` $y^2=x^3-x$ CM by $\mathbb{Z}[i]$, `49a1` CM by $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$).
   - Verify exact moment separation ($m_2 = 1$ vs $2$, $m_3 = 1$ vs $2$, $m_4 = 3$ vs $7$), exact Weil-bound asymmetry $b_p \in [-p, 3p]$, and exact discriminant / primitive-projection norm identities!

## Target Deliverable (Pure-`Init` Lean 4.36.0 + Exact Python Verifier)
- Clean, self-contained Pure-`Init` Lean 4.36.0 package (`0` Mathlib, `0` `sorry`, `0` custom axioms, `lake build` + `leanchecker -v` + `leanchecker --fresh` PASS) staged in `scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge/` on branch `feat/sym2-spectral-defect-and-tate-dim3-bridge`.
- Independent exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier passing `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) with byte-identical SHA-256.
- Strict PR hygiene: ZERO internal IDs (`LPI-*`, `pp*`, `EXP-*`, `SOP-*`), ZERO model/CLI/vendor names, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.


## Stage `S2_VERIFY_DEEPSEEK` Instructions (Independent Verifier, 3x R4 Auditor & Clean math0 PR Stager)
1) Independently verify ALL Lean files produced by S1_JOIN_OPUS: run `lake clean && lake build` (`-DwarningAsError=true`), verify 0 sorry / 0 custom axioms via `#print axioms`, and run `leanchecker -v` + `leanchecker --fresh` on every root module. 2) Write/run a zero-shared-code exact-Z/Q Python verifier `verify_sym2_tate.py` covering ALL algebraic identities + exact prime point-counts p <= 500 for non-CM (11a1, 14a1, 37a1, 389a1) and CM (27a1, 32a1, 49a1) curves, passing 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts) with byte-identical SHA-256. 3) Clone Foundation-0/math0 (`git clone --depth 1 https://github.com/Foundation-0/math0.git [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge/repo`), create branch `feat/sym2-spectral-defect-and-tate-dim3-bridge`, copy the clean Pure-Init Lean package (excluding `.lake/` and `.olean`), `verify_sym2_tate.py`, and a crisp `README.md` into a clean directory `sym2_spectral_defect_tate_dim3/`. 4) Audit ZERO internal IDs (no LPI/EXP/SOP/pp/S0/S1), ZERO model/CLI/vendor names, ZERO `/home/` paths, ZERO `Co-Authored-By`, ZERO `.lake`/`.olean`. Commit with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (do NOT push yet — leave committed cleanly on branch `feat/sym2-spectral-defect-and-tate-dim3-bridge`!). Report exact commit SHA, theorem count, axiom breakdown, leanchecker RC, and 3x R4 SHA-256 in STAGE_S2_VERIFY_DEEPSEEK.md.

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
