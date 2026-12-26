ALETHEIA-SCOPE: pure-math

# Task: Complete Lean 4 Formalization (Theorems 1–6) of Prime-Mirror Cayley Scattering Backbone + Push Clean PR to `Foundation-0/math0`

## Objective
The user requested: *"please post the work we have on the peer inquiry to github so i can link it, but formalize it in lean first like they asked"*.
Prior work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/` already drafted Lean 4 files (`lean/DazeBackbone/Basic.lean`, `lean/DazeBackbone.lean`, `lean/Audit.lean`), `oracle_verify.py`, `ANALYSIS.md`, and `SOP27_WHY_PEEL.md`, but hit its time limit before finishing verification and packaging.

Your mission is to finish the Lean 4 formalization (extending it to include the Stage 5 antiperiodic-vacuum Cayley identity, exact finite-dimensional constant-phase reflection, and the helicoid $a \to 0^+$ metric limit), certify it with `lake build` + `leanchecker --fresh` (`RC=0`, `0 sorry`, standard axioms only), verify the exact-$\mathbb{Q}$ / Blaschke off-line-zero diagnostic scripts (`3/3` R4 parity), write an `apros`-formatted `README.md`, and open a clean PR on **`Foundation-0/math0`** so the user can share the direct GitHub link immediately.

## Mandatory Hygiene, Privacy & Writing Rules
1. **MANDATORY `apros` (`SOP-24`):** Before writing `README.md` or the GitHub PR description, read BOTH:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
   Write in Ahraz's composed technical voice: tight causal flow, exact mathematical precision, British spelling where natural, honest uncertainty, zero stock intros, zero generic AI-report filler.
2. **STRICT PRIVACY:** Do **NOT** copy or include any private images (`abs.jpg`, `bore.jpg`), any copy of the peer's unpublished PDF, or any verbatim private chat quotes/screenshots. Credit Viktor Arvidsson's November 2026 abstract and plain-language guide (*Digital Arithmetic Zero Encoding* / *Prime Mirrors and the Critical Line*) cleanly as motivation for this independent formalization and structural analysis.
3. **ZERO INTERNAL LEAKS:** ZERO internal IDs (`SOP-*`, `LPI-*`, `P538`, `EXP-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/CLI/vendor names, ZERO `Co-Authored-By`, ZERO `__pycache__` or `.pyc` files.
4. **GIT AUTHOR:** `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push.
5. **HONEST SCIENTIFIC SCOPE:** Explicitly separate:
   - **(A) Unconditionally proved in Lean 4 (`0 sorry`, verified by `leanchecker --fresh`):** the exact algebraic, geometric, and finite-dimensional Cayley-scattering theorems.
   - **(B) Open / unverified claims requiring the full technical manuscript:** trace-class Fredholm continuation at $s = 1$ (where $\zeta(s)/\zeta(s+1)$ has a simple pole of residue $6/\pi^2$, whereas finite-dimensional $D_V(1)$ is holomorphic and nonzero), constant-phase vs. archimedean $\Gamma$-factor reflection, Beurling generalized-prime discrimination, and non-circularity of the outer factor $E(s) = \Delta_{\mathrm{phys}}(s)/b^*(s)$ tested via the Blaschke off-line-zero oracle.

## Step 1 — Inspect & Complete the Lean 4 Project
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/lean/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/SOP27_WHY_PEEL.md` and `ANALYSIS.md`.
2. Ensure the Lean 4 project (`DazeBackbone` / renamed cleanly to `PrimeMirrorCayley` if appropriate inside `Foundation-0/math0`) cleanly proves ALL of the following with `0 sorry` and ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
   - **Theorems 1–4** already drafted in `DazeBackbone/Basic.lean` (check, fix any compilation error, verify zero vacuous hypotheses!).
   - **Theorem 5a (Antiperiodic-Vacuum Cayley Taming Identity):** For any finite-dimensional matrix $V \in M_n(\mathbb{C})$ (or over any ring with invertible $I + Z$) and $Z$ with $I + Z$ invertible,
     $$(I - V Z)(I + Z)^{-1} = I - (V + I) Z (I + Z)^{-1},$$
     and at the antiperiodic vacuum $V = -I$ this reduces identically to $I$.
   - **Theorem 5b (Exact Finite-Dimensional Constant-Phase Determinant Reflection & Off-Critical Nonvanishing):** For any finite-dimensional unitary matrix $V \in U(n)$ ($V^* V = I$) and diagonal matrix $Z(s) = \mathrm{diag}(z_k(s))$ satisfying $\overline{z_k(1 - \bar{s})} = z_k(s)^{-1}$ (proved explicitly for $z_k(s) = p_k^{-(s - 1/2)}$ with $p_k \ge 2$ real positive!), the normalized scattering determinant
     $$D_V(s) := \det\!\big((I - V Z(s))(I + Z(s))^{-1}\big)$$
     satisfies
     $$D_V(1 - \bar{s}) = \det(-V)\,\overline{D_V(s)}, \qquad |\det(-V)| = 1,$$
     and $D_V(s) \ne 0$ whenever $\max_k |z_k(s)| < 1$ (i.e. $\Re s > 1/2$) AND whenever $\min_k |z_k(s)| > 1$ (i.e. $\Re s < 1/2$, by reflection)! (Note: keep the matrix nonvanishing proof crisp via the standard norm/inner-product kernel argument: if $(I - V Z) v = 0$ with $v \ne 0$, then $\|v\|_2 = \|V Z v\|_2 = \|Z v\|_2 < \|v\|_2$, contradiction — super clean in Mathlib with `EuclideanSpace` / finite sums `Finset.sum`!)
   - **Theorem 6 (Helicoid $a \to 0^+$ Warped-Metric Limit):** For $r > 0$ and $a \in \mathbb{R}$, prove the exact algebraic identity
     $$\sqrt{r^2 + a^2} - r = \frac{a^2}{\sqrt{r^2 + a^2} + r}, \qquad 0 \le \sqrt{r^2 + a^2} - r \le \frac{a^2}{2 r},$$
     and the limit $\lim_{a \to 0} \sqrt{r^2 + a^2} = r$, together with the warped helicoid line-element recovery $\sqrt{r^2 + a^2}\,d\theta \to r\,d\theta$ as $a \to 0^+$.
3. Compile with `lake build` and verify EVERY exported theorem in `Audit.lean` via `#print axioms` AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`!). Check Lean toolchain / Mathlib cache so we reuse existing local Mathlib oleans and do NOT download or rebuild Mathlib from scratch (check how `daze_portal/lean/lakefile.toml` is already configured!).

## Step 2 — Exact-$\mathbb{Q}$ Oracle & Blaschke Off-Line-Zero Synthetic Diagnostic
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/oracle_verify.py` and extend/clean it (or add a clean companion `blaschke_diagnostic.py`) so that:
   - Core verification uses **strictly exact integer / `fractions.Fraction` / Gaussian rational $\mathbb{Q}[i]$ arithmetic** (`0` floats in core verification paths, `0` bare `assert`s — use explicit `if not ...: raise RuntimeError(...)`).
   - Verifies Theorems 1–6 over exact rational/Gaussian-rational unitary test matrices (e.g., Cayley-parameterized rational unitary matrices $V = (I - i H)(I + i H)^{-1}$ over $\mathbb{Q}[i]$!) and rational primes/powers, PLUS the exact Blaschke synthetic off-line-zero diagnostic showing that replacing $\zeta$ by a mock function with a planted off-line zero $\rho_0 = \sigma_0 + i t_0$ ($\sigma_0 \ne 1/2$) leaves an outer-factor quotient $E_{\mathrm{mock}}(s)$ analytically indistinguishable on a critical-line or right-half-plane numerical check unless $E(s)$ is bounded/zero-free independently of the target!
   - Includes **>= 25 adversarial negative controls** (non-unitary $V$, wrong sign $V \mapsto +I$, wrong reflection $1 + \bar{s}$, $s=1$ pole-mismatch diagnostic, broken contraction $|z| \ge 1$, planted off-line Blaschke zero, etc.) — all rejected cleanly!
   - Passes **3/3 R4 parity**:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B <script>`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B <script>`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error <script>`
   - Zero `__pycache__` created anywhere (`PYCACHE=0`).

## Step 3 — Push Clean PR to `Foundation-0/math0`
1. Locate or clone `Foundation-0/math0` (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` or `/tmp/math0_daze_pr` — check existing `Foundation-0/math0` directory conventions on `main` first!).
2. Create a clean directory (matching `Foundation-0/math0` top-level conventions, e.g., `prime_mirror_cayley_scattering/` or `proofs/prime_mirror_cayley_scattering/` — inspect `main` first and follow the repo's exact layout!).
3. Place inside:
   - `README.md` (written following `apros`, clearly explaining the 6 Lean-verified theorems, the exact algebraic Cayley-transform unification, the Blaschke off-line-zero diagnostic, the 4 open hurdles for any RH bridge, and full reproduction instructions).
   - `lean/` (`lean-toolchain`, `lakefile.toml`, `PrimeMirrorCayley.lean`, `PrimeMirrorCayley/Basic.lean`, `Audit.lean` — do NOT commit `.lake/` build artifacts!).
   - `scripts/oracle_verify.py` (and `scripts/blaschke_diagnostic.py` if separate) — verified `3/3` R4 parity.
   - `REPORT.md` (self-contained mathematical derivation & exact-operator structural analysis, clean of all internal IDs/host paths/private peer files).
4. Run a strict final hygiene check on the PR diff against `main`:
   - `git diff --cached` grep for `/home/`, `shahid`, `SOP-`, `LPI-`, `P538`, `EXP-`, `Track S`, `CS-`, `AUDIT-`, `claude`, `codex`, `gemini`, `openai`, `anthropic`, `Co-Authored-By`, `sorry`, `axiom `, `__pycache__`, `.lake/` -> **ALL MUST BE 0 HITS!**
   - Re-run `lake build` and `$HOME/.local/bin/leanchecker --fresh` inside the staged repo directory (then remove `.lake/` or ensure `.gitignore` excludes `.lake/` before committing!).
   - Re-run `3/3` R4 parity on the committed Python scripts.
5. Commit cleanly on branch `feat/prime-mirror-cayley-scattering` cut from latest `origin/main` with `Author: Ahraz Arifuddin <shahid@askaconsult.com>`, push non-force to `Foundation-0/math0`, and open a clean `apros`-formatted PR!

## Final Deliverable
Write a compact receipt (<= 35 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_math0_pr_receipt.txt` with:
- `PR_URL=...`
- `BRANCH=feat/prime-mirror-cayley-scattering`
- `COMMIT_SHA=...`
- `FOLDER_PATH=...`
- `LEAN_THEOREMS_COUNT=...`
- `LEAN_THEOREMS_LIST=...`
- `LAKE_BUILD=PASS`
- `LEANCHECKER_FRESH_RC=0`
- `SORRY_COUNT=0`
- `AXIOMS=standard_only`
- `NEGATIVE_CONTROLS=<pass/total>`
- `R4_PARITY=3/3`
- `CORE_FLOATS=0`
- `BARE_ASSERTS=0`
- `HYGIENE_LEAKS=0`
- `PYCACHE=0`
- `CLEANUP_OK=YES`
