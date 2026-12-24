# Wave 3H · `aska-physical/fibral-rigidity` Exact Prestress-Stability & Second-Order Rigidity Certificate Engine

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3h-fibral-rigidity` (clone `https://github.com/aska-physical/fibral-rigidity.git` locally; create clean local branch `feat/prestress-second-order-cert`; NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep RAM < 300 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Step 0 — Full-Branch & Open-Issue Excavation (`SOP-9`, Anti-Duplication)
1. Clone `aska-physical/fibral-rigidity` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3h-fibral-rigidity` (`git clone --no-single-branch` or fetch all remote branches).
2. Inspect `main`, ALL non-`main` branches (`example/length-box-corners`, `feat/continuum-cfrp-rigidity`, `fix/verify-nan-zoneb-hardening`, `studies/prestress-checkerboard-localization-audit`), AND open issues (`#4`, `#6`) + open PR `#5` via `gh issue view` / `gh pr view` (read-only!).
3. Ensure your contribution **builds cleanly on `main` without duplicating PR #5 or any existing branch**, directly targeting the deepest open mathematical/engineering gap in issues `#4`/`#6` or prestress-stability / second-order rigidity / checkerboard localization!

## Scientific & Mathematical Mission
Build a publication-grade, exact-rational (`fractions.Fraction` / `int`) + standalone GCC C11 (`-O3 -Wall -Wextra -Werror` + ASan/UBSan verified) **Exact Prestress-Stability, Second-Order Rigidity & Checkerboard-Localization Certificate Engine** integrated cleanly into `fibral-rigidity`:

1. **Exact First-Order & Equilibrium Core ($\mathbb{Q}$-exact, zero floating-point drift):**
   - Exact rigidity matrix $R(p)$ (both 2D and 3D bar-joint frameworks) with rational exact RREF nullspace basis for infinitesimal flexes $\ker R(p)$ (mod rigid motions, computing exact mechanism dimension $m = \dim \ker R(p) - \binom{d+1}{2}$ for affinely spanning configs) and self-stresses $\ker R(p)^\top$.
2. **Exact Connelly–Whiteley Prestress-Stability & Energy-Hessian Certification:**
   - Given equilibrium stress $\omega \in \ker R(p)^\top$ (exact `Fraction` vector), construct the exact $n \times n$ Connelly stress matrix $\Omega(\omega)$ ($\Omega_{ij} = -\omega_{ij}$, $\Omega_{ii} = \sum_{j \sim i} \omega_{ij}$) and the reduced quadratic form $Q_\omega(v) = v^\top (\Omega(\omega) \otimes I_d) v$ restricted to the non-trivial infinitesimal mechanism subspace $M = \ker R(p) / \mathcal{T}(p)$.
   - Certify **exact positive definiteness** of $Q_\omega|_M$ via exact fraction-free / rational $LDL^\top$ inertia certification (Sylvester's law of inertia: all pivots $d_k > 0 \implies$ **certified prestress-stable & hence globally/locally second-order rigid**!), AND produce an explicit **exact second-order flex / softening-mode witness** $(v, a)$ when $Q_\omega|_M$ has a non-positive pivot ($d_k \le 0$)!
   - Implement exact **checkerboard-localization / periodic-cell zero-mode obstruction** certification for cellular / fibral lattice frameworks (directly resolving the localization mechanism in fibral lattices, quantifying exact prestress threshold $\omega_{\mathrm{crit}}$ that stabilizes or fails to stabilize checkerboard buckling modes, with certified exact minimal counterexamples!).
3. **Zero-Shared-Code Independent C11 Exact-Integer Verifier (`c/stress_cert_verify.c`):**
   - Independent C11 verifier using exact 128-bit (`__int128`) / multi-word exact rational arithmetic (zero shared Python code!) that independently replays equilibrium $R(p)^\top \omega = 0$, stress matrix assembly $\Omega(\omega)$, mechanism orthogonality $R(p) M = 0$, and exact $LDL^\top$ Sylvester inertia certificates from exported JSON/text certificates.
   - Compile clean with both `-O3 -Wall -Wextra -Werror` and `-fsanitize=address,undefined`!
4. **Law-5 Cross-Repo Operator Bridge (`docs/RIGID_REALIZATIONS_BRIDGE.md`):**
   - Document the exact bare-form operator map (NO vocabulary smuggling!) between `fibral-rigidity`'s exact stress-matrix inertia $\operatorname{In}(M^\top (\Omega \otimes I_d) M)$ and the exact Schur/Cayley-Menger distance-realization obstructions in `Foundation-0/rigid-realizations` (inspect `Foundation-0/rigid-realizations` read-only via `gh` only if needed, or state exact Cayley-Menger / Gram cone / stress-matrix duality cleanly with honest Law-4 scope).

## Verification Rigor (Mandatory)
- Zero bare `assert`s in all added Python files (`if not ...: raise ...`).
- `3x` Python parity: byte-identical test/verify stdout under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
- R5 mutation suite: `>= 20` independent mutants (equilibrium violation, wrong stress diagonal, rigid-motion contamination in $M$, sign-flipped pivot, missing edge, perturbed checkerboard mode) — `100%` killed by both Python and independent C11 verifier!
- Clean existing repo tests (verify all existing `main` tests still pass!).
- Zero internal IDs (`Wave 3H`, `Astra`, `SOP-*`, `CS-*`, `EXP-*`, `[REDACTED_SECRET:unix_home_path]`) inside tracked repository files (write clean public engineering code ready for direct PR!).
- Commit cleanly on local branch `feat/prestress-second-order-cert` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3h-fibral-rigidity`, generate `SHA256SUMS` (or verification receipt in scratch), and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3H_FIBRAL_RIGIDITY_DEC11.md` with exact equations, issue-closure analysis, test/mutant counts, C11 benchmarks, commit SHA, and SHA-256s.
