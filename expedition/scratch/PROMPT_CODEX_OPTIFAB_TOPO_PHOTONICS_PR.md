Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `aska-physical/optifab` formalizing exact topological photonics transfer-matrix unimodularity ($\det M = 1$), trace-map band gaps ($|\operatorname{tr} M| > 2$), chiral symmetry ($\{\Gamma, H\} = 0$), and normalizable SSH edge zero-mode decay ($|t_1| < |t_2|$)!

Study path: `studies/topological-photonics-transfer-gap`
Target repo: `aska-physical/optifab`
Branch name: `feat/topological-photonics-transfer-gap-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/optifab_topo_photonics`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5/verify_p653_p654.py` (`165/165` exact checks, `CERT_SHA256=85ef52ca4b53d43e194ee608c35050bbdd76beee502618f4e7cd1d0d772e8330`).
2. `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5/P653_P654_CERT.json` (`p653_optifab` section).
3. Existing repo layout, `lakefile.toml`/`lakefile.lean`, `studies/`, and `.github/workflows/` inside `aska-physical/optifab` (inspect FIRST — match the repo's conventions cleanly!).

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Unimodular Photonic Transfer Matrix ($\det M = 1$) & Trace-Map Band Gap:**
   - Formalize $2\times 2$ photonic cell transfer matrices over exact integers / rationals (scaling cleared to exact $\mathbb{Z}$ where clean for zero-axiom speed!) and prove:
     - **Unimodularity:** $\det M_{\text{cell}} = 1$, and products of unimodular matrices remain unimodular ($\det(A B) = \det A \cdot \det B = 1$).
     - **Characteristic Discriminant & Band-Gap Dichotomy:** For $\det M = 1$, the characteristic polynomial $\lambda^2 - \tau \lambda + 1$ has discriminant $\Delta = \tau^2 - 4$:
       - $|\tau| > 2 \iff \Delta > 0$ (photonic band gap / hyperbolic evanescent regime; e.g., certified witness $\tau = 3 \implies \Delta = 5 > 0$).
       - $|\tau| = 2 \iff \Delta = 0$ (band-edge topological boundary; e.g., $t_1 = t_2 = 1 \implies \tau = 2$, bulk gap $= 0$).
       - $|\tau| < 2 \iff \Delta < 0$ (passband / elliptic propagating regime; e.g., certified witness $\tau = 3/2 \implies \Delta = -7/4 < 0$).
     - **Cayley–Hamilton / Chebyshev Trace Recurrence:** Prove $M^2 = \tau M - I$, and exact trace-map recurrence $\tau_{n+1} = \tau \tau_n - \tau_{n-1}$ with conserved Fricke / Kohmoto–Kadanoff–Tang invariant!
2. **Chiral Symmetry & SSH Topological Edge Zero-Mode Dichotomy:**
   - Formalize the bipartite SSH Hamiltonian $H(t_1, t_2)$ and chiral involution $\Gamma = \operatorname{diag}(+1, -1, +1, -1, \dots)$ over exact $\mathbb{Z}/\mathbb{Q}$:
     - Prove exact anticommutation $\Gamma H + H \Gamma = 0$ and $\Gamma^2 = I$.
     - Prove that the exact zero-energy recursion $t_1 \psi_{A,n} + t_2 \psi_{A,n+1} = 0$ with $\psi_{B,n} = 0$ yields the geometric edge-mode ratio $\rho = -t_1 / t_2$, with $\psi_{A,n} = (-t_1/t_2)^n \psi_{A,0}$.
     - Prove the exact topological phase dichotomy:
       - **Topological phase ($0 < t_1 < t_2$, witness $t_1 = 1, t_2 = 2$):** $|\rho| = 1/2 < 1$, bulk gap $2|t_2 - t_1| = 2 > 0$, exact geometric partial-sum norm $\sum_{n=0}^{N-1} \rho^{2n} = \frac{1 - \rho^{2N}}{1 - \rho^2} < \frac{1}{1 - \rho^2} = \frac{4}{3}$ (strictly bounded, normalizable edge zero mode!).
       - **Phase boundary ($t_1 = t_2 = 1$):** $\rho = -1$, bulk gap $= 0$, non-decaying norm $\sum_{n=0}^{N-1} 1 = N$.
       - **Trivial phase ($t_1 > t_2 > 0$, witness $t_1 = 2, t_2 = 1$):** $|\rho| = 2 > 1$, bulk gap $2|t_2 - t_1| = 2 > 0$, exponentially divergent edge amplitude $|\psi_{A,n}| = 2^n \ge 1 + n$ (no normalizable edge zero mode!).
   - Prove the exact **bulk-boundary / winding discriminant identity** $d_x(k)^2 + d_y(k)^2 = t_1^2 + t_2^2 + 2 t_1 t_2 \cos k \ge (t_2 - t_1)^2$, attaining $0$ iff $t_1 = t_2$ and $\cos k = -1$!
3. **Standalone Exact Python Verifier (`verify_topological_photonics_transfer_gap.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `TOPOLOGICAL_PHOTONICS_TRANSFER_GAP_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
4. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/topological-photonics-transfer-gap` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/topological-photonics-transfer-gap-lean`, push (`git push -q -u origin feat/topological-photonics-transfer-gap-lean`), open PR on `aska-physical/optifab` using `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/optifab_topo_photonics_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
