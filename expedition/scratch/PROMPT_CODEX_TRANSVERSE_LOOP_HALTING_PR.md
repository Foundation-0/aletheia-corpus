Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Moissanite-Labs/transverse-interp` under `studies/loop-halting-cesaro-operators/`.

### Ground-Truth Source Files (Read First!)
Read our verified clean-room probe, summary, and receipt at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal682_loop_halting_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal682_loop_halting/LOOP_HALTING_SUMMARY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal682_loop_halting/` (inspect the Python verifier script inside)
(Note: clean-room exact algebraic operator analysis of contractive recurrence, halting obstructions, intermediate-loop KV preservation, and period-3 Cesaro limit-cycle annihilation; ZERO third-party code copied!)

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Moissanite-Labs/transverse-interp.git` into `$HOME/.cache/aletheia-work/transverse_loop_halting_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/loop-halting-cesaro-operators` from `main`.
4. Inspect existing `studies/` in `Moissanite-Labs/transverse-interp` to match `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`, and directory conventions.
5. ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 68*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere.

### Required Formalization Scope (Pure-Init `v4.36.0`, `0` Mathlib, `[]` Axioms!)
Organize under `studies/loop-halting-cesaro-operators/LoopHaltingCesaro/`:
1. **Contractive Trajectory & Exact Amplification Identity (`Contraction.lean`):**
   - Over exact `Int` / rational-scaled arithmetic (`RatPair` or cleared-denominator `Int` so `0` Mathlib is needed!), formalize scalar and vector linear contractive iteration $h_{t+1} - h^* = \rho (h_t - h^*)$ with $0 < \rho < 1$:
     - Exact closed form $h_t - h^* = \rho^t (h_0 - h^*)$.
     - Exact step difference $h_{t+1} - h_t = -(1 - \rho)(h_t - h^*)$, proving the **exact amplification law**:
       $(1 - \rho)(h_t - h^*) = -(h_{t+1} - h_t)$, i.e., small step change $\delta_t$ hides a $\frac{1}{1-\rho}\times$ residual distance to the fixed point!
     - Exact finite-horizon progress bound and doubling-loop gain.
2. **False-Halt & Wrong-Attractor Obstruction Theorems (`Obstructions.lean`):**
   - Formally prove concrete exact witnesses (`[]` axioms!) showing:
     - **False-Halt Obstruction:** For contraction rates $\rho \in \{1/2, 9/10, 19/20, 49/50, 99/100\}$, a relative step-change threshold $\delta_t < 1/20$ (`5%`) triggers halting while the argmax/sign prediction is WRONG, whereas running $2t$ steps crosses the decision boundary and recovers the CORRECT prediction!
     - **Wrong-Attractor Obstruction:** Even as $\delta_t \to 0$ identically (exact convergence $h_t \to h_{\text{wrong}}^*$), contraction provides ZERO guarantee that $h^*$ lies in the correct decision half-space (explicit exact family with arbitrarily small $\delta_t$ and `0%` accuracy).
3. **Period-3 Limit-Cycle Companion Operator & Exact Cesaro Annihilation (`CesaroPeriod3.lean`):**
   - Formalize the exact 2x2 integer companion matrix $R = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ and affine period-3 recurrence $h_{t+1} = h^* + R (h_t - h^*)$:
     - Prove $R^2 = \begin{pmatrix} -1 & 1 \\ -1 & 0 \end{pmatrix}$, **$R^3 = I_2$** (exact period 3), and **$I_2 + R + R^2 = 0$**!
     - Prove the **Exact 3-Loop Cesaro Annihilation Theorem**: for EVERY starting state $h_0$, EVERY fixed point $h^*$, and EVERY loop index $t \in \mathbb{N}$,
       $h_t + h_{t+1} + h_{t+2} = 3 h^*$!
     - Prove exact non-vanishing step-size obstruction on the cycle: if $h_0 \ne h^*$, then $h_{t+1} - h_t \ne 0$ for all $t$ (naive step-contraction halting NEVER fires on a non-trivial period-3 cycle, while 3-loop Cesaro averaging recovers $h^*$ identically in 3 steps!).
     - Generalize to the exact $2\times 2$ cyclic-orbit determinant / trace invariants ($\det R = 1, \mathrm{tr}\, R = -1$, quadratic form $q(x, y) = x^2 - xy + y^2$ invariant under $R$: $q(R v) = q(v)$!).
4. **Intermediate-Loop KV Preservation Operator (`IntermediateKV.lean`):**
   - Formalize the exact linear-projection decomposition separating current-token readout from late-loop future-token drift (matching `LOOP_HALTING_SUMMARY.md`), proving why freezing KV at an intermediate loop strictly dominates final-loop drift when late loops rotate into orthogonal future-token subspaces!
5. **`Audit.lean`:** `#print axioms` check verifying `[]` for every theorem.

### Required Python Exact Verifier & Verification Gates
1. Include a standalone exact-$\mathbb{Z}/\mathbb{Q}$ verifier `studies/loop-halting-cesaro-operators/verify_loop_halting_cesaro.py` (0 bare `assert`s, `fractions.Fraction`/`int`, deterministic JSON cert) reproducing all `2,222` checks cleanly.
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — bit-exact SHA-256 match, `0` failures.
3. Build and check Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/transverse_loop_halting_lean/studies/loop-halting-cesaro-operators" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/transverse_loop_halting_lean/studies/loop-halting-cesaro-operators" && lake env "$HOME/.local/bin/leanchecker" --fresh LoopHaltingCesaro'`
   - Confirm `0` warnings, `0` `sorry`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`.
4. Generate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`) and run `$HOME/.local/bin/aletheia audit-check` (`PASS`).
5. Push branch `studies/loop-halting-cesaro-operators` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'` in clean, direct technical prose (British/natural register, zero hype, zero internal IDs, zero AI mentions).
6. Immediately remove `$HOME/.cache/aletheia-work/transverse_loop_halting_lean` post-PR.
7. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_loop_halting_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
