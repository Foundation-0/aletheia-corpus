Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Foundation-0/math0` under `studies/erz26-big-descent-composition-bijection/`.

### Ground-Truth Source Files (Read First!)
Read our TWO verified clean-room probes and receipts at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/probe_conj46_proof.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/probe_binomial_proof.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/ERZ26_BINOMIAL_CERT.json`
(Note: clean-room mathematics inspired by `[ERZ26]` open Conjecture 4.6 on big-descent polynomials $B_n(t; 123, 132)$; ZERO third-party code copied!)

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_erz26_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/erz26-big-descent-composition-bijection` from `main`.
4. Inspect an existing Pure-Init study directory in `studies/` (e.g. `studies/bala-morita-depth2-odd-doubling` or another recent `studies/*` dir on `main`) so `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`, and directory layout match repo conventions.
5. Check `git status`, ensure ZERO untracked junk, ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 68*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `B3`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere in files, commit messages, or PR body.

### Required Formalization Scope (Pure-Init `v4.36.0`, `0` Mathlib, `[]` Axioms!)
Organize into clean, modular Pure-Init Lean 4 files under `studies/erz26-big-descent-composition-bijection/Erz26BigDescent/` + root `Erz26BigDescent.lean` + `Main.lean` / `Audit.lean` (`#print axioms` check confirming `[]` for every theorem):
1. **Binary Composition Encoding & Exact `bdes` Local Statistic (`BinaryWord.lean`):**
   - Exact representation of `{0,1}^{n-1}` padded as `1 w 1` (bijection with compositions of $n$ and $\mathrm{Av}_n(123, 132)$), defining exact `bdes` as count of positions $j$ with $w_j = 1$ and ($w_{j-1} = 0$ or $w_{j+1} = 0$), plus exact run-length equivalence (every run of length $1$ contributes $1$, every run of length $\ge 2$ contributes $2$ boundary ones except boundary effects at the padded ends — match the exact verified formula in `probe_conj46_proof.py`!).
   - Prove the exact one-step recurrence for the 3-state automaton $(A_n, C_n, F_n)$ over polynomials (`List Int` or `List Nat`):
     $A' = A + t C + t^2 F + t$, $C' = A$, $F' = C + F$, $B = A + t C + t F + 1$,
     and prove it equals the exact brute-force sum over all binary words $w \in \{0,1\}^{n-1}$ for all $n \ge 2$ (structural induction on word extension!).
2. **Nonnegative 3-State $(E, D, B)$ System, Order-3 Recurrence & Exact Fibonacci-Binomial Single-Sum Closed Forms (`Recurrence.lean` & `BinomialClosedForm.lean`):**
   - Define the nonnegative polynomial system $E' = E + t D$, $D' = D + t B_{\text{prev}}$, $B = E + D$ (matching `probe_conj46_proof.py`), prove equivalence with $(A, C, F)$, and prove the exact universal order-3 recurrence:
     $B_n(t) = 2 B_{n-1}(t) + (t - 1) B_{n-2}(t) + t(t - 1) B_{n-3}(t)$ for all $n \ge 4$ (with exact base cases $B_1 = 1, B_2 = 2, B_3 = 2 + 2t$).
   - **EXACT SINGLE-SUM FIBONACCI-BINOMIAL CLOSED FORMS (ALL $n, k$!):**
     Formally prove in Pure-Init (`[]` axioms!) for ALL $n \ge 2, k \ge 0$ (via Pascal's recurrence + induction on $n$!):
     - $b_{n,k} = \sum_{m} \binom{m+1}{k+1-m} \binom{n-1-m}{k} = \sum_{j} \binom{k+2-j}{j} \binom{n-k-2+j}{k}$
     - $e_{n,k} = \sum_{j} \binom{k-j}{j} \binom{n-k+j-1}{k}$
     - $d_{n,k} = \sum_{m} \binom{m+1}{k-m} \binom{n-2-m}{k}$
     - $b_{n,k} = e_{n,k} + d_{n,k}$!
     - Also prove the exact all-$n$ summand log-concavity lemmas `L1_binom_row_LC` and `L2_fib_diagonal_LC` (`probe_binomial_proof.py`!).
3. **Log-Concavity Operator $L$, Mutual-$t$ Cross-Operator $J_0$, & Exact Reduction Identity (`LogConcavity.lean`):**
   - Define exact polynomial log-concavity operator $L(P)_k = p_k^2 - p_{k-1} p_{k+1}$ and cross-operator $J_0(P, Q)_k = p_k q_k - p_{k-1} q_{k+1}$ (check exact sign/indexing in `probe_conj46_proof.py`!).
   - Prove the **universal exact algebraic reduction identity** for all sequences $E, D$:
     $L(E + D)_k = L(E)_k + L(D)_k + J_0(E, D)_k + J_0(D, E)_k$ (and show how $E \preceq_{\mathrm{LR}} t D$ and $D \preceq_{\mathrm{LR}} t E$ imply $J_0(E, D)_k + J_0(D, E)_k \ge 0$ when combined with the exact mutual-$t$ inequalities — prove the exact sufficient condition in Pure-Init!).
4. **Exact 7-Barrier Obstruction Certificates (`Obstructions.lean`):**
   - Formally prove in Pure-Init (`[]` axioms!) the concrete exact obstruction witnesses ruling out all naive proof routes for Conjecture 4.6:
     - Unilateral LR-sandwich failures: $D \not\preceq_{\mathrm{LR}} E$ at $(4, 0)$, $D_{\text{next}} \not\preceq_{\mathrm{LR}} E_{\text{next}}$ at $(3, 1)$, $B \not\preceq_{\mathrm{LR}} D_{\text{next}}$ at $(10, 1)$, $B_{\text{prev}} \not\preceq_{\mathrm{LR}} D$ at $(11, 1)$ (`1771 < 1802`).
     - Ultra-log-concavity (ULC) failure at $(11, 1)$ (exact deficit `-12`).
     - Strong-$q$-LC failure at $(1, 1)$ and mixed $q$-LC at $n = 2$.
     - **Pure denominator $1/D(x,t)$ (`c_{n,k}`) is NOT log-concave** (proving the numerator of $G(x,t)$ is algebraically essential; extract exact witness from `ERZ26_BINOMIAL_CERT.json`!).
     - Discrete Prékopa (`A2`: `cross_iv` `(4,1,0)`, `TP2_super` `(4,1,1)`, `TP2_sub` `(3,0,0)`), symmetric/shifted pairing (`A1_sym` `(8,2,1,3)` `180<192`, `A1_shift`), and fixed-sum slice (`C_slice_b` `(4,1,1)` `0<1`) obstructions!
     - Finite log-concavity verification for base range (e.g. $n = 1..12$ in Lean `decide`/`rfl`, keeping compile fast & clean, with full $n \le 250$ verified by the accompanying exact-$\mathbb{Z}$ Python verifier!).

### Required Python Exact Verifier & Verification Gates
1. Include a clean, standalone exact-$\mathbb{Z}$ verifier `studies/erz26-big-descent-composition-bijection/verify_erz26_bijection.py` (0 bare `assert`s, `fractions.Fraction`/`int` only, deterministic JSON cert, `<=2s` runtime) verifying all 19 checks through $n \le 250$.
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm bit-exact SHA-256 parity and `0` failures.
3. Build and check Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/math0_erz26_lean/studies/erz26-big-descent-composition-bijection" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/math0_erz26_lean/studies/erz26-big-descent-composition-bijection" && lake env "$HOME/.local/bin/leanchecker" --fresh Erz26BigDescent'`
   - Confirm `0` warnings, `0` `sorry`, `0` non-empty axioms (`AXIOMS_NONEMPTY=0`), `LEANCHECKER_FRESH=RC0`.
4. Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.
5. Run `$HOME/.local/bin/aletheia audit-check` on the study directory and confirm `PASS` (0 secrets, 0 host paths, 0 bare asserts).
6. Write concise, crisp README.md and PR body in plain mathematical prose (British/natural register, no hype, no internal IDs, no AI mentions).
7. Push branch `studies/erz26-big-descent-composition-bijection` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'`.
8. Immediately remove `$HOME/.cache/aletheia-work/math0_erz26_lean` after push + PR creation.
9. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_erz26_bijection_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
