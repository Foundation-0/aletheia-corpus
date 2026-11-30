# Worker Brief: `f0-ramsey-psd-s237` — Pillar B `Foundation-0` Track S237 (`EXP-Q116a`: Exact Integer $LDL^{\mathsf T}$ / Diagonally-Dominant PSD & Flag-Algebra Certificate Engine + Independent `Ramsey-6-6-result` Audit)

## 0. Mandatory Profile & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`, freshly hardened by Kaizen Cycle #57!).
- **STRICTLY PURE MATHEMATICS & FORMAL VERIFICATION (CPU-ONLY, ZERO GPU, ZERO ML/RL/QUANTIZATION/INFERENCE, ZERO edits to shared cartography ledgers).**
- Write ALL deliverables exclusively inside `$HOME/Projects/expedition/track-s237-f0-ramsey-psd/`.
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `0` `.pyc`, `0` CRLF, `0` host-path leaks).

## 1. Scientific Mission (Read `WAVE29_MATH_MATH0PR1_RAMSEY66.md` First!)
Read `$HOME/Projects/expedition/scratch/WAVE29_MATH_MATH0PR1_RAMSEY66.md` (`<=120L` slices) and inspect the public `Ergodex-Labs/Ramsey-6-6-result` `RAMSEY_DUAL_V1` format (read-only via temporary `$HOME/.cache/s237-ramsey-ref/` if cloned, delete temp clone before finishing!).

Build a **pure-`int` / `fractions.Fraction` (ZERO `float`) + pure-`Init` Lean `4.36.0` (`[Quot.sound, propext]`, ZERO `Classical.choice`, ZERO Mathlib, ZERO `sorry`, ZERO `set_option`, ZERO `variable`/`include`, ZERO local `let`/`have` in type signatures!)** Tri-Cornerstone `Foundation-0` track unifying **`continuum` (the roots)**, **`cave-expedition` (the seed)**, **`aletheia` (the method)**, and **`quotient-lp-bounds` / `math0`**:

1. **Exact Integer Fraction-Free $LDL^{\mathsf T}$ / Sylvester-Bareiss & Gershgorin Diagonally-Dominant PSD Formalization (Pure-`Init` Lean `4.36.0`, `[Quot.sound, propext]`):**
   - Formalize exact integer/cleared-denominator PSD & Sylvester inertia certification theorems in pure-`Init` Lean `4.36.0` (zero `Classical.choice`!) with explicit positive-conjunct `NonVacuity` witness theorems:
     - **Theorem 1 (Exact Fraction-Free $2\times 2$ & $3\times 3$ Schur-Complement / Bareiss $LDL^{\mathsf T}$ Positivity):** Proves $x^{\mathsf T} M x \ge 0$ for all integer vectors $x$ directly from exact non-negative Bareiss / Schur pivots ($d_1 > 0, d_2 \ge 0, d_3 \ge 0$) — bridging `continuum` (exact inertia / Schur roots) directly to `RAMSEY_DUAL_V1`'s exact integer Cholesky certificates!
     - **Theorem 2 (Exact Gershgorin / Diagonally-Dominant Quadratic Form Non-Negativity):** Proves algebraically over $\mathbb{Z}$ that any symmetric matrix $M$ with $M_{ii} \ge \sum_{j \neq i} |M_{ij}|$ satisfies $x^{\mathsf T} M x = \sum_i (M_{ii} - \sum_{j \neq i} |M_{ij}|) x_i^2 + \sum_{i < j} |M_{ij}| (x_i + \mathrm{sgn}(M_{ij}) x_j)^2 \ge 0$ (exact sum-of-squares decomposition!).
     - **Theorem 3 (Exact Sum-of-Squares Dual-Bound Certificate Soundness — Law-5 Cave-Shadow Closure):** Proves that for ANY finite orbit-averaged flag/LP inequality $\sum_k c_k \phi_k(G) = C - \sum_b \mathrm{tr}(Q_b F_b(G)) - \sum_r s_r g_r(G)$ with $Q_b \succeq 0$ (certified by exact $LDL^{\mathsf T}$ + DD) and $s_r \ge 0$, every admissible graph/object $G$ satisfies the exact upper bound $\sum_k c_k \phi_k(G) \le C$ (and proves explicit non-soundness obstruction when ANY pivot $d_i < 0$ or $s_r < 0$!).
     - **Theorem 4 (Exact Census-Coverage Boundary Obstruction — Honest Law-4 Scope for `Ramsey-6-6-result`):** Formalizes the exact logical distinction between *certified algebraic dual bound on a finite graph family $\mathcal{F}$* vs *unconditional Ramsey bound $R(s,t) \le N$* (which additionally depends on completeness of the external McKay small-graph census $\mathcal{F}$!).
2. **Independent Zero-Shared-Code Pure-`int` Verifier & Live Audit of `Ergodex-Labs/Ramsey-6-6-result` (`R(5,6) <= 81` & `R(6,6) <= 144`):**
   - Implement a **completely independent, zero-shared-code** pure-`int` / `Fraction` `RAMSEY_DUAL_V1` certificate verifier (`s237_psd_cert_core.py` + independent cross-checker `oracle_s237_independent.py`) with structural exact-$\mathbb{Q}$ & import ALLOWLISTs (zero floats, zero `ast.Div`).
   - Independently re-verify `Ergodex-Labs/Ramsey-6-6-result`'s live $R(5,6) \le 81$ (`87` PSD blocks, `1,722` cols) certificate end-to-end (AND audit the $R(6,6) \le 144$ certificate if runtime fits `< 5 min` CPU; otherwise verify exact subset + document exact wall-time & scope honestly under Law 4!), plus check the exact `3/103` `README.md` vs `MANIFEST.json` discrepancy and the McKay census trust boundary!
   - Also verify `s237_psd_cert_core.py` on `Foundation-0/quotient-lp-bounds` / `continuum` exact rational matrices to prove direct cross-repo transfer (`aletheia` exact PSD certifier ready for upstream PR!).

## 2. First-Pass R2-Ready Verification Gate (Kaizen Cycle #57 Standards!)
- Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` confirming EVERY Lean theorem uses ONLY `⊆ {propext, Quot.sound}` (**ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`/`Lean.trustCompiler`), plus `comparator.json` with `"enable_nanoda": true` / `"unpermitted_axiom_hard_error": true` cross-validated against `S237.Challenge`!
- Reuse/run our `track-s236-f0-tricorn/aletheia_constructive_gate.py` discipline (zero `variable`/`include`, zero local `let`/`have` in type signatures, positive-conjunct `NonVacuity`, non-`Prop` `data_types`).
- `>= 25` domain-valid R5 must-fail controls (ZERO synthetic `require_ok(False)`! Include negative pivot $d_k < 0$, broken diagonal dominance, negative slack $s_r < 0$, asymmetric matrix, tampered certificate block, float injection, etc.).
- `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_s237_f0_ramsey_psd.py --check` (`_strict_json_eq`) and `test_s237_f0_ramsey_psd.py`.
- `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia mutate ... --test-cmd "python3 -I -B test_s237_f0_ramsey_psd.py"` (**`100.0%` kill score** on `s237_psd_cert_core.py`!).
- `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s237-f0-ramsey-psd" --safety-scan --include-host-hygiene --lean-audit --strict-ancestors` (`PASS`, `0` `.pyc`, `0` leaks, `0` CRLF).
- Delete any temp clone `$HOME/.cache/s237-ramsey-ref/` before finishing!

## 3. Handoff
Write `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with synced prose + Law-4 scope table), then close with `post_message` (`<=8L / <=1,500 B` `[done]` with Lean theorem/axiom counts, independent `R(5,6)<=81` / `R(6,6)<=144` audit results, `3x -I`, mutation kill %, `audit-check PASS`, and SHA-256s) + `swarm_wait` in the same final turn.
