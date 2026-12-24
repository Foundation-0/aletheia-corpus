# Strike B — Live Dual-Kernel Leaderboard Attack (`riemannzeta.fun/challenges/simple-or-double` × `quotient-lp-bounds` Farkas Peeler × `crypto-notes` Note `000201` Delsarte LP × `Zeta23` Bareiss Inertia)

**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/` (create if needed).
**Prior portal reports to read first (briefly):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/SUMMARY_HZ.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/PORTAL_HEXAGON_AND_ZETA.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23/SUMMARY_CN.md`

## Mission (High-Impact Frontier Math Convergence)
Execute **P1**, **P2**, and the **Note `000201` Delsarte LP** convergence together:

### 1. Inspect Live `riemannzeta.fun/challenges/simple-or-double` + Sparse-Fetch `crypto-notes` Note `000201`
- Fetch the exact Lean challenge specification / repository for `https://www.riemannzeta.fun/challenges/simple-or-double` (current record `97.6668442736% = 130144/133253`, target `83.96% = 2099/2500`, Chirre–Gonçalves–de Laat `c = 1651/1250`). Record the exact Lean theorem statement, allowed axioms, and how submissions are verified (`Lean + nanoda`).
- Sparse-checkout ONLY `notes/000201` (exact Delsarte LP `0.3496`, elliptic-integral curve, ripple obstruction) from `https://github.com/anthropics/crypto-notes` into `/tmp/cn_000201` (`git clone --filter=blob:none --no-checkout --depth 1 ... && git sparse-checkout set notes/000201 && git checkout`). Clean up `/tmp/cn_000201` before exiting (keep any small scripts/verdicts you write under `scratch/strike_b_zeta_delsarte/`).

### 2. Execute Kill Gates P1, P2 & Note `000201` N0 Audit (Exact-$\mathbb{Q}$ / Lean — Zero Handwaving!)
1. **Kill Gate P1 (Farkas Moment-Transfer Peeler × `quotient-lp-bounds`):**
   - Implement an exact-$\mathbb{Q}$ (`fractions.Fraction`) Farkas dual-feasibility certificate verifier for `simple-or-double`:
     - Reproduce the benchmark `c = 1651/1250 ⟹ low ≥ 2099/2500` via `3m ≤ 2m[m≤2] + m²`,
     - **Push beyond the baseline:** Investigate exact-$\mathbb{Q}$ polynomial / Fejér-Riesz / Laguerre-basis pair-correlation test functions (`F(α)` supported on `[-2, 2]` or `[-3, 3]` under RH, or Montgomery–Odlyzko / Chirre–Gonçalves–de Laat extremal kernels!) and higher-moment inequalities (`m`, `m[m≤2]`, `m²`, `m³`, shifted pair-correlation functionals) to determine:
       - Exactly how the current `97.6668442736% = 130144/133253` record was achieved (what `c` / what test function / what additional theorem or band!),
       - Whether exact-$\mathbb{Q}$ rational SDP / Farkas dual peeling + Delsarte-extremal ideas can **beat `130144/133253` (`97.6668442736%`)** OR establish a crisp minimal obstruction/sharpness wall on the current formulation!
   - Cross-check with our local `quotient-lp-bounds` repo if present under `[REDACTED_SECRET:unix_home_path]/Projects/` (`ls [REDACTED_SECRET:unix_home_path]/Projects/`).
2. **Kill Gate P2 (`Zeta23` Weil Explicit Quadratic Form Sylvester Inertia × Exact-$\mathbb{Q}$ Bareiss):**
   - Implement a zero-shared-code exact-$\mathbb{Q}$ Bareiss Sylvester inertia script (`verify_zeta_bareiss_inertia.py`, R4 3-mode clean: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) on finite Weil explicit quadratic-form models (with controlled on-line vs off-line zero perturbations) and verify that exact-$\mathbb{Q}$ inertia cleanly separates on-line vs off-line zero counts without floating-point drift.
3. **Note `000201` (Exact Delsarte LP `0.3496`) N0 Verification & Transfer Check:**
   - Audit `notes/000201`: inspect its Lean/Python/TeX files, check whether its Lean proofs actually compile (or identify exact sorry/axiom/build gaps — N0 gate!), independently verify the `0.3496` bound numerically/rationally in Python (`fractions.Fraction` / `mpmath` / `scipy` via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`), and test whether its exact Delsarte extremal kernel / ripple-obstruction operator transfers to `simple-or-double` or `quotient-lp-bounds` (`Law 5` exact-operator check — reject honestly if surface-only!).

### 3. Deliverables & Reports
Write under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/`:
- `verify_farkas_simple_or_double.py` + `verify_zeta_bareiss_inertia.py` (all R4 3-mode verified `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
- Any Lean certificate / prototype if you achieve a concrete improvement or exact formalization (`leanchecker --fresh RC=0`)
- `STRIKE_B_REPORT.md` (dual-layer style: jargon-free first-principles human summary at top, then full technical/agent derivation, exact rational numbers, N0 verdicts, and exact leaderboard gap analysis)
- `SUMMARY.md` (`<= 28` lines, exact kill-gate pass/fail receipts, whether `130144/133253` is beatable and exact next recipe).
- Clean up `/tmp/cn_000201` before exiting.
