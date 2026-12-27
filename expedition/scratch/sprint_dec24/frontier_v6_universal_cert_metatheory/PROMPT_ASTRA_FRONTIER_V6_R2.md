# FRONTIER V6 ROUND 2 — Cross-Family Adversarial Audit, Independent Verifier & Complete Lean 4 Formalization of Universal Certificate Metatheory

## Mission
You are an independent cross-family frontier auditor and Lean 4 formalizer (`gpt-6.3-astra --thinking xhigh`). Round 1 built a single JSON-driven exact-rational certificate compiler and checker in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/`

Round 1's `FINDINGS.md` honestly flagged two critical open gaps that **Round 2 MUST close**:
1. *"The theorems have paper proofs. Six Lean statements pass the type checker, but their proofs are still missing."*
2. *"Both programs had the same author, so a shared misreading of the format is possible."*

Your mission in Round 2 is to elevate this into a rock-solid, publication-grade, **cross-family-verified + Lean-4-proved (`sorry=0`, `leanchecker --fresh` `RC=0`)** universal exact-rational certificate study ready to ship to `[REDACTED_SECRET:private_org_ref]`!

---

## Mandatory Round 2 Deliverables & Verification Gates

### 1. Truly Independent Cross-Family Audit & Zero-Shared-Code Verifier (`r2_independent_audit.py`)
- Inspect `deliverable/universal_cert_compiler.py`, `deliverable/independent_verifier.py`, `deliverable/theorem_checks.py`, `deliverable/specs/`, `deliverable/certs/`, and `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md`.
- Check for ANY shared format misreading, hidden assumption, unguarded edge case, or soundness hole between the compiler and R1 verifier:
  - Are ALL interval-arithmetic operations (`exp`, `sin`, `cos`, rational division, powers, partial derivative enclosures $D_j$, corner MVT bounds $F_i(x) \ge F_i(c) - \sum_j a_j w_j$, latch guard timings $t^* + d_m$, gap-free box covering, and global ceiling bounds) sound with zero off-by-one or sign bugs?
  - Did R1's fix of the inverter slope-sign bug (`14.5% -> 10.2%`) leave ANY other unchecked slope sign, missing parameter exemption, or reward-row corner bug anywhere?
- Write a **completely independent, zero-shared-code verifier** (`deliverable/r2_independent_audit.py`, importing ZERO code from `universal_cert_compiler.py` or `independent_verifier.py`, ZERO bare `assert`s!) that:
  - Independently parses the JSON specs and certificate files directly from scratch;
  - Independently verifies ALL `264` obligations across Reactor, Inverter, and Lake using pure `fractions.Fraction` / exact rational arithmetic;
  - Independently tests ALL `52` tampered certificates (confirming `52/52` rejection!) PLUS adds at least `10` new adversarial mutation attacks (e.g., subtle off-by-1 ULP rational perturbation at a lower face, swapped parameter/state exemption, delayed latch guard boundary $t^* + d_m - \epsilon$, missing corner in box partition, reward-row tampering, rotation counterexample verification);
  - Independently checks the rotation-envelope obstruction ($x'=y, y'=-x$, start width $1/8$, limits $1$: certifiable at $t=1$, provably uncertifiable by axis-aligned boxes at $t=4$).

### 2. Complete Lean 4 Formalization with ZERO `sorry` & `leanchecker --fresh` `RC=0`
- Inspect the 6 Lean 4 statements in `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md` (and any existing `.lean` files in `deliverable/`).
- Check local Lean toolchain (`$HOME/.elan/bin/lean --version`, `$HOME/.elan/bin/lake --version`, `$HOME/.local/bin/leanchecker`). Remember **K-06**: keep parallelism `<= 2` Lean threads (`-j2`) and do NOT touch GPU.
- Build a clean, self-contained pure-`Init` (or exact minimal-dependency matching installed toolchain) Lean 4 formalization under `deliverable/lean/` proving **ALL core algebraic/combinatorial/soundness theorems completely with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`s**:
  1. Corner MVT / mixed-monotone lower & upper face enclosure soundness (`F_i(x) >= F_i(c) - sum_j a_j w_j`)
  2. Latch status (`0` / `1` / `unknown`) causal soundness with guard delay $d_m$
  3. Discrete step induction / barrier-tube enclosure soundness (zero exit before horizon)
  4. Gap-free rational box partition coverage theorem (global property from finite certified cells)
  5. Universal controller upper-bound ceiling soundness (valid over all measurable controls in box $U$)
  6. Rotation axis-aligned interval wrapping obstruction (exact growth factor $\ge (1+h)$ / impossibility beyond horizon)
- Verify BOTH `lake build` (or `lean`) AND `$HOME/.local/bin/leanchecker --fresh` return **`RC=0`** with **`0` `sorry`s** and **`0` non-standard axioms** (verify `#print axioms` on every theorem!).

### 3. Honest Verdict, R4 3-Flag Compliance & Clean `apros`-Ready Sealing
- Check ALL Python scripts in `deliverable/` for ZERO bare `assert`s and confirm `RC=0` under ALL THREE flags:
  1. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B deliverable/run_all.py`
  2. `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B deliverable/run_all.py`
  3. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error deliverable/run_all.py`
  (Integrate `r2_independent_audit.py` cleanly into `run_all.py` or run both under all 3 flags!)
- Write `deliverable/R2_AUDIT_FINDINGS.md` (and update `deliverable/FINDINGS.md` to `<= 40` lines cleanly summarizing the verified R2 state, Lean 4 `leanchecker --fresh` theorem count, any bugs found/fixed, exact numbers, honest limits, and `N0`/`N1` scope — ZERO internal IDs like `V6`, `R1`/`R2`/`R4`, `SOP-*`, `LPI-*`, ZERO `/home/` paths, ZERO em-dashes `—`!).
- Verify `README.md` and `FINDINGS.md` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
- Refresh `deliverable/SHA256SUMS` covering all deliverable files (excluding `lean/.lake` build artifacts!) and confirm `sha256sum -c SHA256SUMS` exits `0`.
- Start your final response with **`VERDICT: PASS`** (if all checks + Lean `leanchecker --fresh` pass with zero soundness defects), **`VERDICT: PARTIAL`** (if any claim needed tightening), or **`VERDICT: FAIL`** (if fatal soundness hole found).
