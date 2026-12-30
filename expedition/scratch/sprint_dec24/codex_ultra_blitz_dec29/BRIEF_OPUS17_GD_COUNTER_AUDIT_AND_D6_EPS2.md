ALETHEIA-SCOPE: pure-lean

# Blinded Cross-Family Counter-Audit and Dimension-6 Exponent-2 Investigation for Randomized First-Order Stationarity

## Scope and Rules
- Pure mathematics and pure-`Init` Lean 4.37.1 verification only.
- This is a **blinded independent mathematical audit and extension**. Do NOT speculate about authorship; verify every lemma, inequality, dual certificate, and Lean declaration from first principles against the verbatim reference paper and source files provided below.
- **Mandatory Incremental Execution Cadence:** Work in tight inspect -> compute -> write -> verify loops. Within the first 4 minutes, inspect the input files and write a working plan to `WORKING_NOTES.md`. Never spend more than 2 minutes thinking without executing a verification script or updating disk files.

## Blinded Input Snapshot (Read-Only)
All four blinded inputs live in `$HOME/.cache/aletheia-snaps/gd_counter_audit_r1/`:
1. `DRAFT_B_REPORT.md` — Candidate audit & extension manuscript claiming:
   - Repairs to Draft A (R151 ancestor inclusion, E6 endpoint, Theorem B terminal-block / internal-block scope, Theorem C(ii) sphere transport).
   - New Euclidean lower-bound exponents at Lipschitz gradient regularity ($\beta = 1$):
     * $d = 3$: `6/5`
     * $d = 4$: `(3/2)^-`
     * $d = 5$: `921600/534503 > 50/29`
     * $d = 6$: `33920000/17279947 > 53/27`
     * $d \ge 7$: `2` (and improved Holder thresholds e.g. $\beta = 31/39$ at $d = 7$).
   - Generalized Farkas upper-bound wall in its §9 relaxations.
2. `verify_gd_audit_and_push.py` — Exact rational verifier (`36,716` checks, `40` mutations).
3. `GdLowerBoundAuditPlus.lean` — Pure-`Init` Lean 4.37.1 file (`90` declarations).
4. `DRAFT_A_REPORT.md` and `PAPER_TEXT.txt` — Original Draft A manuscript and verbatim reference paper (`arXiv:2612.39689v1`, Zhou, Liu, and Suzuki) for independent line-by-line checking.

## Tasks
### Part 1: Adversarial Mathematical Audit of Draft B (Zero-Trust)
Independently audit every single new claim in `DRAFT_B_REPORT.md` from first principles:
1. **Anisotropic / Multi-Shape Construction for $d \in \{3, 4, 5, 6\}$:**
   - Check EVERY smoothness inequality ($C^{1,\beta}$ / Lipschitz gradient constant $L$), function-value gap $\Delta$, zero-chain / small-ball hiding probability, adaptive query conditioning, and ragged-tree date/jump invariant used to derive:
     * $d = 3 \to 6/5$ (and whether exact equality holds without a `^-`!)
     * $d = 4 \to (3/2)^-$
     * $d = 5 \to 921600/534503 > 50/29$
     * $d = 6 \to 33920000/17279947 > 53/27$
   - Specifically hunt for subtle bugs: (a) overlap between child and parent bump supports or sibling bumps on non-round/anisotropic platforms, (b) gradient-norm lower bound along exits and corners of anisotropic boxes/cylinders, (c) adaptive randomized-algorithm probability accounting (including unqueried output points!), (d) scaling between $\beta = 1$ and $\beta \in (0, 1)$, (e) hidden assumption mismatches between the discrete LP/Farkas rows and the continuous $C^{1,\beta}$ realization!
   - Render an explicit, honest verdict per claim: `AUDIT_PASS`, `AUDIT_REPAIRED` (with exact minimal fix), or `AUDIT_FALSIFIED` (with minimal counterexample).
2. **Audit of Draft B's Repairs to Draft A (R151, Theorem B, Theorem C(i)-(ii)):**
   - Confirm whether Draft B's repairs are completely sound and gap-free, or whether any subtle gap remains (especially in Theorem C(ii) global parallel-transport / chart gluing on $S^d(\rho)$).
3. **Audit of Draft B's §9 Generalized Farkas Wall:**
   - Verify the exact primal-dual LP identities and determine precisely which structural hypothesis of §9 blocks $\alpha = 2$ at $d = 6$.

### Part 2: Frontier Push — Can $d = 6$ Close the Final `0.037` Gap to $\alpha = 2$ ($\Omega(\varepsilon^{-2})$)?
Now that `53/27 = 1.962963` was broken to `33920000/17279947 = 1.962969`, investigate the remaining `0.03703` gap at $d = 6, \beta = 1$ (and at $d = 4, 5$):
- **Why-Peel the Mechanism:** Strip Draft B's multi-shape construction to its bare LP / geometric packing inequalities. Why did varying block shapes beat the single-shape wall (`53/27`), and by how much can deeper trees (3+ distinct block shapes, continuous/asymptotic shape optimization, or non-Cartesian/orthogonal-complement channel recycling) push the exponent at $d = 6$ (and $d = 4, 5$)?
- **Exact Outcome (Honest Either Way):**
  * **Case A (`NEW_WORLD_RECORD` or `D6_EPS2_PROVED`):** Construct an explicit, completely proved schedule achieving a strictly larger verified exponent at $d = 6$ (e.g. `> 1.97`, `> 1.98`, or hitting `(2)^-` / `2`!) and/or strictly beating `(3/2)^-` at $d=4$ or `921600/534503` at $d=5$, backed by exact rational Python verification and pure-`Init` Lean 4.37.1 proofs.
  * **Case B (`SHARP_UNIVERSAL_OBSTRUCTION`):** Prove a strictly stronger, clean universal LP / Farkas upper-bound theorem characterizing the exact supremum exponent achievable across ALL multi-shape / ragged-tree schedules in the hiding-platform class (closing the gap between the feasible construction and the dual wall!).

### Part 3: Independent Zero-Float Verifier & Pure-`Init` Lean 4.37.1 Check
1. Write a fresh, zero-shared-code exact rational verifier `verify_counter_audit.py` (`int`/`fractions.Fraction` only, zero `float`, zero bare `assert`s) testing:
   - Every audited inequality of Draft B and every new inequality from Part 2,
   - `>= 30` adversarial mutations (`100%` rejected),
   - `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout SHA-256 and 0 stderr bytes.
2. Check `GdLowerBoundAuditPlus.lean` AND any new pure-`Init` Lean 4.37.1 theorems (`GdCounterAuditPlus.lean`) using `flock "$HOME/.cache/aletheia-pools/lean.lock"` and `systemd-run --user --scope -p MemoryMax=8G` with `lake build` + `leanchecker --fresh` (ZERO `leanchecker --help`/`--version`, zero `Mathlib`, zero `sorry`, zero extra axioms beyond Lean's standard kernel / disclose any `Classical.choice` explicitly).

## Deliverables (in CWD `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_counter_audit_d6/`)
- `GD_COUNTER_AUDIT_REPORT.md` (complete verdict table, line-by-line audit, Part 2 theorem or obstruction, exact numbers, hashes, honest limits).
- `verify_counter_audit.py`, `verify_output.txt`, `GdCounterAuditPlus.lean` (plus `lean_receipt.txt` if Lean compiled cleanly), and `SHA256SUMS`.
- **NO git commits, pushes, or GitHub writes.**
