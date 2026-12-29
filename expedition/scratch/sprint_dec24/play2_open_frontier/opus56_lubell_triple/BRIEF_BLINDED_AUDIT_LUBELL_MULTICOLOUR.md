# Blinded 7-Gate Independent Formal & Empirical Verification Audit: `LubellMulticolour`

You are an independent adversarial auditor performing a blinded 7-gate verification of a Lean 4.37.1 (`Init`-only, zero Mathlib, zero `Classical.choice`) formalization and its companion Python verification script. Audit ONLY the files on disk. Do not trust claims in the report without verifying them independently.

## Target Artifacts to Audit
1. **Standalone Deliverable Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/`
2. **Summary Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/OPUS56_LUBELL_TRIPLE_REPORT.md`

## Mandatory 7 Gates (Zero Shared Shortcuts)

### Gate 1: Manifest, Byte Integrity & Base-File Comparison
- Run `sha256sum -c SHA256SUMS` inside `deliverable/` (confirm every single file matches, `0` stray/unhashed files, `0` `.lake/`, `0` `__pycache__`/`.pyc`).
- Confirm `lakefile.toml` / `lakefile.lean` has ZERO external packages (`packages: []`) and `lean-toolchain` pins `leanprover/lean4:v4.37.1`.
- Verify there are ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `Lean.ofReduceBool` / `Lean.trustCompiler` shortcuts anywhere in `LubellMulticolour/` (report any comment hits vs code hits explicitly).

### Gate 2: Clean Build, Fresh Kernel Verification & Axiom Audit (Lean Pool Guarded)
- Copy `deliverable/` to a temporary audit staging folder inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/audit_work/` (never `/tmp`, and delete `audit_work/` before finishing!) so `deliverable/` stays completely clean (zero `.lake/`).
- Wrap Lean commands via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 900 --timeout-seconds 600 -- bash -lc '...'`
- Inside `audit_work/`:
  1. Run clean `lake build --wfail` (`RC=0`, zero warnings).
  2. Run `$HOME/.local/bin/leanchecker --fresh LubellMulticolour` (`RC=0`).
  3. Run `lake env lean AxiomAudit.lean` (or inspect and verify EVERY single exported theorem in `LubellMulticolour` via `#print axioms`) and confirm ONLY subsets of `[propext, Quot.sound]` appear — ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`.

### Gate 3: Non-Vacuity & Exact Theorem Statement Inspection
- Read EVERY headline theorem signature and its underlying definitions (`Splits`, `bound`, `Legal`, `weight`, `main_value`, `near_value`, `six_value`, `full_value`, `heavy_colour`, `multicolour_equality`, `anti_gap`, `pair_gap`) directly in the `.lean` source files!
- Verify ZERO vacuous hypotheses, ZERO swapped quantifiers, ZERO encoding bugs (`weight` matches exact Lubell weight $\sum_{A \in \mathcal{F}} \binom{n}{|A|}^{-1}$, `Legal` forbids $\emptyset$, $[n]$, and triples $A \subsetneq B$ with $C$ incomparable to both, `Splits k F` means `F` is a union of $k$ legal families / $k$-colourable into legal classes).
- Verify that `main_value`, `near_value`, `six_value`, `full_value` genuinely prove BOTH the upper bound (`<=`) AND attainment (`exists` achieving equality) — not just an upper bound!

### Gate 4: Independent Zero-Shared-Code Exact Rational (`fractions.Fraction`) Oracle
- Write a fresh, completely independent Python script (zero imports from `deliverable/`, using exact `fractions.Fraction` and `math.comb`) to:
  1. Exhaustively check ALL legal families and $k$-colourings for $n = 4$ and $n = 5$ (verify exact counts and exact maxima for every $k \in \{1, 2, 3, 4, 5\}$).
  2. Explicitly construct and independently verify the **sporadic $n = 6, k = 4$ extremal witness** achieving $\lambda_6(F) = 4 + \frac{2}{\binom{6}{3}} = \frac{41}{10}$ (confirm every colour class is strictly legal with zero empty/full set and zero forbidden triple, all 4 classes are disjoint or their union has exact weight $41/10$!).
  3. Explicitly construct and verify attainment witnesses for `main_value` ($n=4,5,6,7,8$), `near_value` ($n=5,7,8$), and `full_value` ($n=4,5,6$).
  4. Spot-check `anti_gap` and `pair_gap` exhaustively on $n = 4, 5$.

### Gate 5: R4 Multi-Mode Python Parity
- Run every Python script inside `deliverable/` under all 3 modes (`PYTHONDONTWRITEBYTECODE=1`):
  - `python3 -I -B`
  - `python3 -I -O -B`
  - `python3 -I -B -W error`
- Verify identical output, `RC=0`, `0` warnings, `0` bare `assert`s whose removal under `-O` weakens checks, and `0` `__pycache__` created inside `deliverable/`.

### Gate 6: Claim-to-Code Reconciliation & Honest Prior-Art / Scope Accounting
- Reconcile EVERY claim, theorem name, line number, theorem count, line count, and receipt in `deliverable/README.md` AND `OPUS56_LUBELL_TRIPLE_REPORT.md` against the actual files.
- Verify `deliverable/README.md` clearly distinguishes known prior art (Conjecture 1.5, prior proofs, `LubellRigidity` base files) from new results (`LubellMulticolour` $k$-colour table, `six_value`, `heavy_colour`, `multicolour_equality`, `anti_gap`, `pair_gap`) and explicitly states every limitation (`k = n - 2` equality cases unclassified, complete search stops at $n = 5$, weight-1 classes unclassified).

### Gate 7: Public-Release Hygiene & `apros` Gate
- Scan EVERY file in `deliverable/` for host paths (`/home/`, `/Users/`, `/tmp/`, `shahid`), internal IDs (`LPI-`, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `sprint_dec24`, `play2_open_frontier`), secrets, and broken relative links.
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> MUST be `0/0`.
- Re-run `sha256sum -c SHA256SUMS` inside `deliverable/` at the very end to guarantee zero contamination of `deliverable/`.
- Delete `audit_work/` completely before finishing.

## Output Requirement
Write your complete audit report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/BLINDED_AUDIT_LUBELL_MULTICOLOUR.md`

Start line 1 with `# VERDICT: PASS` or `# VERDICT: FAIL`. List every exact file/line defect if `FAIL`. Keep concise (`<= 120` lines) with a 7-gate summary table and exact receipts.
