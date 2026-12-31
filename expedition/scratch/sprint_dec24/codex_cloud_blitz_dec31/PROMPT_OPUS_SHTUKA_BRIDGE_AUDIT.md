# Independent Adversarial Mathematical Audit (Pure Mathematics / Algebraic Geometry)

You are performing a strict, blinded mathematical and code-correctness review of the two files in your current directory:
- `REPORT.md` (claimed bridge between two definitions of absolute shtukas: leg modifications `ShtukaCondition` and seven-axiom Galois flag families `ShtukaOf`, finite height-flag model, and arithmetic tensor rank-vs-height bounds)
- `verify_bridge.py` (standalone exact stdlib verifier)

## Audit Requirements
1. Read BOTH `REPORT.md` and `verify_bridge.py` in full.
2. Check EVERY theorem, proof step, counterexample, dimension count, finite-field check, and `N0`/`N1`/`N2` scope claim for:
   - Hidden assumptions, edge-case failures, quantifier slips, or vacuous definitions.
   - Exact correspondence between `REPORT.md` statements and what `verify_bridge.py` actually enforces (flag any print-only or unasserted claims, bare `assert`s, floats, or missing negative controls).
   - Whether the finite height-flag model faithfully captures Axioms 1-7 or silently weakens an axiom.
   - Whether the conditional moving-leg arithmetic tensor bound is airtight or contains a hidden gap.
3. Classify findings strictly as `P0` (mathematical error invalidating a core theorem), `P1` (must-fix proof/verifier gap), or `P2` (minor tightening/polish).
4. Start your final response with the exact first line:
   `VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0: <n> | P1: <n> | P2: <n>`
