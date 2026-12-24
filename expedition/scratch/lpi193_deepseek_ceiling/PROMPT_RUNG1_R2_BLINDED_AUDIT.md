You are conducting a strict, independent, blinded mathematical and formal-verification audit of a Pure-Init Lean 4.36.0 + Python package staged at:
`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

Read ALL 6 Lean files (`VPVNP.lean` and `VPVNP/*.lean`), `scripts/verify_vpvnp_bss.py`, and `README.md` in full (using parallel `read_file` calls). You are in read-only mode; do not edit files.

Audit specifically for:
1. **Mathematical Soundness & Non-Vacuity**:
   - Check the bidirectional 3-CNF to directed Hamiltonian Cycle p-projection (`Bounded3CNF.lean`, `HamiltonianProjection.lean`), especially the reverse direction (cycle-to-assignment soundness / clause-gadget forced traversal and variable-gadget consistency), ensuring no vacuous hypotheses, degenerate graphs, or hidden side conditions.
   - Check `Char2Preservation.lean`: verify that characteristic-2 `perm = det` parity preservation and polynomial-ring / cycle-cover identities are non-trivial and genuinely connect to the HC projection.
   - Check `BSSExponentWall.lean` and `BSSTransferWall.lean`: verify the exact BSS `4/3` exponent wall / transfer obstruction claims and confirm that the README claims accurately match the formalized Lean statements without overclaiming (no claim of proving `VP != VNP` or `P != NP` unconditionally; exact scope and obstructions honestly stated).
2. **Formal Hygiene**:
   - Confirm zero `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `implemented_by`, or suspicious coercions/truncations (e.g., `Nat` subtraction pitfalls).
   - Confirm `scripts/verify_vpvnp_bss.py` tests independent ground truth (no tautological self-checks, no bare `assert` issues under `-O`).
3. **Verdict**:
   - Write a concise audit report (<=40 lines) ending with an explicit machine-readable line:
     `VERDICT=PASS` (if mathematically sound, non-vacuous, and README-faithful) OR `VERDICT=FAIL` (listing exact `file:line` blockers).
