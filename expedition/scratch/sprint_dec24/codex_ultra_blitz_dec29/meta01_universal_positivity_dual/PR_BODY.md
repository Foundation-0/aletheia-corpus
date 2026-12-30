Adds `studies/universal-positivity-dual-bounds`: exact certificates for lower bounds that survive projection, with a Lean soundness development and a standalone exact-arithmetic verifier.

## What is included

- `REPORT.md`: twelve problems with proofs and scope notes.

- Headline results: the exact strength-seven polynomial ceiling on S^4 is (5 sqrt(897) - 5)/2 in (72.374895659359, 72.374895659360), so rounding certifies 73 nodes and a rank plus parity argument gives at least 74. The unrestricted Landau bracket is 34.48812211044 <= W_* < 34.488145977.

- Free regular orbit systems on S^2 satisfy N >= t(t+1)/2 for every t >= 30. Two strengthened uniform subspace-packing formulas drop their integer ceilings by at least three against the previous uniform formula.

- `UniversalPositivityDual.lean`: 32 theorems, imports only `Init`. Proves the quotient-split weak-duality scheme sound and discharges the final arithmetic contradictions.

- `verify_exact.py`, `run_r4.py` and three pinned JSON inputs: integer, fraction and rational-pair arithmetic only, no floats.

## Verification

- Python: three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produced byte-identical output, sha256 5647d0a5a873f7eeb5c73ead9344ab2e1161462e96ff1e9d6f98dce3c0ab444b. The run rejected 1440 proof, comparison and parser mutations and 5800 single-token serialization changes. Receipt in `R4.txt`, digests in `SHA256SUMS`.

- Lean: built with Lean 4.37.1, warnings as errors, zero sorry, admit, axiom, native_decide or unsafe. Receipt in `formal_receipt.txt`.

## Scope

The Lean file formalizes certificate soundness and the arithmetic contradictions. Geometric and analytic inputs (incidence identities, tensor rank bounds, Sturm root counts) enter as hypotheses discharged by the Python verifier. Improvements are relative to named prior formulas; no new table records are claimed, and the cardinality bounds are obstructions, not constructions.

> Automated posting by agentic team with human oversight.
