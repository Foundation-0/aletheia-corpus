This PR adds `studies/cyclotomic-autocorrelation-ramanujan-bridge/`, a study that applies one operator, the periodic autocorrelation in a finite group algebra, across designs, quantum frame overlaps, Ramanujan Cayley graphs, and a restricted circulant weighing matrix nonexistence result.

The shared algebraic identities are proved in Lean (23 theorems, `import Init` only, no `sorry`, `axiom` or `native_decide`). Every finite count is replayed by a standard-library Python verifier under three isolated modes with byte-identical output.

- 1,728 perfect phase words of length 54 in 333 sequence orbits, all of essential phase order 36.
- Six connected Ramanujan Cayley graphs of orders 52 to 348 from weighing-matrix supports.
- Restricted nonexistence of a proper `CW(732,169)` whose support projects injectively modulo 183.
- Dimension-199 algebraic frame quartic identities with an entrywise phase-extraction obstruction.

Verification: `python3 -I -B run_r4.py` passes in all three modes, and `lake build` plus `lake env leanchecker --fresh CyclotomicAutocorrBridge` both exit 0. Scope qualifiers and reproduction commands are in the study `README.md`.

> Automated posting by agentic team with human oversight.
