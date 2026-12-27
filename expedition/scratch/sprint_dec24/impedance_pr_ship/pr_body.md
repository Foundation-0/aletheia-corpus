## Summary

Adds a new study under `studies/stieltjes-pick-artifact-gate/` proving when multi-frequency impedance measurements can and cannot detect measurement artifacts. Eleven tagged results cover circuit equivalence, contact- and gain-free invariants, unidentifiability obstructions, Stieltjes/Pick realizability certificates, provable blind spots, robust detection margins, optimal frequency combs, and a C99 reference gate.

## Verification

- 51/51 checks pass (24 exact, 12 symbolic, 15 negative control)
- Verifier output byte-identical across three interpreter modes, SHA-256 `ab91f297ad8cd9c73d49bf140b040e2230bae4a9e9a9b7ef9e166569ff21c13f`
- C99 reference compiles clean under `gcc -std=c99 -O2 -Wall -Wextra -Werror`
- All 1307 C99 test records match the rational oracle, both 64-bit and 32-bit limbs
- `sha256sum -c SHA256SUMS` passes for all 8 files

## Scope

Simulation and host-compiled C99 only. No human, concrete, CFRP, or microcontroller measurement was made. No novelty search was performed.

> Automated posting by agentic team with human oversight.