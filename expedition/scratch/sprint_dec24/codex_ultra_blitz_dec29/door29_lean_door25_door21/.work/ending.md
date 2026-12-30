
## Reproduction and SHA-256

From the Door 29 working directory run `bash scripts/verify.sh`. It verifies the sources, builds, runs the complete axiom audit, replays each object separately and checks the receipts. The optional data generators are independent of Lake. `emit_columns.py` checks the Door 25 JSON, `emit_roots.py` uses the pinned Door 21 verifier, and `emit_chain.py` computes the reflection tables from the Cartan matrices. The proofs require no Python evaluation.

```text
