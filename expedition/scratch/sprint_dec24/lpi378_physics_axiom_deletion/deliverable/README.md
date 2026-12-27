# Axiom deletion in elementary physics

Remove one textbook assumption at a time (force, the external clock, one-signed interaction, closed orbits and lossless waves, and also the arrow of time, symmetry and locality). Then prove what breaks, what survives and what other dynamics appear.

Start with `FINDINGS.md` (one page), then `AXIOM_DELETION_PHYSICS_REPORT.md` (full table, corrected claims, novelty, limits).

## Files

| Path | Content |
|---|---|
| `lean/AxiomDeletionPhysics.lean` | The theorems |
| `lean/ExactRing.lean` | Choice-free ring normaliser and ordered-field toolkit, no external packages |
| `lean/check.sh` | Build, source scan, axiom audit, fresh kernel replay |
| `lean_replay.txt` | Recorded output of the above and the axioms of every theorem |
| `verify_axiom_deletion.py` | Exact rational models and tampered controls, independent of the Lean code |
| `run_all.py` | Runs the verifier in three interpreter modes and compares receipts |
| `receipt.json` | The agreed receipt |

## Reproduce

Python 3.10 or later, standard library only (a few seconds):

    python3 -I -B run_all.py

To run the verifier alone without touching the stored receipt:

    python3 -I -B verify_axiom_deletion.py --out /tmp/receipt.json

Lean, with the toolchain named in `lean/lean-toolchain` (one to two minutes, most of it the kernel replay):

    sh lean/check.sh

Use `sh lean/check.sh --no-replay` for a quick pass. The build creates `lean/.lake/`, which is not part of the checksummed files.

Integrity:

    sha256sum -c SHA256SUMS

## Reading the evidence

A Lean theorem holds in every linearly ordered field or ring named in its statement, including the rationals and the reals. An exact model is a finite computation: it illustrates or refutes, but proves nothing beyond its own cases. The report marks which is which.
