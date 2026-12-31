# Blinded Independent Adversarial Audit — Exact Equilibrium, Finite Reconstruction & Observer Inversion Bundle

You are an independent mathematical-physics referee auditing a read-only 9-file research bundle in your current working directory.
Read ALL 9 files in full (`README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `verify_equilibrium_observer.py`, `independent_oracle.py`, `mutate_equilibrium_observer.py`, `verify_bundle.py`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

## Audit Checklist
1. **Mathematical soundness:** Hand-check every definition, equilibrium/entropy/reconstruction/observer-inversion theorem, counterexample, finite-census claim (`6,482` cases, `N=2..5`), and boundary condition. Hunt for hidden assumptions, vacuous proofs, sign errors, or off-by-one counts.
2. **Exactness & code audit:** Verify `verify_equilibrium_observer.py` and `independent_oracle.py` share zero code, use 100% exact stdlib arithmetic (zero floats, zero bare `assert`s), and genuinely recompute all published certificates.
3. **Mutation rigor:** Check `mutate_equilibrium_observer.py` for non-vacuous paired semantic mutants (`crash_as_kill=0`, `wrong_scorer=0`, both `-I -B` and `-I -O -B`).
4. **Scope & novelty honesty:** Check that every claim has honest finite-scope boundaries (`N0`/`N1`/`N2`), zero overstated physical/cosmological extrapolations, and zero prose/checksum inconsistencies.

## Output Format
Start with an exact header line:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: <n>` (or `PASS_WITH_FIXES` / `FAIL`)
Then list every `P0` (mathematical/soundness defect), `P1` (must-fix proof/code gap), and `P2` (minor polish) with exact file & line/section citations.
