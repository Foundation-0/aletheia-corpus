You are performing an independent, strictly adversarial mathematical and formal-verification audit of a self-contained finite-combinatorics artifact bundle located in the current working directory.

## Audit Scope (Read-Only Snapshot)
Inspect ALL files in this directory:
- `PROOF.md`: claimed mathematical proof that for `t = 4`, `p = 3` linear tests require at least `19` rows (no `18`-row cover exists, even with repeated tests), and that `19` is achieved (and `8` for `p = 2`).
- `Joint.lean` and `Residual.lean`: Lean 4 proofs of coverage, separation, ownership, scaled Walsh identity, and arithmetic lemmas.
- `verify.py`, `obstruction.py`, `dual.py`, `replay.sh`, `REPLAY.log`, `SHA256SUMS`, `search.cpp`.

## Adversarial Checks Required (Be Brutally Skeptical!)
1. **Definition Fidelity & Hidden Loopholes:**
   - Do the exact definitions of eligible deltas (`3,375` triples), linear tests (`p = 3`, `t = 4`), ownership/first-hit masking, and the signed Walsh identity (`65,536` difference classes) match between `PROOF.md`, `Joint.lean`, `verify.py`, `obstruction.py`, and `dual.py`?
   - Could a looser or more general valid `18`-row linear cover evade `PROOF.md` (e.g., via repeated tests, asymmetric masks, different ordering, non-canonical basis, or missing case split in `PROOF.md` / `obstruction.py` / `dual.py`)?
2. **Proof Gap & Case-Analysis Audit of `PROOF.md`:**
   - Check EVERY lemma and logical reduction in `PROOF.md` (especially the "eight-row rigidity", "five-row completions", symmetry reductions, and the bridge between the written argument and `obstruction.py` / `dual.py`!).
   - Are there any unstated assumptions, off-by-one errors, symmetry-breaking bugs, or gaps where `obstruction.py` / `dual.py` fail to cover a valid case?
3. **Lean 4 & Code Audit (`Joint.lean`, `Residual.lean`, `verify.py`, `obstruction.py`, `dual.py`):**
   - Check for vacuous theorem statements, tautologies, hardcoded shortcuts, missing hypotheses, unsafe axioms (`sorry`, `axiom`, `native_decide`), or logic bugs in the Python checkers.
   - Check honesty of the scope claim: does the proof genuinely establish optimality `19` within the finite linear-cover model while properly disclaiming asymptotic `kappa` improvements?

## Required Output
Return a crisp, structured verdict report (`<= 60` lines) with:
- **VERDICT:** `PASS` / `PASS_WITH_MINOR_NOTES` / `FAIL`
- **CRITICAL DEFECTS (Blocking):** numbered list (or `None`) with exact file:line citations.
- **MINOR NOTES / HARDENING SUGGESTIONS:** numbered list with exact file:line citations.
- **SCOPE & SOUNDNESS SUMMARY:** 3-5 sentences verifying whether `19` (for `p=3`) and `8` (for `p=2`) are genuinely proved optimal under the stated model, and whether the bundle is safe to present publicly as a technical contribution.
