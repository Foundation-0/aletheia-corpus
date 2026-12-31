# Independent Adversarial Mathematical & Verification Audit

You are performing a blinded, strictly read-only adversarial audit of the self-contained mathematical study bundle located in your current working directory.

## Audit Scope
Read EVERY file in this directory in full (mathematical prose, primary verifier, independent oracle, mutation suite, orchestrator, certificates, receipts, and SHA-256 manifest). You do NOT have write permissions and must not attempt to modify any file.

## Adversarial Checklist
1. **Mathematical Rigor & Proofs:**
   - Re-derive every theorem, lemma, recurrence, counting formula, Maxwell bound, rigidity criterion, and all-dimension triple theorem statement directly from the prose and equations.
   - Hunt relentlessly for hidden assumptions, edge-case gaps, sign/indexing errors, unproved bridges, boundary failures (e.g., small `d`, `d=2`, `d=3`, boundary partitions), or overclaimed generality.
   - Check whether prose claims match what the code and proofs actually establish (separating finite `d <= 16` computations from all-`d` proved theorems).
2. **Exact-Arithmetic Verification & Genuine Independence:**
   - Verify that every headline numeral and certificate entry is genuinely recomputed live from first principles using exact integer/rational arithmetic (zero floats, zero typed-in lookup results, zero bare `assert`s, zero silent skipping).
   - Inspect whether the independent oracle genuinely uses distinct mathematical logic/algorithms with zero shared helpers or copy-pasted code from the primary verifier.
   - Check whether default / `--check` mode is unconditionally read-only and rejects empty/null/tampered certificates, manifests, receipts, unlisted files/dirs, or symlinks.
3. **Mutation Testing & Crash Accounting:**
   - Inspect every semantic mutant: do they mutate real mathematical/algorithmic logic (never assertions)?
   - Check whether unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, etc.) could EVER be miscounted as semantic kills instead of crashes.
   - Check whether the mutation suite verifies kills on BOTH the primary verifier AND the independent oracle.
4. **Prose, Attribution, & Hygiene:**
   - Check literature attribution, notation consistency, and absence of host paths, residual internal tracking tokens, or unsupported claims.

## Output Format (Mandatory)
Start your final response with one exact verdict line:
`VERDICT: PASS | P0:<n> | P1:<n> | P2:<n>`
or
`VERDICT: PASS_WITH_FIXES | P0:0 | P1:<n> | P2:<n>`
or
`VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`

Follow with:
- A brief statement of method & execution limits (what you checked directly vs statically).
- `## P0` (critical mathematical, soundness, or self-containment blockers; explicit file:line, counterexample, and exact repair).
- `## P1` (material verification, independence, mutation, proof-precision, or attribution defects; explicit file:line and exact repair).
- `## P2` (minor hygiene, notation, or polish items).

Be completely honest, rigorous, and adversarial. Never wave through a defect; never invent a defect where none exists.
