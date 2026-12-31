# Independent Adversarial Mathematical & Verification Audit

You are performing a blinded, strictly read-only adversarial audit of the self-contained mathematical study bundle located in your current working directory (covering quantum distance-4 shadow/projector bounds, including lengths 21 and 25, and classical constant-weight / binary code bounds such as A(18,6)).

## Audit Scope
Read EVERY file in this directory in full (manuscript, README, primary verifier, independent oracle, mutation suite, orchestrator, certificates, receipts, and SHA-256 manifest). You do NOT have write permissions and must not modify any file.

## Adversarial Checklist
1. **Self-Contained Mathematical Proofs (Quantum & Classical):**
   - Re-derive every theorem and proof step in the manuscript from first principles: quantum distance-4 detection, reduced-projector shadow inequality, unit weight-two moments, paired operator contradiction, length-21 and length-25 tangent/floor bounds (including the tangent 29/50 floor +42,876 at rank 7,934,894), classical orbit normalization, permutation symmetry, signed compressions, distance caps, and contracted duals.
   - Hunt relentlessly for hidden gaps, unproved bridges, sign/factor errors, misstated quantifiers, or overclaimed generality.
2. **Exact-Arithmetic Verification & Genuine Independence:**
   - Verify that both the primary verifier and independent oracle use genuinely distinct mathematical algorithms with zero shared code or copied helpers, exact integer/rational arithmetic only (zero floats, zero bare `assert`s), and bind every certificate filename, theorem, level, identifier, Gram block, PSD block, and orbit slack live from scratch.
   - Verify unconditional read-only purity in default / `--check` mode and strict canonical receipt/manifest tamper refusal (including locally resealed component tampering, unlisted files/dirs, and symlinks).
3. **Mutation Testing & Crash Accounting:**
   - Inspect whether ALL registered mutants mutate genuine mathematical/certificate/binding semantics, whether BOTH primary and independent oracle paths are required to kill every registered mutant, and whether unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`) can EVER be misclassified as semantic kills (`crash_as_kill == 0`).
4. **Literature Attribution & Hygiene:**
   - Check accuracy of all citations, endpoint tables, prose-to-code alignment, and absence of host paths or residual internal tracking tokens.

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
