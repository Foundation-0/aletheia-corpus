# Independent Adversarial Mathematical & Verification Audit

You are performing a blinded, strictly read-only adversarial audit of the self-contained mathematical study bundle located in your current working directory (covering binary Witt-carry minimum length bounds `L_2^* in [13, 28]`, exact minimum `28` when one mode has dimension `3`, global-union separation in `28 x 28 x 28` and universal prime-cube separation, and 7-label projector extension / mod-4 Outcome II trace obstruction).

## Audit Scope
Read EVERY file in this directory in full (manuscript, README, primary verifier, independent checker, mutation suite, orchestrator, certificates, receipts, and SHA-256 manifest). You do NOT have write permissions and must not modify any file.

## Adversarial Checklist
1. **Self-Contained Mathematical Proofs & Bounds:**
   - Re-derive every theorem, lemma, connected-span bound, exhaustive `L <= 12` lift vanishing argument (`38,813` simultaneous lifts), exact minimum `28` proof when one binary mode has dimension `3` (forcing remaining dimensions `>= 7`), incomparable binary tensors in `28 x 28 x 28` (weight `541` vs weight `396`), universal prime-cube separation theorem, and 7-label 4-anchor/5-anchor/mod-4 Seidel trace obstruction (`tr = 20475 == 3 mod 4`).
   - Hunt relentlessly for hidden assumptions, edge cases, misstated quantifiers, off-by-one bounds, unproved bridges, or overclaimed scope (checking that the unrestricted gap `L_2^* in [13, 28]` is honestly marked open!).
2. **Exact-Arithmetic Verification & Genuine Independence:**
   - Verify that both the primary verifier and independent checker use genuinely distinct mathematical algorithms with zero shared code or copied helpers, exact integer/rational arithmetic only (zero floats, zero bare `assert`s), and recompute every headline numeral and witness live from scratch (zero typed-in lookup results!).
   - Check unconditional read-only purity in default / `--check` mode, tamper refusal on `--write`, strict receipt/manifest/unlisted-directory/symlink checks, and both relative and absolute `--root` handling.
3. **Mutation Testing & Crash Accounting:**
   - Verify that all 36 mutants mutate genuine mathematical/algorithmic logic (never assertions, not miscounted certificate edits), that BOTH primary verifier and independent checker are required to kill all semantic mutants, and that unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`) can NEVER count as semantic kills (`crash_as_kill == 0`).
4. **Prose, Attribution, & Hygiene:**
   - Check accuracy of literature attribution, notation consistency, prose-to-code alignment, and absence of host paths or residual internal tracking tokens.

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
