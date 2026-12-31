# Independent Adversarial Mathematical & Verification Audit

You are performing a blinded, strictly read-only adversarial audit of the self-contained mathematical study bundle located in your current working directory (covering Vector 1 non-exchangeable Seidel/SDP constraints, Vector 2 biextension/filtered-flag classes & Target 2C positivity tails, and Vector 3 Coxeter/G2/27-normal Hessian & determinant-640 obstructions).

## Audit Scope
Read EVERY file in this directory in full (manuscript, study report, README, primary verifier, independent checker, mutation suite, orchestrator, certificates, receipts, and SHA-256 manifest). You do NOT have write permissions and must not modify any file.

## Adversarial Checklist
1. **Self-Contained Mathematical Rigor & Scope Honesty:**
   - Re-derive every theorem, lemma, obstruction, positivity-tail argument, Target 2A filtered semilinear isomorphism/frame recovery, Target 2C flag tables & background matrices, Target 3B associative evaluation / unimodular prime-5 denominator scope, and Vector 3 polar orbits / 27 normals / Hessians / determinant 640 directly from the manuscript and bundle data.
   - Verify there is ZERO contradiction between Vector 1 trace-saturation forcing Seidel signs and the PARTIAL status / open moment-matrix witness (and verify Tier 1/2/3 realizability statements are completely honest).
   - Hunt relentlessly for hidden assumptions, undefined symbols, inaccurate terminology, unproved bridges, or overstated scope.
2. **100% Live Exact-Arithmetic Recomputation & Genuine Independence:**
   - Verify that EVERY headline numeral and certificate entry in the bundle (especially Target 2C and Vector 3!) is genuinely reconstructed LIVE from exact inputs in BOTH the primary verifier and the independent checker — ZERO typed-in lookup results, ZERO floats, ZERO bare `assert`s!
   - Inspect whether `independent_checks.py` genuinely uses distinct mathematical algorithms with zero shared code or copied helper modules from `verify_hg_r4.py`.
   - Verify unconditional read-only purity in `--check` mode, tamper refusal before `--write`, relative `--root` support, and strict rejection of unlisted files, extra directories, and symbolic links.
3. **Mutation Testing & Crash Accounting:**
   - Verify that source-logic mathematical mutants mutate genuine mathematical formulas/logic (never assertions), exercise BOTH verifiers, keep semantic kills cleanly separated from expected refusals, and NEVER miscount unexpected crashes (checking both stdout and stderr, with `crash_as_kill == 0` and explicit exception controls).
   - Verify direct `--check` tamper probes cover certificate, receipt, manifest, prose, source, and directory tampering, and match documentation 1-to-1.
4. **Prose, Attribution, & Hygiene:**
   - Check accuracy of citations, completeness of Erratum C (both cubic tables & slot conjugation preserving Hessian ranks), notation definitions, and absence of host paths or residual internal tracking identifiers.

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
