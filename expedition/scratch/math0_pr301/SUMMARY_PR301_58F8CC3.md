# PR 301 receipt: 58f8cc3

- Point 2: The 75 floor at n = 0 is scoped to the six certificate conditions, not all proofs. The docstring explains the residue reduction and cutoff and cites the independent Lean floor proof.
- Point 3: `endpoint_certificate` verifies the joint conditions for (12, 981, 1, 9, 19, 75), with product 19616883228635332608000 between 2^74 and 2^75; an example applies `abc_quadratic` to 1 + 8 = 9.
- The proved upper slope is 23/2 via the v1 fallback for n >= 13; 235/21 is a necessary certificate slope, whose attainability remains open. @orda-aska says points 2 and 3 are answered.
- Also added `StableLevel.lean` and an integer verifier, with package replay and axiom audit updates. This proves no abc bound.
- Point 1 decision: whether to enable the manually disabled `Verify abc-improved package` workflow in repository Actions settings so it can be dispatched. No Actions setting was changed. The comment reports 92 of 106 workflows disabled manually.
- The recorded local sharp package run at 58f8cc3 exited 0, with 19,451 jobs, 12 modules replayed and eight axiom reports. This is a reported local result, not a GitHub Actions check.
- PR head is 58f8cc3. The three listed CodeQL checks completed successfully; no package verification check appears in the rollup. Mergeability is MERGEABLE and review decision is REVIEW_REQUIRED.
