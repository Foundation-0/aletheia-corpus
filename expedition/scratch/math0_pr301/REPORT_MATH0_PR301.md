# PR 301 technical audit

## Status and scope

This is a partial audit, not the requested zero-skim proof audit. The complete diff and the eight head-version files were downloaded with gh. The new Lean module and certificate verifier were inspected, but the complete dependency tree was not independently replayed or audited. The mathematical proof's correctness and the global optimality argument are not independently established here. No GitHub changes were made. Snapshot: 7f6d4fa2cfc3b821d74cb5600c6070faa2f46bc5.

PR [301](https://github.com/Foundation-0/math0/pull/301), by orda-aska, is open, titled "abc-improved v2: certificate-driven constants (inner exponent 75 at n = 0)", base main, head bayan/gifted-feynman-7llype. Created 2026-12-21 18:27:20 UTC; updated 18:38:53 UTC. Metadata reports no comments or reviews, two commits, and three successful CodeQL checks. Those checks do not establish the Lean package build. The PR reports that the package workflow is disabled.

## File inventory

All paths below are under studies/abc-improved. Head files are retained under snapshot/ and the full diff is pr301.diff.

| File | Change and purpose |
| --- | --- |
| CHANGELOG.md | Records tuned constants, claimed verification, limits and prospects. |
| README.md | Describes the module and certificate verifier. |
| VERIFICATION_RECEIPT.md | Reports local sharp and consequences runs, axioms and disabled workflow. |
| lean/AbcImproved.lean | Imports Tuned and exports selected declarations. |
| lean/AbcImproved/Tuned.lean | Adds height and rational abc statements, arithmetic certificates, axiom guards. |
| scripts/Audit-sharp.lean | Adds two tuned theorem axiom reports. |
| scripts/check-package.sh | Adds Tuned to kernel replay and updates expected report count. |
| scripts/verify_tuned_certificates.py | Integer checks for the table, box search and outside-box floor argument. |

## Statement and mathematical substance

For n a natural number and positive coprime naturals a, b with a + b = c, the stated Lean endpoint bounds c by exp(2^(2^e(n))) times radical(a*b*c)^(1 + 1/(n+1)). Here radical is the product of distinct prime divisors. The table of e for n=0 through 12 is 75, 87, 99, 111, 123, 135, 147, 158, 170, 182, 193, 205, 216; thereafter it uses floor(23n/2)+84. At n=0 the exponent of the radical is 2. This is a universal theorem statement, not a single numerical example, and positive a,b with gcd 1 and a+b=c are nonempty, for example 1+1=2. For arbitrary positive epsilon, choosing n with 1/(n+1) <= epsilon would provide the usual shape of the abc bound, assuming the Lean theorem and dependencies are sound; that corollary was not independently formalized here.

The construction tunes an existing proof. Set D=16d(l+3), j=u+8d+1, r=bD, m=2^l. The certificate requires a room inequality for all A >= 512, a slope inequality (bDj+48(D+j)+2)(t+2) <= bD^2, a bound on 64(r+m+D+j), and an exact power-of-two threshold inequality. A tighter height inequality uses error (48(D+j)+2)h/r instead of 96Dh/r. A logarithmic inequality for x=a/c is exponentiated. The reported gain is in the constant, using the existing auxiliary count and 211815584 range constant, not an independent derivation of those foundations. The theorem's standard Lean axioms, if independently confirmed, are distinct from an assumed abc axiom. Kernel verification does not by itself settle whether the formalized statement matches every intended informal claim.

## Verification and limitations

A text scan of all downloaded changed files found no Lean sorry, admit, custom axiom declaration, or native_decide. Tuned imports AbcImproved.Rational; the facade imports Rational, Comparison and Tuned. Tuned guards the #print axioms output for the two endpoints. The PR receipt reports propext, Classical.choice and Quot.sound only for each endpoint and reports successful local build and leanchecker replay. These are author-reported results; I did not independently run Lean or audit all transitive dependencies. A text scan is not a substitute for kernel replay or transitive axiom inspection.

I ran the shipped Python verifier from the snapshot under python3 -I -B, python3 -I -O -B and python3 -I -B -W error: all printed PASS. It contains no bare assert. It checks the Lean table text, arithmetic side conditions, least exponent for each tuple, best exponent in the specified d <= 96, b <= 256 box, and an arithmetic outside-box lower bound for t=0. Its exhaustiveness depends on the monotonicity and reduction reasoning in the script, which was not independently proved here. It is not a Lean proof of optimality. Its checks are correlated with the implementation and do not independently validate the analytic height theorem.

## Review recommendations

1. Restore or run the package workflow on this exact head and publish logs for the sharp build, kernel replay and axiom reports. Distinguish CodeQL success from mathematical CI.
2. State prominently that the optimization claim beyond a fixed tuple is supported by the Python search and its monotonicity argument, while the Lean endpoints certify the displayed bounds. Formalize or independently review the reduction from all tuples to the search box and the residue-class room test.
3. Add a small non-vacuity example for the endpoint and document the exact upstream revision and complete transitive dependency audit. Avoid representing the scan or the author receipt as independent replay.
4. Consider factoring the repeated logarithmic reduction into a parameterized shared lemma, as the PR itself suggests, and add verifier negative controls that perturb table entries and numerical conditions.

## Convergence and unresolved questions

The bare operators evidenced here are integer floor, powers, logarithmic height, radical, auxiliary polynomial degree and valuations, plus exact integer certificates. A precise theorem-by-theorem mapping to the public LPI-262 through LPI-265 invariants was not established: those identifiers were not located in the local checkout by the search performed. No correspondence is asserted. Relationships to Szpiro, Frey curves, modular forms, psi-power amplification, and Mahler-Mason were not independently traced, and no inference about them should be drawn from this audit. Novelty classification N0/N1/N2 was not assigned because the relevant definitions and full literature comparison were not established.
