# Independent Blinded Audit — Exact $q^2$ Periodic States & Two-Smith-Factor Return Law for the Greedy Metallic Clock

You are an independent adversarial referee auditing the self-contained mathematical and verification bundle in the current working directory. You are running in read-only mode (no file writes, no shell execution if disabled). Inspect EVERY file in the bundle thoroughly.

## Audit Scope
1. **Mathematical rigor & completeness (`MANUSCRIPT.md` + `README.md`):**
   - Independently re-derive the quadratic-field setup ($\beta^2 = m\beta + 1$, $m \ge 1$, $\bar{\beta} = -1/\beta = m - \beta$, $c = 1/\beta$), the exact conjugate-domain characterization $D_m$ of purely periodic points in $q^{-1}\mathbb{Z}[\beta] \cap [0, 1)$, ALL boundary inequalities ($<$ vs $\le$), bijectivity of $T$ on $D_m \cap q^{-1}\mathbb{Z}[\beta]$, eventual entry of every transient orbit into $D_m$, the exact cardinality $|D_m \cap q^{-1}\mathbb{Z}[\beta]| = q^2$ for every $m \ge 1, q \ge 1$, AND the exact two-Smith-factor return count of $M^n - I$ (including odd vs even $n$, fixed-point / boundary points, and rational sublattice specialization $g_n = \gcd(U_n, U_{n-1} - 1)$).
   - Check EVERY proof step, boundary case ($x=0, x=c, y=1, y=-\beta, y=1-\beta$), hypothesis, citation/attribution, and scope claim for hidden gaps, symbol clashes, or overclaiming.
2. **Verification & oracle independence (all `.py` files + `.json` certificates/receipts):**
   - Verify whether `verify_eim1_smith.py` and `independent_oracle.py` derive the exact quadratic inequalities, domain lattice counts, orbits, and Smith normal forms from first principles using genuinely independent algorithms (zero self-comparisons, zero shared helper imports, zero floating-point shortcuts or hidden float casts).
   - Verify whether `mutate_eim1_smith.py` tests paired source-logic mutants via genuine live mathematical check rejection in BOTH engines (distinct from stored-certificate digest mismatch!), separates `certificate_mutants`, and injects exception crash controls (including `OSError`) inside the active verification scope verifying `crash_as_kill == 0`.
   - Verify manifest/hygiene guards: binary manifest read (CRLF rejection), symlinked `--root` rejection before `.resolve()` across entrypoints, `TMPDIR`-inside-root guard, unlisted files/dirs/dangling symlinks, Python version/platform checks, and zero internal tracking strings/prefixes in public code or prose.
3. **Honest execution reporting:**
   - Clearly list which files you read, which steps you re-derived by hand vs inspected statically, and what you could not execute without shell access.

## Required Output Format
Start your final response with this exact single header line:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`
Followed by concise sections:
- `## Method and execution limits`
- `## P0` (mathematical errors, false theorems, vacuous/tautological verification, or broken guarantees; write `None.` if 0)
- `## P1` (material mathematical proof/scope gaps, weak mutants, self-comparisons, or verifier/oracle defects)
- `## P2` (minor hygiene, portability, edge-case hardening, or notation polish)
