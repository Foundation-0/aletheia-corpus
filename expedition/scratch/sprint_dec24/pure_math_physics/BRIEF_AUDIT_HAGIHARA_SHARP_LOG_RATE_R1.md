# Independent Blinded Audit — Sharp Logarithmic Rate & Positive-Octant Existence for Third-Order Linear Recurrences

You are an independent adversarial referee auditing the self-contained mathematical and verification bundle in the current working directory. You are running in read-only mode (no file writes, no shell execution if disabled). Inspect EVERY file in the bundle thoroughly.

## Audit Scope
1. **Mathematical rigor & completeness (`MANUSCRIPT.md` + `README.md`):**
   - Independently re-derive the 3-variable telescoping system `(x, y, z)`, exact forward/inverse matrices (`M_{inv} M_{fwd} = I`), positive-octant preservation under the inverse map, nested-cone existence of an ultimately positive tail solution when `Q > 0`, negative-`V` exclusion, necessity of `B(n-1)`, exact Lyapunov identity `X + Y/h + Z/h^2 = (1 - h) L - (b/h) x`, `h_n / h_{n+1}` update error, AND especially the passage from `\log L_n` to `\log x_n = \log(3^n f_n)` yielding `\log(3^n f_n) ~ -(\kappa^{1/3}/(1 - j/3)) n^{1 - j/3}` for `j \in \{1, 2\}`!
   - Check EVERY inequality, index convention, hypothesis (`a_n ~ \kappa / n^j`, `b_n = O(a_n)`, `Q(n) > 0`, etc.), and edge case for hidden gaps, unstated assumptions, symbol clashes, or overclaiming.
2. **Verification & oracle independence (all `.py` files + `.json` certificates/receipts):**
   - Check whether the primary verifier and independent oracle derive the claimed identities and rational brackets from first principles using genuinely independent algorithms (zero self-comparisons of typed expressions, zero shared helper imports, zero floating-point shortcuts or hidden float casts like `int ** negative` or `int / int`).
   - Check whether the mutation suite separates source-logic `semantic_mutants` cleanly from `certificate_mutants`, whether every source-logic mutant is genuinely killed by mathematical rejection in BOTH primary and oracle (NOT by stored digest mismatch!), and whether crash controls (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError`) are injected inside the active verification scope verifying `crash_as_kill == 0`.
   - Check manifest/hygiene guards: binary manifest read (CRLF rejection), symlinked `--root` rejection before `.resolve()`, `TMPDIR`-inside-root guard, unlisted files/dirs/dangling symlinks, Python version/platform requirements, and zero internal tracking strings/prefixes in public code or prose.
3. **Honest execution reporting:**
   - Clearly list which files you read, which derivations you verified by hand vs statically, and what you could not execute without shell access.

## Required Output Format
Start your final response with this exact single header line:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`
Followed by concise sections:
- `## Method and execution limits`
- `## P0` (mathematical errors, false theorems, vacuous/tautological verification, or broken guarantees; write `None.` if 0)
- `## P1` (material mathematical proof/scope gaps, weak mutants, self-comparisons, or verifier/oracle defects)
- `## P2` (minor hygiene, portability, edge-case hardening, or notation polish)
