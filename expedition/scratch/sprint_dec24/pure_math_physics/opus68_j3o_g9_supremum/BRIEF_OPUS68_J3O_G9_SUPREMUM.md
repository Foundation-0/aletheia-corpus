# Pure Mathematics Research Study: Exact Global Supremum of $\|G_9\|^2$ on the Albert Algebra $J_3(\mathbb{O})$

**Target problem (open conjecture from `sources/MANUSCRIPT.md` §1 & §6):**
Let $J_3(\mathbb{O})$ be the 27-dimensional exceptional Jordan algebra of Hermitian $3 \times 3$ octonion matrices with Jordan product $X \circ Y = \frac{1}{2}(XY + YX)$, inner product $\langle X, Y \rangle = \operatorname{tr}(X \circ Y)$, and automorphism group $F_4$. Let $G_9(A, B, C)$ be Glennie's degree-9 Jordan identity in McCrimmon's normalization ($\{x, y\} = xy + yx$, where $\langle G_8, C \rangle = 6 Q_8$, $\langle G_9, I \rangle = 6 Q_8$, $\langle G_9, A \rangle = 4 \operatorname{tr}(A) Q_8$, $\langle G_9, B \rangle = 4 \operatorname{tr}(B) Q_8$, $\langle G_9, C \rangle = 0$).

Restrict to traceless normalized triples $(A, B, C) \in J_3(\mathbb{O})^3$ satisfying:
$$\operatorname{tr}(A) = \operatorname{tr}(B) = \operatorname{tr}(C) = 0, \qquad \operatorname{tr}(A^2) = \operatorname{tr}(B^2) = \operatorname{tr}(C^2) = 2.$$
In `sources/MANUSCRIPT.md` (§1 and §6), it was proved that:
- $\sup |Q_8(A, B, C)| = \frac{4}{27}$,
- $\sup \langle G_9(A, B, C), I \rangle = \frac{8}{9}$,
- $\sup \|G_8(A, B, C)\|^2 = \frac{32}{81}$,
- and the exact algebraic lower bound holds:
  $$\sup \|G_9(A, B, C)\|^2 \ge v := \frac{50053 + 95489\sqrt{2329}}{6718464} \approx 0.6933616\ldots,$$
  with **equality left open as a numerical conjecture** (`sources/MANUSCRIPT.md` §1, §6, §11).

**Local read-only reference files are ALREADY staged in `./sources/`:**
- `sources/MANUSCRIPT.md` (the prior study defining exact octonion conventions, $F_4$-slice reduction, $Q_8$, $G_8$, $G_9$, and the lower bound $v$)
- `sources/verify_j3o_g9_mubs.py` (exact rational verifier for $J_3(\mathbb{O})$ conventions, $G_9$, and the $v$ lower-bound witness)

Work strictly offline from `./sources/` using pure CPU Python (`int`, `fractions.Fraction`, `math.isqrt`, `math.gcd`, `sympy` if needed for exploration, pure stdlib exact arithmetic for final verification). Do not use web fetch or network tools.

## Mathematical Objectives
1. **Step 1 — Read `./sources/MANUSCRIPT.md` (§2, §6, §7, §11) and `./sources/verify_j3o_g9_mubs.py` first** to lock down the exact normalization of $G_9(A, B, C)$, the inner product $\|G_9\|^2 = \operatorname{tr}(G_9^2)$, and the explicit witness achieving $v = (50053 + 95489\sqrt{2329})/6718464$.
2. **Step 2 — Resolve $\sup \|G_9(A, B, C)\|^2$ Rigorously (Proof OR Counterexample):**
   - **Test BOTH hypotheses thoroughly before committing:**
     - **Path A (Strict Refutation / New Higher Exact Bound):** Search across the full $F_4$-reduced slice of traceless norm-2 triples $(A, B, C)$ — including non-spin-1 spectra ($\operatorname{tr} X^3 \ne 0$, arbitrary traceless diagonal spectra $(d_1, d_2, -d_1-d_2)$ with $\sum d_i^2 = 2$), arbitrary $SU(3)$ colour-matrix orientations, and asymmetric triples $(A, B, C)$ — to check whether ANY triple satisfies $\|G_9(A, B, C)\|^2 > v$! If a strictly larger maximum exists, find its exact algebraic value and prove whether it is the true global supremum (or certify the strict algebraic refutation of equality at $v$).
     - **Path B (Exact Proof of Global Supremum):** If $v$ (or a newly discovered higher exact algebraic number $v^*$) IS the true global supremum over all traceless norm-2 triples in $J_3(\mathbb{O})$:
       - Use $F_4$-orbit reduction (as in §2 of `sources/MANUSCRIPT.md`: diagonalize $A$, fix $B$ in the reduced slice, decompose $C$ into $H_3(\mathbb{C}) \oplus \mathbb{C}^3_{\text{colour}}$) to write $\|G_9(A, B, C)\|^2$ explicitly as an exact polynomial in the slice coordinates.
       - Notice that $G_9(A, B, C)$ has fixed multidegree in $(A, B, C)$ (check its exact multidegree $(d_A, d_B, d_C)$ from §6!). In particular, if $G_9$ is low-degree or quadratic/cubic in one of the arguments, exploit operator norm / spectral bounds, Cauchy–Schwarz, $SU(3)$ representation decomposition, and exact rational Sum-of-Squares (SOS) / Sturm / discriminant certificates to prove the EXACT global upper bound $\|G_9(A, B, C)\|^2 \le v^*$ with zero numerical gaps!
       - Also determine the exact equality locus (the $F_4$-orbit(s) of maximizers and their stabilizer order) AND check the spin-1 restricted supremum ($\operatorname{tr} X^3 = 0$) vs the general traceless norm-2 supremum!
3. **Step 3 — Optional Bonus Companion (if Step 2 finishes cleanly with headroom):**
   - Investigate the second open problem in `sources/MANUSCRIPT.md` §11: the global algebraic structure of the 12-dimensional space of fourth frames unbiased to a fixed maximal triple in $\mathbb{O}P^2$ (is it a single smooth component, what is its exact defining ideal / dimension / $F_4$-stabilizer action, and can it be explicitly parameterized over a quadratic extension?), or exact upper/lower structure on maximal unbiased frame sets in $J_3(\mathbb{O})$.
4. **Honesty & Novelty Discipline:**
   - Tag every theorem/lemma honestly (`N0` prior result in `sources/MANUSCRIPT.md` / McCrimmon; `N1` computational/structural refinement; `N2_provisional` genuinely new proof or refutation of the global supremum of $\|G_9\|^2$ or moduli structure).
   - Never claim a numerical optimization maximum as a proof; every upper bound must be certified by exact algebraic identities (rational SOS, exact rational Cauchy–Schwarz/Schur/eigenvalue bounds, Sturm root isolation, or exact resultant/discriminant checks).

## Deliverables & Exact Verification Standard
Deliver inside your working directory (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum`):
1. `MANUSCRIPT.md`: Complete, self-contained mathematical manuscript with exact normalizations, full proofs, equality locus, honest novelty tags, and clear limits.
2. `OPUS68_J3O_G9_SUPREMUM_REPORT.md`: Concise executive summary (`<= 80` lines) with exact verdict, theorem statements, novelty tags, exact verification counts, and limits.
3. `verify_j3o_g9_supremum.py`: Standalone pure-Python exact verifier (`int`, `fractions.Fraction`, `math.isqrt`, `math.gcd` ONLY; **ZERO floats, ZERO complex literals, ZERO bare `assert` statements, ZERO `/` true-division**). Independently verifies every algebraic identity, SOS decomposition, polynomial certificate, extremal witness, derivative/stationarity check, and completeness ledger. Must implement strict `argparse` rejecting unknown/duplicate flags with exit code 2.
4. `mutate_j3o_g9_supremum.py`: Read-only-sandbox-safe negative-control test suite that checks EVERY verification rule, operand binding, completeness ledger, and CLI flag regression without writing any files to CWD or `/tmp`, achieving `100%` detection (`0` survivors, `0` misattributed).
5. `run_r4.py` + `R4_RECEIPT.json` + `SHA256SUMS.txt`: Three-mode R4 parity harness (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout & JSON, empty stderr, AST linter enforcing zero floats/asserts/true-division across all exact `.py` files, `--check` read-only verification mode and `--write` opt-in, strict `argparse`).

## Strict Hygiene Rules
- Pure CPU, pure Python stdlib for final verification scripts (`PYTHONDONTWRITEBYTECODE=1`, leave zero `__pycache__`).
- Zero internal tracking IDs and zero absolute user home paths inside `MANUSCRIPT.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, and `run_r4.py`.
- Do not modify anything inside `./sources/` or outside your working directory.
- Before exiting, verify `python3 -I -B run_r4.py --check` returns 0 and `sha256sum -c SHA256SUMS.txt` returns 0.
