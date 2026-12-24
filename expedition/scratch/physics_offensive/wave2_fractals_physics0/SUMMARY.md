# Wave 2 mathematical physics results · 16 December 2026

Both public PRs were open at verification. Each changes only its own six-file study. Each title, body, head SHA and file list was read back from GitHub and matched to the local audit. The original seven fractals PRs and one physics0 PR had no overlapping branch or path. The pre-push inventories repeat this check. Both commits use Ahraz Arifuddin <shahid@askaconsult.com> for author and committer. Both studies are N0. No independent review or priority claim is implied.

## [Kerr threshold · fractals #68](https://github.com/Foundation-0/fractals/pull/68)

- Main `2d2836d2f902908e34cf9d825072ef0d4e71e827` to `e884cf35d9338bdbc856e576bc8192a76dca58d2` on `feat/kerr-superradiance-cubic-caustic`. GitHub tests on 18, 20 and 22 all succeeded.
- For $t=2\Omega_H$, the discriminant is $n^4(32n^2-27m^2t^2)$. The critical spin $24\sqrt6\,nm/(27m^2+32n^2)$ is admissible only if $27m^2>32n^2$. This fold and the golden unit example lie outside ordinary hydrogenic labels. The simulator can clip without a root.
- At extremality all reducible pairs are multiples of $(v^3,u(2v^2-u^2))$ with coprime signed numerator and positive denominator and positive second component. Modulo 9 the cofactor cannot split. The paper treats rational $t$, rational $s=\sqrt{1-\chi^2}$ with irrational $t$, and general quadratic possibilities separately. The unscaled golden factor is unique at extremality, not across all spins.
- For WALL-FRAC-04, the degree diagonal gives the ordered factorial count. A star and a cycle plus isolate have the same adjacency polynomial and total count but squared counts 20 and 16. No claim on the continuum estimator. WALL-FRAC-02 needs gas-specific cross-sections and apparatus calibration. No transfer asserted.

## [Bell and transport · physics0 #23](https://github.com/Foundation-0/physics0/pull/23)

- Main `a83b24953312f65c6359ff72f0113ddac48e6427` to `5ff682eea469690af5b11d76e0f07009ba3bd8e9` on `feat/pell-tsirelson-chandrasekhar-exact`. No GitHub checks were reported.
- Main already derives the gap, Schur test and PR obstruction. Here the converse gives all denominator equality cases. $L^2-2D^2=-1$ for the leg sum and hypotenuse. The inversion with $D$ first fails at 5. Rational angle deficit $4/D^2$ at unit visibility, PSD iff $|r|\le1$, PR principal minor $-1$. The Gram boundary and the CHSH violation threshold are distinct.
- Solve the discrete H-equation with the same measure used for moments. Zeroth defect is always zero. Conservative $a_1^2=4M_2$ is already exact for every full rule. Shifted $S_2$ misses by $1/3$, then vanishes. First missed mixed laws occur at orders $4n$ and $2n$, respectively. The positive errors are asymptotic to $\pi/(2\cdot16^n)$. For $0<w<1$ the full first moment decreases strictly to the continuum. The general albedo field need not be $\mathbb Q(\sqrt3)$. The continuum comparison uses analysis and the finite tests use exact rationals and quadratic arithmetic.
- WALL-PHYS0-07 concerns the CaB6 lattice, WALL-PHYS0-16 an independent galaxy calibration gauge. Neither gives the required half-space kernel. The Ising half-angle is an arithmetic coincidence here and the Darboux problem has a different operator. No cross-domain claim for these four.

## Replay and audit

The two `*-audit.txt` logs show 2,497 and 1,240 checks, byte-identical in the three requested modes plus the combined optimised warning-as-error mode. Both manifests passed. No cache directories or bare assertions. Each study rejected four corruptions and four code mutations under optimisation. In the initial Kerr trial a wrong power in the gcd survived. Eight full cube cancellation cases were added and the same mutation then failed. The final scan checked study contents, PR title and body, authorship, scope and commit message. The scan initially matched an ordinary lower-case recurrence subscript, which was spaced for clarity.

`crosscheck.py` imports neither verifier. It independently scaled the unnormalised Kerr root to an integer, derived the odd Pell coefficients from the ordinary recurrence and solved rational moment systems for both Gaussian families. All 69 checks passed, counted separately. The logs and publication records are retained here. No Lean, GPU or repository-wide build was run locally. The compact receipt records the final cleanup result.
