# OPUS-70B-POLISH: Close All 12 P1 + 6 P2 Items from Independent Adversarial Audit (`LPI-441` Hodge Theory & Grothendieck's Motives Bridge)

## Working Directory & Primary Sources
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence`
- Full independent audit report (MUST read in full, lines 1-172):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence/AUDIT_OPUS70_VERDICT.md`
  (Note: inside the blinded audit snapshot, `OPUS70_HODGE_MOTIVES_REPORT.md` was aliased as `STUDY_REPORT.md`. Every citation to `STUDY_REPORT.md` applies to `OPUS70_HODGE_MOTIVES_REPORT.md`.)
- Existing study bundle files to update cleanly in place:
  1. `MANUSCRIPT.md`
  2. `OPUS70_HODGE_MOTIVES_REPORT.md`
  3. `verify_hodge_motives_bridge.py`
  4. `mutate_hodge_motives_bridge.py`
  5. `run_r4.py`
  6. `R4_RECEIPT.json` and `SHA256SUMS.txt` (regenerated ONLY via `run_r4.py --write --jobs 4`)

## Mission
The independent adversarial audit returned **`VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 12 | P2: 6`**: Theorems 3, 4, 5, 6, 7, and 8 survived!
Your job is to **independently verify and close EVERY SINGLE ONE of the 12 P1 findings (`P1-01..P1-12`) and ALL 6 P2 findings (`P2-01..P2-06`)** so the study achieves a clean **`VERDICT: PASS | P0: 0 | P1: 0 | P2: 0`** on the blinded delta re-audit and is immediately shippable to `Foundation-0/math0`.

## Mandatory Item-by-Item Closure Checklist
Read `AUDIT_OPUS70_VERDICT.md` completely and resolve all 18 items rigorously:

### P1 Mathematical, Scope, Provenance & Mutation Closures (`P1-01` .. `P1-12`)
1. **`P1-01` (Fibre bound & quantifiers — `MANUSCRIPT.md` & `OPUS70_HODGE_MOTIVES_REPORT.md`):**
   - Replace "all" by the larger-degree sign for each positive $m$, explicitly specify the étale cover $\tilde{X}$, put the bound $24$ strictly on the smooth K3 fibre / primitive generator, and put $24|\ell(\pi^* f_1)|$ on the selected divisors.
   - Update any proposed numerical test (e.g. around line 230) to specify primitive integral generators and the exact integral divisor lattice used (avoiding false claims on multiples like $2F$ of degree $48$).
2. **`P1-02` (Unit normalization in Theorem 6):**
   - Put "unit vectors" explicitly in the statement of Theorem 6 (in both `MANUSCRIPT.md` and `OPUS70_HODGE_MOTIVES_REPORT.md`), closing the rescaled-vector counterexample ($|\langle x_i,x_j\rangle|=1/5$, $n=3>48/23$).
3. **`P1-03` (Scope of the SDP dual & self-contained all-degree certificate):**
   - Specify the sign-symmetrized three-point program, allowed averaging, and continuous orthogonally equivariant positive semidefinite kernels (or precise closure of the polynomial cone), noting why stabilizer invariance alone does not exclude discontinuous kernels like the diagonal indicator; cite Bachoc-Vallentin (`math/0608426`) and the continuous invariant kernel theorem (`1904.02538`).
   - Make the all-degree feasibility certificate 100% self-contained! Independently verify and implement in `verify_hodge_motives_bridge.py` (exact pure-stdlib `int`/`Fraction` bivariate polynomial arithmetic, zero floats) the all-degree bivariate nonnegativity certificate for $a \ge 5$, $d \in [a, a^2-2]$ (for $k=1,\dots,5$ signed sums + $k=6$ envelope bound bounding all $k \ge 6$ via $E(t^2+(1-t^2)V^2)^3$), and state the exact theorem/proof cleanly in `MANUSCRIPT.md`.
4. **`P1-04` (Gap count & arithmetic provenance):**
   - Read lines 75-95 of `AUDIT_OPUS70_VERDICT.md` carefully! Fix the exact gap count, explain/prove the arithmetic provenance of every entry in the table (zero unverified black-box external numbers), and make sure `MANUSCRIPT.md`, `OPUS70_HODGE_MOTIVES_REPORT.md`, and `verify_hodge_motives_bridge.py` agree 100% on the exact count and derivation.
5. **`P1-05` (Quantify finite transport in Theorem 7):**
   - Require the finite inclusion/bound quantifier explicitly in the theorem statement (matching $\min \operatorname{pos}(P,Q) \ge -r \iff w_Q \ge w_P - r$ in a common splitting).
6. **`P1-06` (Zero requires a base value in Theorem 7):**
   - Explicitly add the base-value hypothesis (so continuity/vanishing across genuine jumps is exact and not vacuously or falsely claimed). Update `verify_hodge_motives_bridge.py` (`L792-802`) accordingly.
7. **`P1-07` (Retain similitude hypothesis in Theorem 8):**
   - Require $S(\phi x, \phi y) = q S(x,y)$ in BOTH branches, then assume definiteness or preservation of the relevant structure explicitly.
8. **`P1-08` (Restrict Rost decomposition):**
   - Restrict the Rost motive decomposition cleanly in accordance with Nikolenko-Semenov-Zainoulline Theorem 1.1 (`arxiv:math/0502382`), updating `MANUSCRIPT.md` and references.
9. **`P1-09` (Narrow the why-peel):**
   - Explicitly distinguish inverse Lefschetz on divisor classes from the symmetrized composition / associative Jordan product on endomorphisms (and avoid overstating blindness beyond the restricted cubic data).
10. **`P1-10` (Close Hessian formula mutation survivor at `verify_hodge_motives_bridge.py:529-534`):**
    - Add a check that distinguishes the true Hessian formula from the erroneous sum of two rank-one matrices on $\ell(E)=0$ (e.g., evaluate on a point/direction where the erroneous formula disagrees with finite-difference / exact algebraic polarization of $-\mathrm{D}^2\log|N|$).
    - Add a dedicated regression mutant in `mutate_hodge_motives_bridge.py` reproducing this exact mutation and verify it is KILLED (not exception-only).
11. **`P1-11` (Close upper-table entry mutation survivor at `verify_hodge_motives_bridge.py:638-663`):**
    - Verify EVERY entry in the arithmetic upper table directly against its exact defining arithmetic bound/certificate (so decreasing the first entry or perturbing ANY entry immediately fails verification!).
    - Add a dedicated regression mutant in `mutate_hodge_motives_bridge.py` reproducing the first-entry decrement and verify it is KILLED.
12. **`P1-12` (Close exponential quadratic term mutation survivor at `verify_hodge_motives_bridge.py:762-772`):**
    - Explicitly check $\mathrm{act}(z,v) = v + z N v + \frac{1}{2} z^2 N^2 v + \dots$ (e.g. group law $\mathrm{act}(z_1, \mathrm{act}(z_2, v)) = \mathrm{act}(z_1+z_2, v)$ AND direct comparison on a vector with $N^2 v \neq 0$!).
    - Add a dedicated regression mutant in `mutate_hodge_motives_bridge.py` perturbing the quadratic term coefficient and verify it is KILLED.

### P2 Precision, Reproducibility & Novelty Closures (`P2-01` .. `P2-06`)
13. **`P2-01` (Pin descent & cover references):** Cite Garibaldi-Petersson-Racine Remark 12.5 for reduction over number fields, name Lazić-Oguiso-Peternell Proposition 2.2(ii), and insert the ample-pullback and face-normalization arguments clearly (plus smooth projective assumption traveling with the shorthand in `OPUS70_HODGE_MOTIVES_REPORT.md`).
14. **`P2-02` (Signs & conventions):** Use $-\mathrm{D}^2\log|N|$ on $N \neq 0$; explicitly state the index equivalence with $N > 0$ (or orient the cubic form first).
15. **`P2-03` (Make Theorem 5 witness 100% reproducible from text):** Explicitly specify the cyclic slot placement (`23, 31, 12`), oriented octonion basis / Cayley-Dickson doubling convention, define $G_9$ or cite Glennie (1966), specify the invertible Tate target for the abstract category, and limit "not Hodge-theoretic" strictly to dependence on the 20 restricted cubic numbers.
16. **`P2-04` (Conventions for filtrations and polarization):** Specify the index reversal on $W$ and align all filtration/polarization conventions across `MANUSCRIPT.md` and `OPUS70_HODGE_MOTIVES_REPORT.md`.
17. **`P2-05` (Calibrate novelty):** Check lines 128-135 of `AUDIT_OPUS70_VERDICT.md`, cite the Looijenga-Lunts reference properly, and calibrate `N0`/`N1_prov` tags honestly throughout `MANUSCRIPT.md` and `OPUS70_HODGE_MOTIVES_REPORT.md`.
18. **`P2-06` (Report dependency status together):** List all external corpus dependencies together in one transparent table in both `MANUSCRIPT.md` and `OPUS70_HODGE_MOTIVES_REPORT.md` (equiangular theorem/table status — now self-contained if proved internally, Door 5 classification, and the $F_4$ / $G_8$ unit inequality status).

## Strict Engineering & Hygiene Rules
- **Pure Python stdlib ONLY** (`int`, `fractions.Fraction`, etc.) — ZERO third-party dependencies, ZERO `float`s in any exact certificate, ZERO bare `assert`s.
- **Zero leaks / clean-room neutrality:** ZERO `/home/` paths, ZERO model/vendor/tier/CLI names, ZERO internal tracking IDs (`LPI-*`, `OPUS-*`, `ASTRA-*`, `EXP-*`, `AUDIT-*`) inside `MANUSCRIPT.md`, `verify_hodge_motives_bridge.py`, `mutate_hodge_motives_bridge.py`, or `run_r4.py`.
- **Zero embedded 64-hex SHA-256 digests** inside `MANUSCRIPT.md` or `OPUS70_HODGE_MOTIVES_REPORT.md` (so `SHA256SUMS.txt` has zero circularity and delta snapshots remain clean).
- **Mandatory R4 verification before finishing:**
  1. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 4`
  2. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 4`
  3. Run `sha256sum -c SHA256SUMS.txt` (MUST be 100% OK)
  4. Verify `find . -name "__pycache__" -o -name "*.pyc"` returns empty (`PYCACHE=0`).
  5. Confirm ALL mutants (previous 128 + new regression mutants for `P1-10`, `P1-11`, `P1-12` + any new checks, total `>= 131`) are **100% KILLED, 0 survivors, 0 misattributed, 0 exception-only**.

## Deliverable
Write a compact receipt at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence/REPAIR_OPUS70B_RECEIPT.md` (`<= 55` lines) containing:
- Exact table mapping all `18` items (`P1-01..P1-12`, `P2-01..P2-06`) -> concrete file:line edit -> verifier check / mutant ID.
- Exact `run_r4.py --check --jobs 4` summary (check count, mutant count, 3-mode parity hash, `0` survivors, `0` misattributed, `0` pycache).
- Exact `sha256sum -c SHA256SUMS.txt` pass line.
