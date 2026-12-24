# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #352 (`LPI-129`)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #352** (whether every measurable subset $A \subset \mathbb{R}^2$ of infinite Lebesgue measure — or check the exact measure threshold in the verbatim statement! — contains the vertices of a triangle of area $1$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#352` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify EVERY exact quantifier (is it "there exists $c > 0$ such that every measurable $A \subset \mathbb{R}^2$ of measure $\ge c$ contains a triangle of area $1$"? Check Mauldin's $4\pi/\sqrt{3}$ / Steinhaus / unbounded vs bounded / compact / open cases and ALL forum notes in `falsification_trap_check`!).

## Step 2 — Mathematical Strategy (Open to BOTH Full Proof AND Full Disproof!)
- **Direction A (`DISPROOF_COUNTEREXAMPLE` — Full NO Solve!):**
  Can you construct for arbitrarily large $M > 0$ (or even infinite measure!) a measurable set $A \subset \mathbb{R}^2$ with $\mu(A) \ge M$ containing **NO** triangle of area $1$?!
  - Test carefully! Why does a disk of radius $r$ fail? Because for $r$ large it contains triangles of area $1$.
  - What about a **disjoint union of thin strips, annuli, parabolas, lattices, or narrow tubes**?
    - Example 1: One horizontal strip $\mathbb{R} \times [0, \varepsilon]$ has INFINITE measure and contains triangles of area 1 (base $2/\varepsilon$, height $\varepsilon$)!
    - Example 2: What about a **unbounded set whose projection / differences avoid area 1**? Wait: if $A$ has positive measure, by Steinhaus $A - A$ contains an open ball around $0$, so for ANY $x, y \in A$ with $y - x = v$, the third vertex $z \in A$ gives area $\frac{1}{2} |\det(v, z - x)| = 1$ iff $z$ lies on one of two parallel lines at distance $2/\|v\|$ from the line through $x, y$!
    - So $A$ avoids unit-area triangles iff for EVERY chord $v = y - x \in (A - A) \setminus \{0\}$, $A$ misses the two lines parallel to $v$ at distance $2/\|v\|$ from $x$!
    - Wait: if $A$ has finite measure $M$ and is bounded in a disk of radius $R$, can $A$ avoid ALL area-1 triangles while $\mu(A) \to \infty$?
      - Think about a union of $N$ tiny balls or thin curves, OR a **lattice of small disks** $\bigcup_{u \in \Lambda} B(u, \delta)$ where $\det(u_2 - u_1, u_3 - u_1)$ is ALWAYS an integer multiple of $D$ (e.g., $\Lambda = \sqrt{3}\mathbb{Z}^2$ has triangle areas $\frac{3}{2} k \in \{0, 1.5, 3, 4.5, \dots\}$ — avoiding $1$!! Wait: as long as $N$ stays bounded? NO! For a triangle of diameter $L$ in $\Lambda + B(0,\delta)$, the area perturbation is $O(L \delta)$! If $L \delta \ll 1$, all triangle areas stay within $0.4$ of $\frac{3}{2}\mathbb{Z}$ — so NO area-1 triangle can occur as long as $\operatorname{diam}(A) \cdot \delta < 1/4$!!
      - WAIT A SECOND!! CHECK THE MEASURE OF THAT!!
        In a disk of radius $R$, a lattice $\Lambda$ of spacing $s$ has $\sim R^2 / s^2$ points, each replaced by a disk of radius $\delta \approx c / R$!
        Wait: the total measure is $\sim (R^2 / s^2) \cdot \pi (c/R)^2 = \pi c^2 / s^2 = O(1)$!! The $R^2$ cancels $1/R^2$!!
        AHA!! THAT'S WHY THE PROBLEM IS SO DEEP!! Every trivial lattice-of-disks scaling caps $\mu(A) = O(1)$!
    - Can a **multi-scale / non-uniform / Cantor / fractal / Kakeya / Besicovitch / algebraic-curve / radial-spoke** construction break the $R^2 \cdot (1/R)^2 = O(1)$ barrier and achieve arbitrarily large measure $\mu(A) \to \infty$ with NO unit-area triangle?!
    - OR conversely (**Direction B — Full YES Proof!**): does a **Fourier / Cauchy–Schwarz / Radon transform / Fubini / projection / integral-geometry / Steinhaus–Weil / Riesz-rearrangement / Loomis–Whitney / bilinear operator** argument prove there exists a universal constant $c < \infty$ such that every measurable $A \subset \mathbb{R}^2$ with $\mu(A) \ge c$ contains a triangle of area $1$?!
    - Check carefully: for a fixed measurable $A$ of measure $M$, average the signed/unsigned indicator of area-1 triangles over **shear-invariant / $SL_2(\mathbb{R})$-invariant** measures! Notice area-1 triangles are an **$SL_2(\mathbb{R}) \ltimes \mathbb{R}^2$ orbit**!!
    - WAIT A SECOND!! Look at the $SL_2(\mathbb{R})$ action on $\mathbb{R}^2$!
      - Lebesgue measure $\mu(A)$ is **$SL_2(\mathbb{R})$-invariant**!
      - The area-1 triangle relation $\det(y-x, z-x) = \pm 2$ is **$SL_2(\mathbb{R})$-invariant**!
      - By Fubini over $x \in A$, translate $B_x = A - x$. We ask: does $B_x$ contain $u, v$ with $|\det(u, v)| = 2$?
      - In polar coordinates $(r, \theta)$, $|\det(u, v)| = r_1 r_2 |\sin(\theta_2 - \theta_1)| = 2$!
      - Wait: what happens when you fix $x \in A$ and look at the map $(u, v) \mapsto \det(u, v)$ on $B_x \times B_x$, OR apply **Mattila / Wolff / Greenleaf–Iosevich–Liu–Palsson / Fourier decay of the hyperbolic/symplectic surface $\{(u, v) \in \mathbb{R}^2 \times \mathbb{R}^2 : \det(u, v) = 2\}$**?!
      - CHECK THAT IMMEDIATELY!! Look at the bilinear operator $T(f, g)(t) = \int \int f(u) g(v) \delta(\det(u, v) - t) \, du \, dv$! For $f = g = \mathbf{1}_{B_x}$, $T(f, f)(t)$ is the **Radon/symplectic convolution** of $B_x$ with itself! Notice $t \mapsto T(f, f)(t)$ is a function of $t \in \mathbb{R}$ with $\int_{\mathbb{R}} T(f, f)(t) \, dt = \mu(B_x)^2 = M^2$!
      - WAIT A SECOND!! Check whether $T(\mathbf{1}_B, \mathbf{1}_B)(t)$ is CONTINUOUS in $t \ne 0$, AND what its $L^2$ / Fourier / Sobolev norm or lower bound at $t = 2$ is!! (Wait: if $B$ is a disk of radius $r$ with $\pi r^2 = M$, the max triangle area in $B$ is $\frac{3\sqrt{3}}{4} r^2 \approx 0.413 M$, so you need $M > \frac{4\pi}{3\sqrt{3}} \approx 2.418$ just for a disk!)
      - Check whether a sharp $L^2$ / Plancherel / Radon-transform / Loomis–Whitney / Erdos–Szekeres / shear-invariance proof gives a COMPLETE YES resolution — OR whether a Besicovitch/Nikodym/hyperbolic-lattice construction gives a COMPLETE NO counterexample!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_352/`.
- Check EVERY detail against the exact verbatim statement on `erdosproblems.com/352` and all known literature/forum comments!
- Only claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` if you have a COMPLETE, airtight, publication-grade proof (every measure-theoretic step, null-set issue, Fubini integrability, and constant explicitly verified!).
- Back up any algebraic/numerical bounds or explicit counterexample constructions with TWO independent zero-shared-code exact verifiers (`0` floats in exact rational parts, `3/3` R4 parity, `>=25` negative controls).
- **Honesty Rule:** If unresolved, set `STATUS=PARTIAL_UNSOLVED` and report exact proven partial classes and sharpest obstructions.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_352_receipt.txt`:
```
PROBLEM=#352
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=PROOF | COUNTEREXAMPLE | EXPLICIT_CONSTRUCTION | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
WITNESS_OR_PROOF_PATH=<path>
INDEPENDENT_ORACLE=PASS | FAIL | NA
NEGATIVE_CONTROLS=<K/K>
LEAN4_STATUS=VERIFIED_0_SORRY | NOT_ATTEMPTED | PARTIAL
R4_PARITY=3/3 | NA
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HONEST_CONFIDENCE=HIGH | MEDIUM | LOW
KNOWN_GAPS_OR_CAVEATS=<none or exact description>
```
