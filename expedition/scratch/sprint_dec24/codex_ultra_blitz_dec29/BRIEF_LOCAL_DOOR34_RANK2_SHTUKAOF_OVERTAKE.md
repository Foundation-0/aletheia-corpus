# Local ULTRA Door 34 — Pushing Past `constantterm/gln`: Rank-Two Integral Comparison Inside `ShtukaOf`, Divided-Power Index-2 Lattice Repair & Reversible Loss-Accounted Hall Inequality

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door34_rank2_shtukaof_overtake`
**Target report:** `DOOR34_RANK2_SHTUKAOF_OVERTAKE_REPORT.md`
**Strict constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`). Do NOT run `lake build` inside this worker (our Lean pool slot is currently occupied by Door 29 — instead, write complete, syntax-clean pure-`Init` Lean 4.37.1 proof modules AND verify ALL algebraic/integral/combinatorial/number-theoretic identities via an independent zero-shared-code exact rational/integer Python verifier passing R4 3/3: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts!). ZERO Claude mentions/calls. Honest `N0`/`N1`/`N2` prior-art accounting.

## Context: Door 27's #1 Recommended Overtake Target
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door27_full_convergence_abc_shtuka/DOOR27_FULL_CONVERGENCE_AND_ABC_SHTUKA_REPORT.md` along with its companion files (`LOCAL.md`, `ABC.md`, `TENSOR.md`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_challenge.lean` (plus `Foundation-0/math0` `Sym2Frobenius.lean` from PR `#285`, commit `1a4afd31bc50bfdbb32821be6cdd1cb0fd26ab7a`).

Door 27 identified the **exact three highest-leverage mathematical doors that push PAST `constantterm/gln`'s Dec 29 release**:
1. **Track A (#1 Priority — Rank-Two Integral Comparison Inside `ShtukaOf`):**
   - Our Dec 21 `Foundation-0/math0#285` (`Sym2Frobenius.lean`) already hits the exact symmetric-square conjugation operator inside `Challenge.lean:2622-23` (`ShtukaOf`).
   - Door 27 discovered that on the full matrix order $M_2(\mathbb{Z}_\ell)$, the naive symmetric-square basis **fails at the prime $2$**, and a **divided-power lattice** repairs the exact index-$2$ defect!
   - **Your mission on Track A:**
     - Prove the exact **Rank-Two Integral Comparison Theorem** between the conjugation action $\operatorname{Ad}(\rho(F))$ on $M_2(\mathbb{Z}_\ell)$ (with trace-zero splitting $\mathfrak{sl}_2 \oplus \mathbb{Z}_\ell \cdot I$), the symmetric-square representation $\operatorname{Sym}^2$, and the divided-power lattice $\Gamma^2$ over $\mathbb{Z}$ and $\mathbb{Z}/\ell^n\mathbb{Z}$ for ALL primes $\ell$ (specifically resolving the $\ell = 2$ failure completely and computing exact elementary divisors / Smith normal forms at $\ell = 2$ and odd $\ell$!).
     - Explicitly verify **transport through the exact `ShtukaOf` local-fiber reduction scales and bounded-map / trace-duality predicates** (`Axioms 1, 4, 5, 7` from `Challenge.lean` / `ShtukaOf`), proving exact sharp index bounds (e.g. exact exponent shift $b \mapsto b + v_\ell(2)$ vs zero-shift in the divided-power basis) and pinpointing the EXACT obstruction (if any!) when lifting from $\mathrm{GL}_2$ to $\mathrm{GL}_3$ / $\mathrm{GL}_n$ ($\operatorname{Ad} = \mathfrak{sl}_n$ vs $\operatorname{Sym}^2$, prime support $p \mid n$ and $p = 2$).
     - Provide exact, complete, zero-sorry pure-`Init` Lean 4.37.1 proof files (`Rank2IntegralComparison.lean`, `DividedPowerRepair.lean`) ready for immediate `lake build` + `leanchecker --fresh` once our Lean pool clears!
2. **Track B (Fastest Independent Arithmetic Result — Reversible, Loss-Accounted Explicit Hall Inequality):**
   - Starting from Door 27 §4 (`ABC.md`) and `Foundation-0/math0#199` / `constantterm/gln` explicit `abc` inputs at $n = k + 4$, derive the **sharpest fully explicit, reversible, loss-accounted Hall's Conjecture inequality** $|x^3 - y^2| \ge C \cdot \max(|x|^3, |y|^2)^\theta$ (and generalized Pillai / Mordell curve $|y^2 - x^3| = k$ explicit height bounds), tracking EVERY constant and quantifier with exact rational arithmetic (`fractions.Fraction`) so zero hidden loss occurs when passing between `abc` triples and $(x,y)$ Hall pairs!
   - Test against ALL known extremal Hall pairs (Elkies' top known record triples where $|x^3 - y^2| / \sqrt{|x|}$ is minimal, e.g., $x = 5853886516781223$, $y = 447884928428402042307918$, $|x^3-y^2| = 1641843$, etc.) to verify exact slack and zero falsifications!
3. **Track C (Most Discriminating Complexity Obstruction — Four-Dimensional Equality Obstruction in Four-Port Ladder vs Bilinear Rank):**
   - Push Door 27 §5 (`TENSOR.md`) to a complete, self-contained **structural separation theorem** between `gln`'s four-port two-party ladder complexity ($\log w + \rho \log v$, SWAP price $63/2$) and classical Strassen bilinear/CP tensor rank, characterizing the exact **4-dimensional equality / non-associativity obstruction** (quaternions vs octonions / Fano vs $\Delta_7$) with exact integer witness matrices and tight lower bounds!

## Required Verification (`verify_door34_exact.py`, R4 3/3, ZERO bare asserts)
- Exact `int` / `fractions.Fraction` verification of:
  1. Smith normal form, trace-pairing duality, and index-2 repair across $\ell \in \{2, 3, 5, 7, 11\}$ and $n \in \{1, 2, 3, 4\}$ (plus $\mathrm{GL}_3$ generalization check),
  2. Exact transport of $\operatorname{Ad}(g)$ through the divided-power lattice for 1,000+ explicit integral matrices $g \in \mathrm{GL}_2(\mathbb{Z}/\ell^n\mathbb{Z})$,
  3. Exact rational verification of every step of the reversible Hall inequality + Elkies extremal Hall pairs,
  4. Exact verification of the 4D ladder-vs-rank separation witness & non-associativity obstruction,
  5. `>= 10` adversarial corruption tests (drop divided-power factor of 2, flip sign in trace pairing, inject wrong $\ell=2$ exponent, corrupt Hall constant, break SWAP price) that MUST ALL fail.
- Run under `$HOME/.venvs/aletheia-gpu/bin/python3` (or `python3`) with `-I -B`, `-I -O -B`, and `-I -B -W error` and verify 3/3 PASS + byte-identical outputs.
- Write `DOOR34_RANK2_SHTUKAOF_OVERTAKE_REPORT.md` with exact formulas, Lean file manifest, prior-art `N0`/`N1`/`N2` table, and R4 3/3 verification receipts.
