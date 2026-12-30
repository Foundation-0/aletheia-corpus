# Door 59 — Exact Algebraic Combinatorics & Arithmetic Geometry: OEIS A380592 (Double Round-Robin Tournaments n = 1..11 Attack) & Quadratic-Field Elliptic Curve Torsion Certification

## Mission & Civilizational Payoff
Two sharp pure-mathematics portals flagged directly by the PI (`#36` & `#62`) sit wide open for an exact algebraic + high-performance C11 breakthrough (`SOP-28` Tangential Aperture — Pure Combinatorics & Number Theory):

### Pillar A: `OEIS A380592` — Double Round-Robin Tournament Schedules (Exact Verification of $n = 1..10$ & World-First Push for $n = 11$!)
- Background (`PI #62`): `oeis.org/A380592` counts labelled/unlabelled double round-robin tournament schedules (inspect the exact definition of `OEIS A380592` from live `https://oeis.org/A380592` first so you have the **100% exact mathematical definition** — zero guessing!).
- Reported recent milestone (`PI #62`):
  - `n(9)  = 6939097800033895442470737`
  - `n(10) = 121040215950296718995771508111153`
- Your mission on Pillar A:
  1. **Fetch & Lock Exact Definition of `OEIS A380592`** (`oeis.org/A380592` JSON/text) and verify ALL published terms `n = 1..8` by direct brute-force / backtracking for small $n$ AND via exact algebraic symmetry reduction!
  2. **Derive the Exact Algebraic / Group-Theoretic / Transfer-Matrix / Inclusion-Exclusion / Permanent / Species Formula** (using Burnside/Pólya orbit-stabilizer decomposition, cycle types, bipartite-matching / Latin-rectangle / 1-factorization invariants, or exact multi-prime NTT/CRT modular arithmetic in C11!) that **independently reproduces BOTH `n(9) = 6939097800033895442470737` AND `n(10) = 121040215950296718995771508111153` (or proves an exact discrepancy if the X post had an error!)**!
  3. **PUSH FOR WORLD-FIRST EXACT `n(11)`** (if computationally reachable within `< 20 min` on `<= 6` CPU cores via multi-prime CRT + exact orbit/symmetry compression + bit-parallel C11 DP/permanent evaluation — AND cross-check `n(11)` across at least TWO independent prime-modulus sets + modular congruence invariants!). If `n(11)` proves genuinely beyond 20-minute CPU complexity, prove the **exact computational complexity bottleneck / memory-time lower bound** AND ship exact prime-modulus residues (`n(11) mod p_i` for multiple 64-bit primes!) or exact sub-problem counts (`N1` partial exact certificate) without any fake extrapolation!

### Pillar B: Elliptic Curve Torsion over Quadratic Number Fields (`https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html`, `PI #36`)
- Background (`PI #36`): Andrej Dujella's authoritative table `torsquad.html` catalogs the maximal known Mordell-Weil ranks $r(E/K)$ and explicit curve witnesses for every possible torsion subgroup $E(K)_{\mathrm{tors}}$ over quadratic number fields $K = \mathbb{Q}(\sqrt{d})$ (Kamienny-Kenku-Momose classification: $\mathbb{Z}/m\mathbb{Z}$ for $m \le 18, m \ne 17$; $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2m\mathbb{Z}$ for $m \le 6$; $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3m\mathbb{Z}$ for $m = 1, 2$; $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$).
- Your mission on Pillar B:
  1. Fetch/parse `https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html` (and check linked curve files) to inventory the exact current world-record ranks for every torsion subgroup over quadratic fields (especially the rarest high-order torsion families: $\mathbb{Z}/11\mathbb{Z}$, $\mathbb{Z}/13\mathbb{Z}$, $\mathbb{Z}/14\mathbb{Z}$, $\mathbb{Z}/15\mathbb{Z}$, $\mathbb{Z}/16\mathbb{Z}$, $\mathbb{Z}/18\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/12\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$!).
  2. **Exact-Rational Machine-Checked Modular Curve Parametrization & Torsion-Order Verifier (`verify_torsquad_exact.py`):**
     - Implement exact arithmetic over $K = \mathbb{Q}(\sqrt{d})$ (zero floating point! Pure Python `int`/`Fraction` quadratic-field elements $a + b\sqrt{d}$!) verifying:
       - Exact non-singularity ($\Delta(E) \ne 0$ in $K$),
       - Exact Weierstrass group law verifying torsion generators of exact order $m$ (confirming $[m]P = \mathcal{O}$ and $[m/p]P \ne \mathcal{O}$ for every prime $p \mid m$!),
       - Exact independent infinite-order points via exact division-polynomial / reduction-modulo-good-primes / Néron-Tate height pairing lower bounds (or exact linear independence modulo multiple split primes $\mathfrak{p}$ via Frobenius/group-structure reduction)!
  3. **Targeted Rank-Record Search (`N1` Hunt!) on High-Order Torsion Modular Curves ($X_1(11), X_1(13), X_1(14), X_1(15), X_1(16), X_1(18), X_1(2,10), X_1(2,12), X_1(3,6), X_1(4,4)$):**
     - Run a focused C11 + exact-algebra Mestre-Nagao / quadratic-twist / low-height rational-parameter specialization search on the modular curves $X_1(m)$ and $X_1(m, n)$ over quadratic fields $\mathbb{Q}(\sqrt{d})$ (where $X_1(m)$ has genus 1 or 2, quadratic points arise systematically from hyperelliptic/elliptic degree-2 covers $x = u/v \implies y^2 = f(u/v)$!) hunting for curves that **match or strictly beat Dujella's current rank records** in `torsquad.html`!
     - Be 100% honest (`Law 4`): distinguish rigorously proved independent points (exact verified lower bound on rank via exact reduction-mod-primes independence matrix + exact Weierstrass point coordinates!) from heuristic Mestre-Nagao scores! Never claim a rank record without explicit verified independent points on $E(K)$!

## Mandatory Rules & Verification Discipline (`Laws 1-5`, `K-06`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero `lake`/`leanchecker` execution. Keep CPU thread count polite (`<= 6` threads).
2. **Independent Exact Verifier (`verify_door59_exact.py`):**
   - Zero bare `assert`s, `R4` 3-mode byte-identical stdout -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Adversarial mutation tests (`>= 12` planted faults across both Pillar A and Pillar B: corrupting a tournament count, shifting a modular residue, tampering a torsion point coordinate, breaking curve discriminant, forging a dependent point -> ALL MUST BE REJECTED!).
3. **SHA256SUMS + STAGING.md + Concise Honest Report (`DOOR59_A380592_TORSQUAD_REPORT.md`):**
   - Full Law-4 `N0`/`N1` tags, exact timings, exact definitions fetched verbatim from OEIS and `torsquad.html`, explicit witnesses for every verified curve and tournament count.
