ALETHEIA-SCOPE: pure-lean
# Pure-Mathematics Open-Conjectures Wave 2 Strike (Hagihara General Conjecture 3.3 + `solved-conjectures` `#3648` / `#3649` / `#3658`)

## Mission
Following our complete unconditional proof of Hagihara's open case $t < \alpha$ in `arXiv:2611.10920` Example 3.7 (closing `1337isnot1337/solved-conjectures#3904` via Pringsheim's theorem + the exact polynomial certificate $p(t) - 27t^2 g(w,t) = (3tw+1+t)^2(1+t-6tw)$), launch an **all-in pure-mathematics strike** to crack the highest-EV remaining open conjecture or problem from these four candidates:

1. **Candidate 1 — Hagihara `arXiv:2611.10920` General Conjecture 3.3 (and/or Exact Structure on $(\alpha, 0)$):**
   - Inspect `arXiv:2611.10920` Conjecture 3.3 (general converse of Theorem 3.1(II) for normalized third-order recurrences with coefficient limits $(P, Q)$ satisfying $-1/3 - 1/(9x^2) \preceq_3 P \prec_2 1 - 2/x$: does a robustly ultimately positive solution exist iff condition (II) holds?) and our prior proof in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus51_solved_conjectures_strike/OPUS51_SOLVED_CONJECTURES_REPORT.md`.
   - Test BOTH directions ruthlessly:
     - Can Conjecture 3.3 be **DISPROVED** via an explicit exact-rational third-order linear recurrence (constructing a non-trivial robustly ultimately positive solution outside condition (II), e.g., via Poincaré–Perron non-dominant real root or degenerate/resonant perturbation or non-generic initial condition)?
     - OR can Conjecture 3.3 (or a sharp new general theorem covering whole families of third-order Poincaré recurrences) be **PROVED** via exact algebraic/analytic perturbation & Birkhoff–Trjitzinsky / Perron / complex-conjugate oscillation theory?
2. **Candidate 2 — `1337isnot1337/solved-conjectures#3648` (Lassak–Szarek Problems 43 & 44 — Projective Banach–Mazur distance):**
   - Inspect `gh issue view 3648 --repo 1337isnot1337/solved-conjectures` (read-only; do NOT post!).
   - Test whether exact-rational convex polytopes / symmetric bodies / projective transformations + exact LP/SDP duality yield a new sharp bound, exact counterexample, or complete proof of Problem 43 or 44!
3. **Candidate 3 — `1337isnot1337/solved-conjectures#3649` (Gishboliner–Jin–Sudakov — Removal vs Homomorphism Thresholds):**
   - Inspect `gh issue view 3649 --repo 1337isnot1337/solved-conjectures` (read-only!).
   - Test whether exact Flag Algebra certificates, exact blowup constructions, or extremal graph-limit obstructions resolve the open gap or an open subcase!
4. **Candidate 4 — `1337isnot1337/solved-conjectures#3658` (Sylvester–Zamaraev–Zhukovskii Problem 8 — Powers of Small Graph Classes):**
   - Inspect `gh issue view 3658 --repo 1337isnot1337/solved-conjectures` (read-only!).
   - Test whether exact combinatorial constructions, hereditary-class counting bounds, or exact algebraic invariants settle the open question!

Working directory:
`OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus52_conjectures_wave2`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.
**DO NOT run `lake build` or Lean builds (CPU-only pure math & exact Python verification here).**
**DO NOT post to GitHub or any external service.**

## Strategy (Strict Discipline — Repeat What Worked!)
1. **Fast Honest Triage (First 5–8 Minutes):**
   - Read all four open problems + existing comments/papers in full (never title-memory!). Check whether any issue was ALREADY solved in comments or open PRs — skip immediately if already solved!
   - Record your triage in `PRIOR_ART_WAVE2.md` with honest `N0` / `N1_provisional` scoping.
   - **Pick the SINGLE candidate with the cleanest, genuinely novel, unconditionally provable theorem OR exact counterexample (`N1_provisional`) and go ALL-IN on it!**
2. **Complete Proof + Zero-Trust-Surface Exact-Rational Machine Verification:**
   - Every algebraic identity, polynomial certificate, matrix/SDP/LP witness, root isolation, Sturm chain, or combinatorial counterexample MUST be checked from scratch by a pure-stdlib zero-float verifier (`verify_wave2_exact.py`, ONLY `int`/`fractions.Fraction`, ZERO `float`, ZERO bare `assert`s, strict JSON parser rejecting duplicate keys / float literals / `NaN` / `Infinity` / `-0` / newline regex escapes via `re.fullmatch` / bool-as-int / unpaired surrogates, clean `with open(...)` file closing!).
   - Build a second, zero-shared-code independent checker (`independent_recheck.py`) that re-checks EVERY claim from first principles with NO skip cutoffs.
   - Build a comprehensive mutation harness (`mutate_wave2_exact.py`, `>= 200` targeted semantic + integrity + parser mutations -> **`100%` kill rate, `0` survivors**!).
   - Run full `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL three scripts (`verify_wave2_exact.py`, `independent_recheck.py`, `mutate_wave2_exact.py`), confirming exit `0`, `0` stderr bytes, and byte-identical stdout per script (`R4.json`).
3. **Deliverables in `OUT`:**
   - `OPUS52_CONJECTURES_WAVE2_REPORT.md` (clear headline theorem/counterexample, complete self-contained mathematical proof with explicit list of any classical analytic theorems invoked, exact machine-check IDs, honest Law-4 `N0`/`N1_provisional` novelty accounting, explicit caveats & scope).
   - `PRIOR_ART_WAVE2.md`
   - `verify_wave2_exact.py`, `independent_recheck.py`, `mutate_wave2_exact.py`, `run_R4.sh`, `R4.json`, certificate files in `cert/`, and verified deterministic `LC_ALL=C` `SHA256SUMS` (`sha256sum -c SHA256SUMS` exit `0`).
