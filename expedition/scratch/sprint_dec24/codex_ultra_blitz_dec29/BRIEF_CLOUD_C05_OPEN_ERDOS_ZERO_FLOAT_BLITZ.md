# CLOUD_C05: Zero-Float Open Erdős Problems Blitz (Exact Solves & Sharp Bounds + Pure-Init Lean 4)

You are running as a Codex Cloud Ultra frontier mathematical problem solver (`gpt-6.3-astra`, ultra effort).

## Mission
Hunt down and **CRACK 1 to 3 genuinely OPEN Erdős problems** (or deliver strict, certifiable world-record improvements on famous open Erdős / combinatorial number theory / extremal graph bounds) using exact zero-float computation, algebraic/cyclotomic/SAT/MIP/rational-LP duality, and formal pure-`Init` Lean 4 proofs!

## Strict Live Anti-Redundancy & Prior-Art Check (Mandatory First Step!)
Before committing to ANY Erdős problem number:
1. Check LIVE status across ALL THREE sources:
   - `https://www.erdosproblems.com/` (check both open status AND latest comments/forum posts!)
   - `https://github.com/1337isnot1337/solved-conjectures` (including ALL branches and open PRs!)
   - `https://github.com/google-deepmind/formal-conjectures` AND `https://github.com/openai/math` AND arXiv 2025–2026!
2. Drop immediately any problem already solved in any of those repos or recent preprints. Only pursue genuinely **OPEN** problems or **strictly better-than-current-world-record** explicit bounds!

## High-Yield Attack Families (Pick the 2–3 Sharpest Targets)
- **Extremal / Ramsey / Turán Graph Erdős Problems:** e.g. small/infinite $R(C_4, K_{1,n})$ (note: verify even/odd prior art carefully — Yi Yu / Dec 2026 proofs exist for some cases!), Turán numbers $\mathrm{ex}(n, H)$ for theta graphs / $C_4$ / $K_{s,t}$ / cubes $Q_3$ / subdivisions, Erdős–Sós / Erdős–Gyárfás / Erdős–Hajnal finite-to-infinite exact certificates via flag-algebra rational SOS duals!
- **Combinatorial Number Theory & Additive Combinatorics:** Sidon / $B_h$ sets, Erdős–Turán, unit/Egyptian fractions (Erdős–Straus / Erdős–Graham / Erdős–Selfridge / covering systems / distinct subset sums / Conway–Guy / Erdős #36 minimum overlap / Erdős–Moser / prime-divisor & smooth-number problems / van der Waerden / Schur / Brauer)!
- **Discrete Geometry:** Unit distances, distinct distances, general position / no-three-in-line / Erdős–Szekeres convex polygons, point-line incidences, chromatic number of unit-distance graphs / rational spaces!

## Verification & Formalization Standard
1. **100% Zero-Float Exact Certification:** Every rational flag-algebra SDP/LP dual, finite counterexample, constructive lower bound, or exact exhaustive branch-and-bound / SAT-DRAT / exact-integer proof MUST be verified by an independent, zero-shared-code Python `int`/`fractions.Fraction` verifier (0 bare `assert`s; explicit `raise ValueError`).
2. **Adversarial Mutation Suite:** Mutate every witness/certificate/dual entry in at least 50–200 distinct ways and prove 100% rejection!
3. **Pure-`Init` Lean 4.37.1 Formalization:** Formalize your headline theorem (or its exact core finite/algebraic certificate + asymptotic lift) in a completely self-contained pure-`Init` Lean 4 file (`import Init`, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`).
4. **Recursive Why-Peel (4 layers):** Explain why the previous bound stalled and what exact structural key broke it.

## Mandatory Self-Contained Output Contract (`CLOUD_C05_REPORT.md`)
Your final response MUST contain verbatim:
1. Live-status audit table of all candidate Erdős problems checked (citing exact URLs/commits/dates, marking rejected vs selected).
2. Exact theorem statements, complete proofs, and honest `N1`/`N2` novelty verdicts.
3. Exact witnesses/certificates/rational duals.
4. Complete verbatim Python exact-$\mathbb{Q}$ verifier + mutation suite + exact run output.
5. Complete verbatim pure-`Init` Lean 4.37.1 file.
6. Ready-to-submit upstream contribution notes (suitable for `1337isnot1337/solved-conjectures`, `erdosproblems.com`, and `Foundation-0/math0`; zero em dashes, zero internal IDs).
