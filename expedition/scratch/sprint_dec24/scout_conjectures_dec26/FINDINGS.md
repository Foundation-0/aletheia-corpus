# Fresh Portal Scout — Dec 26 Wave

## 1. `1337isnot1337/solved-conjectures` (pushed 2026-12-27T00:35:52Z)

**Latest commits (last 20, all Dec 26–27):**
- `f9a1de07d4c9` — ErdosIrregularPathHosts: induced path irregular hosts (PR #2994, merged)
- `c6e77a862d68` — ErdosWeakDeltaSystems: weak delta-system lower bound (PR #2997, merged)
- `3c081c691397` — PachRazSolymosiRigidity: flexible frameworks + refutations (PR #3031, merged)
- `429d754d420e` — AlladiErdosHoggattPartitions: unique additive partition criterion (PR #3000, merged)
- `aa5cc81de98a` — BurrErdosPerturbedSequences: subcompleteness threshold (PR #3003, merged)
- `07bd929bd842` — ErdosFowlerSosWilsonLines: sharp line bound for finite linear spaces (PR #3028, merged)
- `e2f14fa8f193` — HararyKlaweResidualGraphs: connected residual graph theorem (PR #3019, merged)
- `1746e9a84cba` — ErdosSaksSosInducedTrees: induced tree at fixed excess (PR #3026, merged)
- `22551b8b3281` — ErdosSymmetricRootCounts: half bound + counterexamples (PR #3022, merged)
- `d7efa1f0bbcc` — ConwayCroftAngles: planar angle distribution (PR #3023, merged)
- `262b281e90bc` — ErdosRenyiSingularRadii: Hadamard gap theorem (PR #3024, merged)
- `7d0542071333` — ErdosWeissDotProducts: rearranged dot product constructions (PR #3021, merged)

**Open PRs:** #1237 (three-flow diamond components), #1235 (Mahler cube pairs), #3034 (polynomial sampling)
**Branches:** `main`, `research`, `review/tutte-growth-sequences-1222`, `review/10-ci-lean-balance`

**Cross-pollination alerts:**
- Issue #1357: Actively working on **Erdos #934** asymptotic `h_t(d) ≤ (1+o(1))d^t` for t≥4 — **OVERLAPS with our math0 PR #362**. Their route: transfer finite seed via products with nearly-Moore graphs. Our route: local degree-sensitive bound + spectral fourth-moment. Different angles, same problem.
- Issue #1352: Actively working on **Conway 99-graph** (srg(99,14,1,2)) via triangle-exterior integral completion. Many closed PRs (#2718, #2918, #1983, #1961, #1992, #1991, #2158). **Heavily claimed.**
- No Taletskii, no spherical cap discrepancy, no Cohn-Elkies work in this repo.

**Other active repos by user:** `bsd-further` (weak BSD, pushed Dec 27), `conway-99`, `erdos-99`, `quasi-riemann`, `collatz`, `integer-factoring`.

## 2. `google-deepmind/formal-conjectures` (pushed 2026-12-26T15:14:45Z)

**Duplicate-avoidance checks:**
- **Taletskii**: ZERO results in code or issues. **Completely unclaimed.**
- **Erdos 934**: File exists (`ErdosProblems/934.lean`). Solved variants: `lower_liminf`, `lower_large_t`, `kmp_h_three_four` (h_3(4)≥71), `ccjk_conjecture_false`, `kmp_liminf` (liminf ≥ 253/225). Main `erdos_934.answer` still `sorry`. Open PRs: #9459, #8261.
- **CohnElkies / Green 42**: `GreensOpenProblems/42.lean`. SOLVED for d=1,2,8,24. d=2 solved by OpenAI Sept 2026 (arXiv-linked Lean proof). No open dimension targets in the file.
- **SphericalCapDiscrepancy**: No file on main. Open PRs #6342 (Erdos 988) and #6369 (Erdos 991) propose adding them.
- **Bukh**: Erdos 806 (Alon-Bukh-Sudakov) is `research solved`. Erdos 637 (distinct degrees in Ramsey graphs) is open (issues #6388, #6389).

**Recent merged commits:** Erdos 69 marked solved (Tao-Teräväinen), Erdos 782/885 linked to Palomar proofs, Green 49 (PFR conjecture) linked, Pósa-Seymour conjecture formalized (#11329).

**Top open PRs (last 25):** #12447 (Erdos 1035 solution), #12446 (Kovács-Nagy density), #12445–12430 (batch of WOWII graph conjectures + Erdos variants by user `d1240`), #12015 (Ufnarovski counterexample), #12427 (Sprouts conjectures).

## 3. `Foundation-0/math0` open PRs (30)

Key in-flight work to NOT duplicate:
- **#362**: erdos_934 local bound + spectral gap (N1) — overlaps solved-conjectures #1357
- **#361, #356, #355, #354, #352**: Taletskii k=3/k=4 partial results (N1-level)
- **#353**: Spherical Schur-LP duality, quotient-LP pinch, obtuse spectral sandwich
- **#357**: Erdos 23 sharp fractional odd-cycle cover
- **#343**: Bapat-Gurvits exp(V/39), Erdos 36 cubic drop

## 4. Top 3 N2 Attack Targets

### Target 1: Taletskii's Conjecture (k=4 full case) — UNCLAIMED
- **Statement**: For any graph G, α(G)·γ(G) ≤ something involving degree sequence? (Exact statement in our math0 PRs #354–#361.) The k=4 case: every 4-regular graph satisfies a specific domination-independence inequality.
- **Location**: NOT in formal-conjectures. NOT in solved-conjectures. Only in our math0 (PRs #352, #354, #355, #356, #361 — all N1 partial).
- **Why exact methods can break it**: Finite enumeration of small 4-regular graphs + LP dual certificates for the domination-independence product. Transfer-matrix for circulant families. Our PR #355 already searched through order 13.
- **Stage-1 kill gate**: If no counterexample exists on all 4-regular graphs up to order 16 (nauty-generated), and LP dual fails to close the gap for the known extremal family, abandon.

### Target 2: Hypercube Domination Gain (DeVivo–Hladky Conjecture 5(1))
- **Statement**: `γ_{n+1} < 2γ_n` for all n in intervals [2^m, 2^{m+1}-2], where γ_n = domination number of Q_n.
- **Location**: `FormalConjectures/Arxiv/2409.14621/HypercubeDomination.lean` — category `research open`.
- **Why exact methods can break it**: This is a concrete integer inequality for specific n. Exact ILP/SAT enumeration of dominating sets in Q_n for the next unknown dimension (n=7,8,...) can prove or disprove individual instances. Transfer-matrix along hypercube layers.
- **Stage-1 kill gate**: Compute γ_7 exactly (currently known: γ_7=16). If γ_7 ≥ 2γ_6 = 2·8 = 16 fails (i.e., γ_7 > 16), conjecture is false at n=6→7. If γ_7 = 16, move to γ_8. Kill if 3 consecutive dimensions match the bound.

### Target 3: Extremal Even Unimodular Lattice in Dimension 96
- **Statement**: Does an extremal even unimodular lattice of rank 96 exist? (Smallest undecided rank. Extremal = minimum distance 4·⌊96/24⌋+4 = 20.)
- **Location**: formal-conjectures issue #8080 (open). NOT yet formalized as a Lean file.
- **Why exact methods can break it**: Cross-pollination with our `incentre-lattices` work. Theta series constraints + Korkine-Zolotarev reduction + exact spectral bounds on root systems. A construction would be a major result; a nonexistence proof via modular form bounds (analogous to dimension 32, 40, 48... cases) is feasible with exact arithmetic.
- **Stage-1 kill gate**: Compute the exact coefficient constraints from the modular form of weight 48. If the forced root system count exceeds the kissing bound in dimension 96, nonexistence follows. If the constraints are satisfiable, attempt construction via gluing theory from known 48-dim extremal lattices. Kill if neither path yields a definitive answer within 2 weeks.
