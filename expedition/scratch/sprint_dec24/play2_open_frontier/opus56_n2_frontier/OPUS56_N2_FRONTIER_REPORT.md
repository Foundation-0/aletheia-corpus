# OPUS56 N2 frontier report (2026-12-28)

**STATUS: INCOMPLETE.** Conjecture 1.1 of arXiv:2612.15484 (bipartite χ'_s ≤ ⌊θ²/4⌋) is not proved or refuted at θ = 7. Delivered instead: an Init-only Lean package, proved for all p, q and checked by the kernel at θ = 4 to 10, showing the bound is reached by non-complete graphs; exhaustive θ = 7 search with no counterexample on ≤ 15 vertices; and a census of the graphs that reach the bound.

## N0 (full log: work/N0_check.md, raw: work/n0_code_search.log)
- Global `gh search code/issues`: hits for 2612.15484 are FC #12716 (issue) and #12717 (PR, statement only), both open with `merged_at = null`, and paperlane daily listings. derekblair/math-proofs #307 bounds bipartite *strong cliques* (β ≤ 0.2975σ²), not χ'_s.
- Six named repos, 7 code + 5 issue queries each at 7 s spacing (0 rate-limit errors): only numeric ID collisions, Erdős #149 / general-graph Ore work (1337isnot1337 cites the Peng–Wu 5θ²/16 bound for general graphs, which is weaker than θ²/4 on bipartite graphs), and Matthew-Eucaristo's scrape row for 2612.38967. FC #12710/#12711 (rainbow) are open, statement only.
- Verdict: Conjecture 1.1 is N0-open; Target 1 admissible.

## Mathematics
1. **Wall for a full θ = 7 proof.** θ = 7 contains every (3,4)-bipartite graph, so it includes the Huang–Yu–Zhou theorem (arXiv:1806.07017). It also contains graphs with degree-4 vertices on both sides, which their Section 4 says the decomposition method cannot reach. Every edge type can see 13 to 18 other edges, so greedy or local reducibility arguments do not close it.
2. **New: non-complete extremal graphs for every θ ≥ 4.** L(a,b,c,d) = C₈ blow-up with weights (a,b,c,d,a,b,c,d) has θ = a+b+c+d and χ'_s = (a+c)(b+d). Lower bound: classes at cyclic distance ≤ 2 conflict, so each colour covers ≤ 2 of the 2(a+c)(b+d) edges. Upper bound: give class i and class i+4 the same colours. With a+c = ⌊θ/2⌋ and b+d = ⌈θ/2⌉ this reaches ⌊θ²/4⌋. L is a double cover of K_{a+c,b+d}, and strong colourings pull back along covers with θ preserved, so the conjecture is closed under covers.
3. **Extremal census (Python):** the connected graphs reaching ⌊θ²/4⌋ are exactly K and the period-4 lifts for θ = 7 (n ≤ 14: K_{3,4}, L(1,2,3,1), L(2,2,2,1)), θ = 6 (n ≤ 14) and θ = 5 (n ≤ 16). θ = 4 has extra cycles (C₁₀).
4. **Literature corollary (not in Lean):** weakly chordal G ⇒ L(G)² weakly chordal (Cameron–Sritharan–Tang) ⇒ perfect, so χ'_s = ω ≤ χ'_{s,f} ≤ min(W_A, W_B) ≤ ⌊θ²/4⌋ by Adnan–Wang Thm 1.2. So the conjecture holds for chordal bipartite graphs, and any counterexample has an induced cycle of length ≥ 6. Also via Nakprasit and Huang–Yu–Zhou, a θ = 7 counterexample needs Δ_A·Δ_B ≥ 13.
5. **New conjecture with evidence:** χ'_s ≤ min(W_A, W_B), the whole-number form of their fractional bound; it implies both Conjecture 1.1 and Brualdi–Quinn Massey. No failure on 366,081 graphs (θ ≤ 7, n ≤ 14), 70,229 (θ ≤ 8, n ≤ 12), 30,613 (θ ≤ 11, n ≤ 11) or 19,600 blow-ups (θ ≤ 10).

## Computation (work/)
- `search_exhaustive.py 7 16`: n ≤ 15 complete. 1,572,464 connected bipartite classes with θ ≤ 7; all 170,158 with θ = 7, δ ≥ 2, m ≥ 13 are 12-colourable. Leaf edges see ≤ 9 edges, so δ = 1 graphs are never minimal. The n = 16 level was stopped to free memory for the shared Lean pool.
- Blow-ups of bipartite templates, θ 7–10: 27,798 + 43,266 (overlapping runs); weighted even cycles C₁₀–C₁₈: 58,191. No counterexample.
- **Independent check** `verify_independent.py` (log `verify_independent.log`, 29 s): (A) brute-force networkx isomorphism counts equal the nauty generator for n ≤ 8; (B) all 2,345 θ = 7 SAT colourings with n ≤ 12 re-verified by a separate checker; (C) the L(a,b,c,d) theorem holds for all 210 tuples with sum ≤ 10, using enumeration only.

## Lean (deliverable/, Init-only, v4.37.1, `"packages": []`)
- Modules: Basic, Pigeon, Graphs, Complete, Extremal, Summary. `summary` bundles `complete_exact` (∀ p q k, χ'_s(K_{p,q}) ≤ k ↔ pq ≤ k), `K34_extremal`, `lift7_extremal`, `lift7b_extremal` (θ = 7, χ'_s = 12 exactly, 14 vertices, 24 edges), `lift7_free` (not complete bipartite), and `lift4…lift10_extremal`.
- General (all graphs): sound colouring checker; pigeonhole bounds |E| ≤ k and |E| ≤ 2k from conflict structure. The general-(a,b,c,d) lift theorem is a hand proof only; Lean covers θ = 4–10 instances.
- Source scan: no sorry/admit/axiom/native_decide/ofReduceBool/trustCompiler/Classical/Mathlib.
- Guarded runs (`host_resource_guard.py --exec --pool lean`), deliverable / clean copy: `lake build --wfail` RC 0 / 0; `lake env lean AxiomAudit.lean` RC 0 / 0 (149 constants, 102 theorems, axioms `[propext, Quot.sound]`); `leanchecker --fresh OreStrong` RC 0 / 0. Logs: work/lean_verify_{deliverable,isolated}.log. `work/isolated_check/` and `deliverable/.lake/` removed; `sha256sum -c SHA256SUMS` 12/12 OK; README gate `--dupes --strict` 0/0.

## Target 2
Assessed, not attacked (work/TARGET2_ASSESSMENT.md). Flattening-type invariants are capped by border rank (17–20 for ⟨3,3,3⟩), and an exact F₂ search cannot even rule out rank 22. A rank bound of 20 needs a new substitution argument. Nothing is claimed.

## Resume steps
1. Formalise L(a,b,c,d) for all parameters (membership witnesses give the lower bound; nodup and class decoding give the colouring).
2. Run the θ = 7 search at n = 16–17 in a compiled generator (nauty genbg) and the θ = 7 extremal census at n = 15–16.
3. Prove θ = 7 for Δ_A = 3 with Δ_B = 5 via an HYZ-style B-singular decomposition with degree-weighted columns, then attack the (4,4) case.
4. Seek a counterexample to χ'_s ≤ min(W_A, W_B) at θ ≥ 8 with n ≥ 13 (a cheaper target than Conjecture 1.1).
