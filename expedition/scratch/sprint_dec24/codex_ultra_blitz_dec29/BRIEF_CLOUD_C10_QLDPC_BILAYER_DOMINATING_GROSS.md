# CLOUD_C10: Wave-2 Hardware-Ready Bilayer qLDPC Codes Strictly Dominating IBM Gross (`k >= 12`, `d_circ >= 12`, Depth `<= 7`, Planar Thickness `2`)

You are running as a Codex Cloud Ultra frontier quantum-error-correction & hardware-layout researcher (`gpt-6.3-astra`, ultra effort).

## Context & Baseline Already Shipped (PUSH STRICTLY BEYOND `Foundation-0/math0#472`!)
In our already-shipped `Foundation-0/math0#472` (`Door 71`), we certified `[[132, 2, 14]]` ($w=5$, depth `5`, exact $d_{\text{circ}}=12$, bilayer thickness `2`) beating IBM *Nature* 2024 Gross `[[144, 12, 12]]` by **`106×` block / `17.7×` per-logical-qubit error rate** at $p=0.005$ (`1` vs `106` failures in `131,072` shots).
**The ONE Remaining Hardware-Industry Objection:** IBM Gross carries $k=12$ logical qubits (`n=144, k=12, d=12, d_circ=10`, depth `7`, thickness `2`), whereas `[[132, 2, 14]]` had $k=2$.

## Mission (Deliver a Hardware-Ready Code Strictly Dominating IBM Gross on EVERY Axis Simultaneously!)
Clone `https://github.com/unitaryfoundation/qldpc-challenge` and `https://github.com/Foundation-0/math0` (inspect PR `#472` `studies/fault-tolerant-qldpc-circuit-distance/`).
Search and certify **high-rate, thickness-2 bilayer qLDPC codes + explicit hook-free syndrome-extraction circuits** that STRICTLY DOMINATE IBM Gross `[[144, 12, 12]]` (and IBM Two-Gross `[[288, 12, 18]]` / Bravyi et al. *Nature* 2024!):
1. **Target Regime 1 (Gross-Scale, $n \le 160$):**
   - Find a CSS qLDPC code with **$k \ge 12$** (ideally $k = 12, 14, 16, 18$), weight $w \le 6$, **exact bilayer planar thickness `2`** (explicit verified 2-planar Tanner graph decomposition `E = E_1 \sqcup E_2` with planar embedding / Kuratowski-free planarity check!), **explicit CNOT syndrome schedule of depth $\le 7$**, **exact circuit-level distance $d_{\text{circ}} \ge 11$ or $\ge 12$** (strictly beating Gross's $d_{\text{circ}} = 10$!!), AND strictly better per-logical-qubit AND block logical error rate under identical circuit-level depolarizing noise at $p \in \{0.001, 0.002, 0.003, 0.005\}$!
   - Explore **Non-Abelian 2-Block Group Algebras (`2BGA`)** (dihedral $D_m$, dicyclic, semidirect $\mathbb{Z}_a \rtimes \mathbb{Z}_b$, $S_3 \times \mathbb{Z}_m$, $A_4 \times \mathbb{Z}_m$, $SL(2,3)$, Heisenberg groups!), **twisted bivariate bicycle (`BB`) codes**, **generalized bicycle (`GB`) codes**, and **lifted product codes**!
2. **Target Regime 2 (Two-Gross-Scale & High-Rate Challenge Frontier, $n \in [160, 320]$):**
   - Hunt new strict Pareto-frontier records for `unitaryfoundation/qldpc-challenge` (check LIVE `main` & open PRs so we beat the live frontier cleanly!) with exact circuit-level distance AND bilayer thickness `2`!
3. **Exact Zero-Float Circuit-Distance & Planarity Certification (NO Monte Carlo Distance Guesses!):**
   - Verify exact CSS orthogonality $H_X H_Z^\top = 0 \pmod 2$, exact rank $k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$, **EXACT** code distance $d_X, d_Z$, **EXACT** circuit-level distance $d_{\text{circ}}$ (via exact integer-LP / SAT / branch-and-bound / meet-in-the-middle on the exact detector error model fault hypergraph — ZERO heuristic-only claims!), exact CNOT-schedule commutation + depth, and exact 2-layer graph planarity!
   - Run matched-budget Monte Carlo circuit-level depolarizing noise (`p = 0.001, 0.002, 0.003, 0.005`) head-to-head against IBM Gross `[[144, 12, 12]]` using the EXACT SAME decoder (BP+OSD) and noise model!
4. **Pure-`Init` Lean 4.37.1 Formalization:**
   - Formalize the CSS algebra, group-algebra commutativity / polynomial divisibility, exact bilayer planarity partition check, and exact hook-error-free schedule invariants in pure-`Init` Lean 4 (`0 sorry/admit/axiom/native_decide/unsafe`)!

## Mandatory Self-Contained Output Contract (`CLOUD_C10_REPORT.md`)
Include verbatim in your final message:
1. Head-to-Head Scorecard vs IBM Gross `[[144, 12, 12]]`, Two-Gross `[[288, 12, 18]]`, & LIVE `unitaryfoundation/qldpc-challenge` frontier (`n, k, d, d_circ, w, depth, thickness, LER@0.003, LER@0.005, per-qubit LER ratio`).
2. Complete Explicit Code Constructions (group presentation, polynomial/element supports, explicit CNOT schedule, explicit 2-planar edge partition).
3. Complete Verbatim Python Exact Verifier (CSS + exact distance + exact circuit distance + planarity + >=100 adversarial mutations rejected at 100%, 0 bare `assert`s) + Execution Output.
4. Complete Verbatim Pure-`Init` Lean 4.37.1 File.
5. 4-Layer Recursive Why-Peel (why non-Abelian / twisted group algebras break the Abelian BB hook-distance vs rate tradeoff!).
