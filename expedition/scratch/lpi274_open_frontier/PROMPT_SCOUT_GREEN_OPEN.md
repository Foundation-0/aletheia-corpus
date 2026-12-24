You are an expert mathematical frontier scout operating in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

MISSION:
Find the TOP 5 **genuinely OPEN, unsolved, high-impact frontier math problems** in **GREEN domains** (where pure mathematical reasoning faces zero cryptanalysis/ML-safety false positives):
- Discrete & Euclidean geometry (distinct distances, unit distances, Sylvester-Gallai variants, Heilbronn triangle, Borsuk/Hadwiger-Nelson, convex polytopes, simplex/quadrilateral subdivisions, spherical designs / kissing-number LP/SDP bounds in low dimensions d=5,6,7,9,10)
- Extremal & spectral graph theory (Turan, Zarankiewicz, Ramsey small-case tightening, spectral gap / expander bounds, Foster / effective resistance / Kirchhoff / Cheeger sharp bounds, zero-forcing / Colin de Verdiere / Lovasz theta)
- Combinatorial geometry, matroids, & discrete optimization

EXPLICITLY EXCLUDE:
- Cryptography, factoring, discrete log, elliptic-curve cryptanalysis, LLL/SVP lattice attacks, ML/LLM/RL/bio topics.
- Already-solved theorems or textbook formalizations! We want **GENUINELY OPEN CONJECTURES OR UNIMPROVED WORLD-RECORD BOUNDS** where a breakthrough proof, new counterexample, or tightened exact algebraic/LP/SDP/Lean-4-certified bound would be genuinely **groundbreaking (N2)**!

WHERE TO INSPECT (local fast reads + targeted public checks):
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md` (and `DELTA_HISTORY.md`) for open conjectures in `google-deepmind/formal-conjectures` (Erdos geometry/graph problems, polytopes, extremal graphs, distance problems) that do NOT yet have a solving PR.
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (search with `rg` for `autoprize`, `open conjecture`, `kissing`, `spherical`, `Ramsey`, `Turan`, `Zarankiewicz`, `Erdos`, `Heilbronn`, `unit distance`, `spectral`, `graph`, `polytope`).
3. If `autoprize.org` notes exist locally, include any matching GREEN-domain open problems from `autoprize.org` (or fetch `https://autoprize.org/docs` / problem list if accessible).

DELIVERABLE:
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/GREEN_OPEN_TARGETS.md` with:
- A tight executive table of the **TOP 5 genuinely open GREEN-domain frontier targets**, ranked by (Impact x Concrete Attackability via pure Lean 4 + exact Z/Q algebraic/combinatorial/LP search).
- For EACH of the 5 targets, include:
  1. Exact problem ID / citation (e.g., Erdos #..., Formal Conjectures file path, or AutoPrize problem name) and **exact mathematical statement**.
  2. Current world-record / best-known bound or status (verified from file/source, NOT memory!).
  3. Concrete **attack lever** (exact algebraic invariant, Flag-algebra / Razborov SDP / Delsarte LP / Kirchhoff-Schur / discrete-geometry obstruction / SAT-or-exact-Z finite counterexample search) that pure mathematical reasoning + exact Python/Lean 4 certificates can actually move!
  4. Clear **N2 Breakthrough Criterion** (what exact theorem, counterexample, or bound improvement would constitute a real publishable breakthrough vs N1 partial progress).
  5. Confirmation that the problem sits strictly in a GREEN domain (zero number-theory/crypto/ML overlap).

ZERO em dashes (U+2014) and ZERO en dashes (U+2013).
Keep the file crisp, dense, and strictly grounded in actual files/sources inspected (<=120 lines total).
Return a concise <=12 line summary listing the 5 ranked targets.
