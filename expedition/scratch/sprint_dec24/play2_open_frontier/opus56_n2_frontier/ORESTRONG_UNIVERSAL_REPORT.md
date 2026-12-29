# OreStrong universal theorems (2026-12-28)

**STATUS: COMPLETE.** All requested theorems are proved for general parameters in Init-only Lean 4.37.1 (`"packages": []`). One requested corollary was false as worded and is proved with the missing hypothesis (see below). Conjecture 1.1 of arXiv:2612.15484 itself stays open; nothing here proves it. Nothing was pushed or posted.

## Main theorems (namespace `OreStrong`, `L a b c d := lift a b c d`)
```
L_exact (a b c d k : Nat) : StrongColorable (L a b c d) k ↔ (a + c) * (b + d) ≤ k          -- also for zero weights
L_ore_degree (a b c d) (h : Adj (L a b c d) u v) : deg (L a b c d) u + deg (L a b c d) v = a + b + c + d
L_ore / L_connected / L_not_complete_bipartite / L_hasFreePair / L_vertex_iff  (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
  ore = a+b+c+d / Connected / ¬ IsCompleteBipartite / HasFreePair / ∀ v, IsVertex (L a b c d) v ↔ v < 2*(a+b+c+d)
L_simple, L_bipartite, L_length : simple; bipartite; length = 2 * ((a + c) * (b + d))       -- all a b c d
LColor_isStrong, LColor_opposite : explicit (a+c)(b+d)-colouring; classes i and i+4 share colours
noncomplete_extremal_all_theta (θ) (hθ : 4 ≤ θ) : Ltheta θ = L 1 1 (θ/2-1) ((θ+1)/2-1) is simple, bipartite, Connected,
  ¬ IsCompleteBipartite, every edge has degree sum θ, ore = θ, (∀ k, StrongColorable _ k ↔ θ*θ/4 ≤ k), 2θ vertices, 2(θ*θ/4) edges
strong_coloring_pullback (hf : IsCover G H f) (hH : simpleB H = true) (hg : IsStrongFn H k g) : IsStrongFn G k (fun u v => g (f u) (f v))
IsCover.deg_eq, IsCover.ore_le, IsCover.ore_eq (needs EdgeSurj G H f), IsCover.strongColorable (G, H simple)
IsCover.oreBound (needs EdgeSurj), IsCover.oreBound_of_connected (hH : Connected H) : OreBound H → OreBound G
oreBound_needs_surj : ∃ G H f, IsCover G H f ∧ simpleB G = true ∧ simpleB H = true ∧ OreBound H ∧ ¬ OreBound G
```
`IsCompleteBipartite` quantifies over every 2-colouring; `complete_isCompleteBipartite` shows K_{p,q} satisfies it. `strongColorable_iff_fn` proves that endpoint colourings and the original index colourings give the same χ'_s on simple graphs.

## Correction to the brief
Corollary 2(c), "any covering lift of a graph with χ'_s ≤ ⌊θ²/4⌋ also satisfies it", is false without a surjectivity condition. C₅ covers a component of C₅ ⊔ K_{1,4}: the union has θ = 5 and 5 ≤ 6 colours, but C₅ has θ = 4 and needs 5 > 4 colours.

This is `oreBound_needs_surj`. The corollary is proved when f reaches every edge of H, and hence whenever H is connected. This counterexample is not bipartite, so it says nothing against Conjecture 1.1.

## Proof route
`L_cover` shows L(a,b,c,d) → K_{a+c,b+d} is a covering map, which gives the Ore-degree and the upper bound through the pullback theorem. The lower bound uses `L_noThreeFree`, `L_length` and `length_le_of_noThreeFree` from `Pigeon.lean`.

New modules: Adjacency, Cover, Blowup, Universal. `Summary.lean` keeps `summary` and adds `summary_universal`. Basic, Pigeon, Graphs, Complete and Extremal are byte-identical to the previous version.

## Verification (each command run under the host guard, lean pool)
| Check | Deliverable | Clean copy |
|---|---|---|
| `lake build --wfail` | RC 0 (46 s) | RC 0 (59 s) |
| `lake env lean AxiomAudit.lean` | RC 0 | RC 0 |
| `lake env leanchecker --fresh OreStrong` | RC 0 (80 s) | RC 0 (85 s) |

- Audit: 381 constants, 253 theorems (previously 149 and 102). Axioms used: `[propext, Quot.sound]`. It prints the axioms of 47 named theorems, including the main prior ones.
- Source scan: no sorry, admit, axiom, native_decide, ofReduceBool, trustCompiler, Classical or Mathlib.
- Extra evaluation (`work/neg/neg.lean`): Ore-degree and edge count match for θ = 4 to 17; `LColor` passes the independent table checker for θ = 4 to 8.
- `SHA256SUMS`: 16 files, `sha256sum -c` all OK, SHA-256 `ae533a37f0912faae4e744949cc055fcb95e5c9f1d74948d8346ca81bdecc02f`.
- README gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings. The copy under the skill's `scripts/` does not exist, so `expedition/scripts/verify_apros_gate.py` was used.
- Logs: `work/lean_verify_universal_deliverable.log`, `work/lean_verify_universal_isolated.log`, `work/axiom_audit_universal_full.log`. `work/isolated_check/` and `deliverable/.lake/` are deleted.
