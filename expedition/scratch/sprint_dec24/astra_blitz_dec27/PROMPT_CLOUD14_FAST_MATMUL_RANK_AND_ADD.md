# Codex Cloud Frontier Strike #14: Fast Matrix Multiplication Exact Rank & Additive-Complexity World Records (Small Tensors over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{Z}$)

## CRITICAL OUTPUT SIZE RULE (READ FIRST!)
Do ALL your C++17 `-O3` flip-graph / SAT / modular-lifting / CSE optimization inside the Cloud sandbox.
In your FINAL assistant message, output **ONLY** a compact, self-contained Markdown block of **AT MOST 6 KB** containing:
1. Exact live-literature comparison (citing exact current published rank / additive-complexity record from Sedoglavic's `fmm` table / AlphaTensor / AlphaEvolve / Khoruzhii-Gelß-Pokutta `arXiv:2511.10786` / Kauers-Moosbauer / Grochow-Moore / Arab).
2. The complete, exact, machine-parseable factor triples `(U, V, W)` AND straight-line addition schedule (if additive record) for your #1–#2 verified world-record schemes, so our local verifier can deterministically verify all tensor coordinates over $\mathbb{Z}$ / $\mathbb{F}_q$ and prove them in `Init`-only Lean 4.37.1 in 60 seconds!

## Mission
We already proved and shipped:
- Exact 4-point XOR convolution minimum `8 products / 19 additions` over $\mathbb{Z}$ and $\mathbb{F}_2$.
- Exact `4x4` skew-symmetric integer matrix multiplication in `22 products / 54 additions` (ternary `{-1, 0, 1}`, `140` nonzeros).

**Target a BRAND-NEW genuine world record (strictly beating the best published bound in live literature as of Dec 2026) in ONE of these high-impact arenas:**
1. **Strict Rank Improvement over $\mathbb{F}_2$, $\mathbb{F}_3$, or $\mathbb{Z}$ (Highest Priority!):**
   - Check Sedoglavic's live FMM table (`https://fmm.univ-lille.fr/`) and `arXiv` 2024–2026 papers (`Kauers-Moosbauer`, `Arai-Ichikawa-Hukushima`, `Khoruzhii-Gelß-Pokutta`, `AlphaEvolve`) for exact open rank gaps on small tensors:
     - Rectangular/square general matmul: `<3,3,3>` over $\mathbb{Z}$ (known 23), `<3,3,4>` (29), `<3,4,4>` (38 over $\mathbb{F}_2$ / 38 over $\mathbb{Z}$), `<2,4,5>` (33), `<2,5,5>` (40), `<3,3,5>` (36), `<3,4,5>` (47), `<4,4,4>` over $\mathbb{Z}$ (49) or $\mathbb{F}_2$ (47), `<3,3,6>` (40/42).
     - Structured matmul: `3x3` or `4x4` symmetric / triangular / Toeplitz / Hankel / commutator `[A, B] = AB - BA` / Jordan product `AB + BA` / `5x5` skew-symmetric / complex `2x2` or `3x3` matmul / quaternion matmul!
2. **Strict Exact Additive-Complexity / Nonzero-Count World Record at Optimal Rank:**
   - E.g. Laderman `<3,3,3>` rank-23 over $\mathbb{Z}$ (or $\mathbb{F}_2$) with strictly fewer additions than the best published CSE schedule, OR Strassen/Winograd/Smirnov `<2,3,3>`, `<3,3,4>`, `<4,4,4>` (over $\mathbb{F}_2$ rank 47 or $\mathbb{Z}$ rank 49), OR `3x3` symmetric / `4x4` symmetric / `3x3` commutator!

## Exactness Discipline
- Check EVERY bilinear tensor coordinate exhaustively (`0` mismatches) over the exact target ring ($\mathbb{Z}$, $\mathbb{F}_2$, or $\mathbb{F}_3$ — NO floating-point approximation!).
- Verify exact nonzero count and exact straight-line addition count (and verify published competitor bounds honestly).
- Keep your FINAL message **<= 6 KB** with the complete exact witness!
