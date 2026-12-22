# LPI-283-G2 (GREEN Pure Spectral Graph Theory): Brouwer's Conjecture at k = 3 (S_3(G) <= e(G) + 6)

**Domain:** Pure spectral graph theory (Laplacian eigenvalue sums `S_k(G) = sum_{i=1}^k mu_i(G)` vs `e(G) + binom(k+1, 2)`).

## Existing Local Context to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/`:
- `REPORT_LPI274A_BROUWER.md`
- `PRIOR_ART_BROUWER_274A.md`
- `PROOF_NONSPLIT_BROUWER_K2.md`
- `BrouwerSharpBounds.lean`
- `probe_brouwer_open.py`

## Scientific Objective
Push beyond our existing `k = 2` non-split results to attack the sharpest open slice of **Brouwer's Laplacian eigenvalue-sum conjecture at `k = 3`**:
`S_3(G) = mu_1(G) + mu_2(G) + mu_3(G) <= e(G) + 6`
(and its general-`k` structural mechanism).

1. **Exact Structural Attack on `k = 3`:**
   - Identify the exact structural/spectral bottleneck where previous bounds (`Grone-Merris`, `Haemers-Mohammadian-Tayfeh-Rezaie`, `Fritscher et al.`, threshold/split/regular/bipartite classes, and our `k = 2` non-split inequality) leave a gap at `k = 3`.
   - Derive and prove a **genuinely new, sharp mathematical theorem** closing a concrete open graph family for `k = 3` (or proving a strictly tighter universal upper bound `S_3(G) <= e(G) + 6 + delta` / exact characterization of extremal near-equality graphs with `S_3(G) > e(G) + 5`). Be 100% honest about prior art (`PRIOR_ART_BROUWER_274A.md`) — tag novelty `N0`/`N1`/`N2` strictly.
2. **Exact-Arithmetic / Rational-Certificate Python Verifier (`verify_brouwer_k3_gap.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/brouwer_k3/verify_brouwer_k3_gap.py` (ZERO bare `assert`s — use `raise RuntimeError(...)`; must pass all 3 R4 modes `-I -B`, `-I -O -B`, `-I -B -W error` with identical stdout SHA-256).
   - Verify your inequality / theorem exhaustively on all connected graphs up to `n = 8` (or explicit extremal families up to `n <= 24`: split, near-split, threshold + perturbation, complete bipartite + pendant, lollipop, broom, sun, regular/strongly-regular families), using exact `int`/`Fraction` characteristic-polynomial / Schur / Sturm / Cauchy-interlacing certificates (zero floating-point claims for proofs!).
3. **Standalone Lean 4 Theorem Draft (`BrouwerK3Bounds.lean`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/brouwer_k3/BrouwerK3Bounds.lean` formalizing the core algebraic/spectral/degree-sum lemma(s) with ZERO `sorry` (verify with `lean` / `lake` if available in the environment, or explicitly mark compile status).
4. **Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/brouwer_k3/`):**
   - `REPORT_LPI283_G2_BROUWER_K3.md` (full proof, exact constants, honest prior-art separation, falsifiers, and next `k >= 4` unlock)
   - `RECEIPT_LPI283_G2.md` (**strictly <= 30 lines**: Verdict, exact theorem statement, novelty tag, exact check counts, verifier SHA-256, 3-mode R4 stdout SHA-256, Lean status)
   - `verify_brouwer_k3_gap.py` & `BrouwerK3Bounds.lean`.
