Write ONLY the complete, self-contained, journal-grade manuscript `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/PROOF_NONSPLIT_BROUWER_K2.md` and pass `verify_apros_gate.py --dupes`.

IMPORTANT SPEED RULES:
- Do NOT re-run `bfs_exact.cpp`, do NOT re-run `test_nonsplit_gap.py`, and do NOT read the source code of `verify_apros_gate.py`! All verification runs are handled separately.
- Read ONLY the local files you need in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer`: `REPORT_LPI274A2_NONSPLIT_JOIN.md`, `PRIOR_ART_BROUWER_274A.md`, `BrouwerSharpBounds.lean`, the top/bottom of `work/cert_exact.txt`, and the exact Sylvester-inertia certification logic in `work/bfs_exact.cpp`.
- Stay strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer` (plus running `verify_apros_gate.py`). Zero WebSearch, zero parent-dir `ls`.

### Required Mathematical Content (closing EVERY blinded referee note)
1. **Main Theorem (`gap_2(G) > 2 - sqrt(2)` for every simple non-split graph `G`):**
   - Exact definition: `gap_2(G) = m(G) + 3 - S_2(G)`, where `S_2(G) = mu_1(G) + mu_2(G)` is the sum of the two largest Laplacian eigenvalues of `G`.
   - Sharpness and non-attainment: `inf { gap_2(G) : G non-split } = 2 - sqrt(2)`, strictly never attained, approached by `Q_{p,0} = C_4 + p` pendants as `p -> infty`.
2. **Prior-Art Positioning (Honest Scope):**
   - Kothari & Tudose (June 2026, `arXiv:2606.12197v1`): settled ordinary Brouwer's conjecture (`gap_k(G) >= 0`).
   - Cooper (2021): join invariance of `gap_k` for `1 <= k <= h` (with `+1` shift at `k = h + 1`).
   - Zheng, Chang, & Li (2015, Lemma 3.3): exact cubic for `Q_{p,0}` showing `lim_{p->infty} gap_2(Q_{p,0}) = 2 - sqrt(2)`.
   - Yuan & Zhang (Sep 2026, `arXiv:2609.31355`, Remark 4.9): signless-Laplacian contrast (not ordinary Laplacian).
   - State clearly that this is a computer-assisted proof combining exact Lean 4 (`BrouwerSharpBounds.lean`, zero imports, zero sorry) with an exact zero-float integer `LDL^T` Sylvester-inertia Step 6 search (`work/bfs_exact.cpp` -> `work/cert_exact.txt`).
3. **Complete Self-Contained Steps 0 to 6:**
   - **Step 0 & Step 1:** Split vs non-split characterization (`2K_2, C_4, C_5` forbidden induced subgraphs), reduction to connected minimal non-split graphs / join invariance and apex peeling (`d_1 < n - 1`).
   - **Step 2:** Exact bounds for `Q_{p,0}` and `C_4`/`C_5`/`2K_2` base families, formally backed by `BrouwerSharpBounds.lean`.
   - **Step 3 (COMPLETE EXPLICIT DERIVATION):** Full explicit proof of the degree and edge-count cutoffs (`d_1 <= 29`, `d_2 <= 11`, `d_3 <= 5`, `m <= 80`, plus explicit handling of `m = 1` / low-degree boundary cases) so zero steps are left to the reader!
   - **Step 4:** Exact twin-class quotient reduction (`R_{ii} = d_i`, `R_{ij} = -m_j`) and symmetrization `K = D_m R = diag(m_i d_i) - D_m A_Q D_m` showing exact spectral equivalence on the non-twin subspace and why `n_neg(p D_m - r K) == #{ eigenvalues of R > p/r }`.
   - **Step 5 (COMPLETE EXPLICIT DERIVATION):** Full explicit monotonicity / hereditary edge-deletion proof showing why pruning any twin-class state `H` satisfying `m(H) - S_2(H) > 2 - sqrt(2)` can NEVER discard a descendant `G` with `gap_2(G) <= 2 - sqrt(2)` (via Laplacian Weyl/Courant-Fischer monotonicity under edge addition and exact accounting of the `+3` constant).
   - **Step 6 (EXACT ZERO-FLOAT CERTIFICATE SPEC):** Exact specification of `work/bfs_exact.cpp` and `work/cert_exact.txt`: untrusted float hint -> exact symmetric integer `LDL^T` Sylvester-inertia verification with ZERO floating-point trust; exact handling of zero-margin `H = C_8` (`8 - S_2(C_8) = 2 - sqrt(2)`) and all `421` conservatively retained undecided states; exact certified tallies (`30,188,988` children, `21,558,288` pruned-certified, `0` pruned-uncertified, `845,569` non-split, `0` non-split-uncertified, `total 887,428`, empty frontier at `m = 43`, certified global minimum non-split `gap_2 >= 610054130/1000000000`, denominator histogram `10..10^6`) and exact reproduction commands.

### Prose & Hygiene Gate (MANDATORY)
- Write clear, direct, concise mathematical prose in Ahraz's voice (British or neutral technical register, no fluff, no stock intros).
- ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`).
- ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), ZERO model/vendor/CLI names, ZERO `[REDACTED_SECRET:unix_home_path]` host paths.
- After writing `PROOF_NONSPLIT_BROUWER_K2.md`, run:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/PROOF_NONSPLIT_BROUWER_K2.md`
  and fix any failure or warning until it outputs `0 failure(s), 0 warning(s)`.
