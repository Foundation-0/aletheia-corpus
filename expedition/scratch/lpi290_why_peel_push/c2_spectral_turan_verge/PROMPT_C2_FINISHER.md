You are completing **Cluster 2: Rank-3 Spectral Turán × Verge Copositivity** (`./PROMPT_C2_SPECTRAL_TURAN.md`).

In the previous turn, you already generated the exhaustive graph tables and experiments inside `./work/` (`all_w3_n2..n10.txt`, `all_w4_n2..n9.txt`, `circ.txt`, `cone4_*.txt`, scripts, etc.) and hit the wall-clock timeout right before writing the final deliverables.

### Strict Scope & Budget (<= 8 minutes total)
Stay strictly inside `./` (`./inputs/` and `./work/`). Do NOT browse outside it, and do NOT regenerate the large graph tables in `./work/`!
1. Inspect your existing scripts/outputs in `./work/` to recover every exact result you already computed (minimal $n_{\min}$, sharpest exact rational ratio, $\omega = 4$ / $K_5$-free results, exhaustive vertex-weighted / unweighted blow-up sweep up to $n=9$, and 2D vs 3D geometric obstruction!). Run only fast verification/finalization commands (`<= 90 seconds` total).
2. Finish and verify ALL four required deliverables inside `./`:
   - `./bridge4_verge_copositivity.py` (clean exact-rational adapter using `./inputs/meta_search.py` and `./inputs/meta_firewall.py` on $(1 - 1/\omega)K - A \circ K^+$, with negative controls: rank-2 stays $\le 1/2$, non-$K_4$-free tamper rejected).
   - `./verify_cluster2_exact.py` (verifying minimal witness, $\omega=4$ result if found, unweighted check, and tamper rejections in 3-mode R4: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, bit-identical stdout SHA-256, zero `__pycache__`).
   - `./WeightedSpectralTuranCounterexample.lean` (compiled cleanly with `lean`, `rc=0`, `0 sorry`, `#print axioms` checked!).
   - `./WHY_PEEL_SPECTRAL_TURAN_VERGE.md` (full recursive Why-Peel with T1–T4 table + all verified results; zero em/en dashes, zero host paths) and `./RECEIPT_CLUSTER2.md` (`<= 18 lines` with SHA-256s, $n_{\min}$, exact ratios, $\omega=4$ verdict, unweighted kill-gate verdict, Verge benchmark result, Lean compile/axioms, and 3-mode R4 hash).
3. Do NOT leave any `__pycache__` directories behind.
