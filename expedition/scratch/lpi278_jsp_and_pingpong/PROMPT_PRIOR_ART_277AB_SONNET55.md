# Law-4 Prior-Art & Novelty Audit: LPI-277A (Brouwer k>=3) and LPI-277B (Positive/Negative Square Energy)

## Target Reports to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3/REPORT_BROUWER_K3.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/pos_sq_energy/REPORT_SQUARE_ENERGY.md`

## Mission (Strict Law 4: Zero Title-Memory, Verify Actual Published Statements)
For EVERY proved theorem in both reports, perform a genuine literature search (arXiv, journals, Elphick-Farber-Goldberg-Wocjan 2016, Elphick-Linz, Abiad-et-al, Zhang, Liu, Wang, Haemers-Mohammadian-Tayfeh-Rezaie, Du-Zhou, Mayank, Cooper, Rocha, Kothari-Tudose, etc.) to determine whether each theorem is already published (`N0`), strengthens/generalizes a known result (`N1`), or is genuinely new (`N2` — with bounded search scope honestly stated).

Specifically check:
### A. LPI-277A (`REPORT_BROUWER_K3.md`)
1. Universal upper bound $c_k \le 2 - \sqrt{2}$ for every $k \ge 2$ via $K_{k-2} \vee (C_4 + p\text{ pendants})$.
2. Every non-split cograph has $\operatorname{gap}_k(G) \ge 1$ for all $0 \le k \le n$ (sharp for $1 \le k \le n-2$). Note: Mayank / Du-Zhou proved $\operatorname{gap}_k \ge 0$ for cographs, and Brouwer conjecture equality cases for cographs/threshold graphs are studied — did anyone prove the uniform $\ge 1$ gap for ALL non-split cographs and all $k$?
3. Compactness theorem + hub-limit functional $\Phi_\ell(H, \Delta)$ + proof that all $\ell \le 1$ limit configurations have value $\ge 2 - \sqrt{2}$ (equality only at $P_3$).
4. Exact certification of all non-split graphs $n \le 10$ across all $1 \le k \le n$.

### B. LPI-277B (`REPORT_SQUARE_ENERGY.md`)
1. Theorem 1: $s^+(G) \ge ab \ge n - 1$ for every join $G_1 \vee G_2$ (with equality characterization).
2. Lemma 3: Edge-module lemma for $s^-$ on a $K_{p,q}$ module via smooth twin-weight trace derivative $\frac{d}{dt} s^-(B_t) = -2 \operatorname{tr}(N_t B_t')$.
3. Theorems 5 & 6: $s^-(G) \ge n - 1$ for every connected cograph, and $s^-(G) \ge n$ for every connected cograph with no dominating vertex (sharp at $C_4$). Check whether Elphick et al. / Linz / Abiad / Zhang / Akbari already proved $s^- \ge n - 1$ for cographs or threshold/multipartite graphs!
4. Theorem 7: $s^-(G) \ge n$ for joins with matched independent partitions.
5. Theorem 8: Bollobas-Nikiforov bound + equality characterization for complete multipartite graphs ($r \ge 3$).
6. Proposition 9: Star plus triangle has $s^- - (n-1) \to 0$ (no positive constant gap exists for non-tree non-complete graphs).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/`)
- `PRIOR_ART_277AB_FULL.md` (full theorem-by-theorem prior-art table with exact citations, URLs/DOIs, and honest `N0`/`N1`/`N2` tags; zero em/en dashes)
- `PRIOR_ART_277AB_SUMMARY.md` (`<=30` lines executive summary table)
