Perform a FAST, rigorous Law-4 prior-art audit (target <= 120 seconds!) on three specific mathematical claims produced by our Brouwer's Conjecture strike (`LPI-274A` & `LPI-274A2`):

1. **Claim A (`hub_peeling` / `brouwer_k_hubs`):** Removing a dominating vertex (degree `n-1`) or `k` hubs proves Brouwer's Laplacian eigenvalue sum conjecture `S_k(G) <= m + k(k+1)/2` for graphs with `k` universal vertices / high-degree cover.
2. **Claim B (Exact Join-Gap Invariance):** For every graph `H` and every `k >= 2`, `gap_k(K_1 join H) = gap_{k-1}(H)` identically, where `gap_k(G) = m(G) + k(k+1)/2 - S_k(G)`.
3. **Claim C (Non-Split Brouwer Gap Constant `2 - sqrt(2) ~ 0.585786`):** Among non-split graphs (graphs containing an induced `2K_2`, `C_4`, or `C_5`), is there a known positive lower bound on `gap_k(G)`, or known extremal families `K_{k-2} join (C_4 + p pendants)` achieving `inf gap_k(G) <= 2 - sqrt(2)` (or smaller, e.g., `0` or something between `0` and `2 - sqrt(2)`)? Specifically check: Haemers-Mohammadian-Tayfeh-Rezaie (2010), Mayank (2010), Rocha (2020), Cooper (2021), Du-Zhou (2012), Chen (2018/2019), Ganie-Pirzada-et al., Helmberg-Trevisan (2015), Torres-Trevisan, Berikkyzy et al., and recent 2022-2026 arXiv papers on Brouwer's conjecture, threshold/split graphs, and `S_k(G)` equality/near-equality cases!

## Fast Search Strategy (USE DIRECT API QUERIES, DO NOT HANG!)
Write a small Python script using `urllib.request` to query BOTH:
- `https://export.arxiv.org/api/query?search_query=...&max_results=25` (for `Brouwer conjecture Laplacian`, `Laplacian eigenvalue sum split`, `Brouwer conjecture join`, `Brouwer conjecture threshold`, `S_k(G) Laplacian`)
- `https://api.openalex.org/works?search=...&per-page=25` (same queries + Haemers Mohammadian Tayfeh-Rezaie, Mayank, Du Zhou, Cooper, Rocha, Ganie, Berikkyzy)
Check titles, years, authors, DOIs, arXiv IDs, and abstracts directly (and download 1-3 key arXiv HTML/abstracts if directly relevant to Claims B or C).

## Required Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/PRIOR_ART_BROUWER_274A.md` (<= 80 lines, crisp, zero em/en dashes) with:
- Exact verdict per Claim A, B, C (`N0` known / `N1` clean formalization or partial sharpening / `N2` genuinely open or unreported in checked literature, noting exact coverage bounds!).
- Exact citations (authors, year, title, arXiv/DOI) for every known prior theorem (especially split graphs, threshold graphs, join operations, `K_1 join H`, equality cases for `gap_k = 0`, and any known non-split gap / `2 - sqrt(2)` or smaller counterexample families).
- One concrete line stating what would genuinely qualify as `N2` for `LPI-274A2`.
