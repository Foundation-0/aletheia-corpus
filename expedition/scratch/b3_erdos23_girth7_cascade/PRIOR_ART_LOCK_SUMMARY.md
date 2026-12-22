# Stream A Receipt: Prior-Art Lock (2026-12-22)
Full evidence: PRIOR_ART_LOCK_EGS92.md (same directory).
1. EGS 1992 full text NOT obtained. Verified only via zbMATH summary (Zbl 0785.05052) and BCL 2021 quotes of EGS Thm 3 and Thm 7. EGS = dense (>= n^2/5 edges), 3-chromatic-L-free, n^2/25 - o(n^2), pentagonlike structure + stability. No C_7 or odd girth >= 7 content in what I could read.
2. FS survey (arXiv:1306.5167) Conj 14.12 verbatim: (2k+1)n vertices, odd girth >= 2k+1 => bipartite after <= n^2 deletions. Cites EFPS and EGS only for the triangle-free case. Thm A is the k=3 case. (Conj 14.11 is a different induced-cycle-count conjecture.)
3. No paper found proving D_2 <= N^2/49 for {K_3,C_5}-free, any k>=3 case, or any #C_5 threshold giving N^2/25. Best bound on record for odd girth >= 7 is the generic triangle-free N^2/23.5 (BCL 2021); FHM 2021 has unspecified constants only.
4. AES 1974 (delta > 2n/7 => bipartite) and homomorphism theorems are min-degree results, recalled not fetched; not overlapping with unconditional D_2 <= N^2/49.
5. erdosproblems.com/23 (live 2026-12-22): open, last edited 18 Jan 2026, 3 comments (n=1 sanity only), 0 proof claims. erdosproblems.ai/problems/23: Open, three partial claims, none settles it.
6. formal-conjectures 23.lean exists: `erdos_23` (triangle-free, 5n, <= n^2) open; n1/n5/blowupC5 variants. No odd-girth, C_7, or C_5-count statement. Ours is a different statement (Fin N adj, 2-colouring, N*N >= 49*mono).
7. math0 PR #309: OPEN, MERGEABLE, REVIEW_REQUIRED, 0 comments, CodeQL checks all SUCCESS. Issues #173 (Erdos solves list) and #54 (Breakthrough Tracker) open; contents not fully read.
8. Template: math0/templates/paper.tex. Palomar spec example: results/oeis-all-r-fuss-catalan-quasimodular/ (comparator.json, formalization.yaml, Challenge/Solution.lean) + .github/workflows/palomar-preflight.yml.
9. Tooling limits: arXiv API returned empty for all queries; OpenAlex/zbMATH/erdosproblems worked. Semantic Scholar was rate limited (429).
10. VERDICT: Thm A = OPEN_CONJECTURE_SOLVED_N2, PROVISIONAL (k=3 of Conj 14.12; do NOT say it solves #23). Thm B = N1. Upgrade to firm N2 requires the EGS 1992 PDF grep.
11. Wording rule: keep proved theorem / registry note / open conjecture separate; cite as "attributed to Erdos in [FS13, Conj 14.12]".
12. Citation discrepancy: erdosproblems cites Er92b (Matematiche 1992) while FS cites Erdos 1986 (Graphs Combin. 2); neither checked at primary level.
