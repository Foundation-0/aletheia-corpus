# Prior-Art Lock (Stream A, SOP-29 Rule #1): EGS 1992, odd girth >= 7, registries, PR #309
Run date: 2026-12-22. Scope: Law-4 lock for Theorem A (odd girth >= 7 => D_2 <= N^2/49) and Theorem B (#C_5 <= N^5/60000 => D_2 <= N^2/25).

## 0. Honest limits (read first)
- The full text of EGS 1992 was NOT obtained. No open copy was found (OpenAlex record is a thin zbMATH stub with no PDF; REAL/Renyi pages did not yield a PDF). What I verified is the zbMATH Open **author summary** (Zbl 0785.05052) plus exact statements of EGS results as quoted in BCL 2021 (arXiv:2103.14179) and the Furedi-Simonovits survey (arXiv:1306.5167). So the EGS audit is "summary-level, cross-confirmed by two citing papers", not a page-by-page audit.
- Absence of a hit is not proof of absence. The arXiv API returned empty bodies for every query this run (rate limit or block); I relied on OpenAlex, zbMATH, erdosproblems.com, erdosproblems.ai, and PDFs fetched directly.
- Items marked RECALLED below come from my background knowledge and were NOT fetched this run. Do not cite them without checking.

## 1. Proved theorem vs registry vs open conjecture (strict separation)
| Class | Item | Source actually read |
|---|---|---|
| PROVED | EFPS 1988: triangle-free, n vertices, m edges: D_2(G) <= min{ m/2 - 2m(2m^2-n^3)/(n^2(n^2-2m)), m - 4m^2/n^2 } <= n^2/18 | BCL 2021 Thm 1 (quoted from arXiv:2103.14179 PDF text). EFPS full text itself not re-read this run (prior note: Renyi PDF, no odd-girth content). |
| PROVED | EGS 1992 (summary): L any 3-chromatic graph, G_n L-free on n vertices with >= n^2/5 - o(n^2) edges => bipartite after deleting <= n^2/25 - o(n^2) edges. Also: exists "pentagonlike" H_n with e(H_n)=e(G_n) needing more deletions, plus a stability theorem (D(G_n) <= D(H_n) - c n^2, or G_n structurally near pentagonlike). | zbMATH Open Zbl 0785.05052 summary (fetched). |
| PROVED | EGS 1992 Thm 3 (as quoted): K_3-free G on n vertices with >= n^2/5 edges => exists unbalanced C_5 blow-up H with D_2(G) <= D_2(H). | BCL 2021 text, "Theorem 3 (Erdos, Gyori, Simonovits [5])". |
| PROVED | EGS 1992 Thm 7 (as quoted): D_2 / n^2 is non-decreasing under blow-up, used to reduce to large n. | BCL 2021 eq. (8) citing "[5, Theorem 7]"; exact wording of Thm 7 not seen. |
| PROVED | BCL 2021: triangle-free => D_2 <= n^2/23.5 (i.e. 1.064 n'^2 with n = 5n'); conjecture n^2/25 verified for edge density <= 0.2486 and >= 0.3197. | arXiv:2103.14179 abstract (fetched). |
| PROVED | FHM 2021 (arXiv:2102.10220): h(G,k) = O_r(n^2/k^(r+1)) for odd girth > 2r+1; constants unspecified; no 1/49 form. | PDF text grepped: only odd-girth/k-colorability statements and the n^2/25 conjecture remark. |
| REGISTRY (not a proof) | erdosproblems.com/23: status open; states Er92b question for (2k+1)n vertices, odd cycles >= 2k+1, delete <= n^2 edges; best known 1.064 n^2 (BCL21). Page last edited 18 Jan 2026; 3 comments (Feb 2026, Hunter / StijnC): only the n=1 sanity check of the general-k statement, no proofs, no claims (Proof claims (0)). | Live fetch 2026-12-22, including the forum thread page. |
| REGISTRY (not a proof) | erdosproblems.ai/problems/23: status Open. "Falsifiable". Lists three PARTIAL claims: BCL density ranges, Ferudun finite-range claim, Plasma AI density-tail claim. "None settles the question." Cites Er92b as "Some of my favourite problems in various branches of combinatorics", Matematiche (Catania) 1992, 231-240. | Live fetch 2026-12-22. |
| OPEN CONJECTURE | FS survey (arXiv:1306.5167) Conj. 14.12 (attributed to Erdos [75] = "Two problems in extremal graph theory", Graphs Combin. 2 (1986) 189-190): graph on (2k+1)n vertices, odd girth >= 2k+1 => bipartite after omitting <= n^2 edges. Survey: "very famous"; "best known results here, for k = 1 [sic], see EFPS [77] and EGS [81]". Nothing for k >= 3. | Survey PDF text lines 3763-3767, [75],[77],[81] bibliography, fetched. |
| OPEN CONJECTURE (different problem, do not conflate) | FS Conj. 14.11 (Erdos [75]): odd girth 2k+1 on (2k+1)n vertices => at most n^(2k+1) induced (2k+1)-cycles. Solved for k=2 (Gyori, HHKNR) per survey text; not our statement. | Survey lines 3758-3760 and following sentence. |
| OPEN CONJECTURE | Erdos n^2/25 triangle-free conjecture (k=2). Theorem B is a conditional version of it, not a solution. | erdosproblems.com/23. |

Citation discrepancy to flag: erdosproblems.com cites [Er92b] (Matematiche 1992) for the general (2k+1) question; the FS survey cites Erdos 1986 (Graphs Combin. 2). Both are unverified at primary level here. In the final paper cite the survey's Conjecture 14.12 by number and say "attributed to Erdos by [FS13]".

## 2. Direct answers to the Stream A questions
1. What EGS 1992 proves: dense (>= n^2/5 edges) L-free graphs for any 3-chromatic L: n^2/25 - o(n^2) bound and pentagonlike extremal structure plus stability; the K_3 case includes the "reduce to an unbalanced C_5 blow-up" theorem. It is **edge-density-conditioned and about C_5 blow-ups**. Nothing in the summary or in the two citing quotes mentions C_7, odd girth >= 7, or a {K_3,C_5}-free hypothesis. Caveat: summary-level only.
2. Any paper proving D_2 <= n^2/49 for {K_3,C_5}-free graphs, or any dedicated odd-girth >= 7 bound better than the generic triangle-free bound: **none found** (FS survey 2013, BCL, FHM, OpenAlex citing sets of EFPS/EGS/BCL, OpenAlex full-text searches on 2026-12-22, prior notes' ~104 citing works). Best usable bound for odd girth >= 7 on the record is the triangle-free one: n^2/23.5 (BCL 2021), which improves the older n^2/18 (EFPS 1988). FHM gives an unspecified-constant O(n^2/k^(r+1)) form only.
3. Any proof of n^2/(2k+1)^2 for any k >= 3: none found. Any "#C_5 <= c n^5 => D_2 <= n^2/25": none found. Pentagon-count literature (Bollobas-Gyori 2007; Hatami-Hladky-Kral-Norine-Razborov 2013, N^5/1024 flag bound for #C_5) bounds the count, not D_2. Open-text search for "C_5 count threshold ... n^2/25" returned 0 OpenAlex hits.
4. Homomorphism / minimum-degree theorems vs unconstrained D_2 (kept distinct):
   - Andrasfai-Erdos-Sos 1974, Discrete Math 8, 205-218 (RECALLED, not fetched): odd girth >= 2k+1 and min degree > 2n/(2k+1) => bipartite. For k=3 that is delta > 2n/7. This is a min-degree structural threshold; it says nothing about how many edges must be deleted in graphs with delta <= 2n/7. It does not imply D_2 <= n^2/49.
   - Jin, Brandt, Thomassen, Chen-Jin-Koh, Haggkvist etc. (RECALLED, not fetched): homomorphism / chromatic number of triangle-free or {K_3,C_5}-free graphs of large min degree to Vega graphs / C_7-type targets. Again min-degree conditioned and about colourings/homomorphisms, not edge deletion in general graphs.
   - EGS 1992: edge-density >= n^2/5 (not min degree), n^2/25 for the triangle-free/3-chromatic-L case.
   - Our Theorem A: unconditional (no degree or density hypothesis) on {K_3,C_5}-free graphs, D_2 <= N^2/49, sharp on balanced C_7 blow-ups (Lean: `c7_blowup_sharp`).
5. Other 2026 items seen via OpenAlex and not read in detail (flag for Stream B/C if desired): "Asymmetric Results About Graph Homomorphisms" (RSA, W4416045371, 2026, title only); de Oliveira Neto Zenodo 10.5281/zenodo.23987646 (Erdos 23, C_21 region, pentagon criteria; self-described partial, cites EGS stub); Zenodo "Six/Five references suffice for cuts in triangle-free graphs on 25 vertices" (W7251228301, W7252149139; N=25 only, titles only). None appears to concern odd girth >= 7.

## 3. Comparison table
| Result | Hypothesis | Conclusion | Overlap with Thm A / B |
|---|---|---|---|
| AES 1974 (recalled) | odd girth >= 7, delta > 2n/7 | bipartite | none (min degree, qualitative) |
| EGS 1992 | L-free (L 3-chromatic), e >= n^2/5 - o(n^2) | D <= n^2/25 - o(n^2), pentagonlike structure | dense range only, k=2 only |
| EFPS 1988 | triangle-free | D_2 <= n^2/18 (with edge-dependent refinement) | generic bound, weaker than Thm A for odd girth >= 7 |
| BCL 2021 | triangle-free | D_2 <= n^2/23.5; n^2/25 for density <= .2486 or >= .3197 | generic; Thm B hypothesis (low #C_5) not treated |
| FHM 2021 | odd girth > 2r+1 | O_r(n^2/k^(r+1)) | unspecified constants |
| FS Conj 14.12 | odd girth >= 2k+1, (2k+1)n vertices | <= n^2 deletions | k=3 is exactly Thm A (conjecture, no proof in survey) |
| Thm A (ours) | {K_3,C_5}-free | D_2 <= N^2/49, sharp | = FS Conj 14.12 at k=3 |
| Thm B (ours) | triangle-free, #C_5 <= N^5/60000 | D_2 <= N^2/25 | no prior hit; conditional version of open n^2/25 |

## 4. formal-conjectures comparison (google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/23.lean, read via gh api)
- File exists. Main statement `erdos_23` is `@[category research open, question]`, sorry: for all n, V with card V = 5n, G triangle-free, exists H <= G bipartite with `(G.edgeFinset \ H.edgeFinset).card <= n^2`. Variants: n1 (5 vertices), n1_tight, n5 (25 vertices, `research solved`, sorry, from BCL + McKay catalogue), n5_tight, `blowupC5_tight`. A closing TODO says remaining variants are not yet added.
- No odd-girth / (2k+1)n general-k statement, no C_7, no C_5-count statement in the file. Our Theorem A (k=3) and Theorem B have no counterpart there.
- Statement shape differs from ours: theirs uses Mathlib `SimpleGraph`, `CliqueFree 3`, `IsBipartite` subgraph H with card of deleted edges <= n^2 and |V| = 5n (divisibility baked in). Ours (`Erdos23EndToEnd.lean`, branch `origin/study/erdos23-odd-girth-7-sharp`) uses `adj : Fin N -> Fin N -> Bool`, a 2-colouring S with `49 * monoEdges <= N*N` (monochromatic edges, equivalent to deleting them), valid for all N. Bridge lemma "2-colouring with <= t monochromatic edges <=> bipartite subgraph deleting <= t edges" should be stated explicitly if we ever want to match `erdos_23` form; not checked in this run.
- Also: our Theorem A is not an answer to `erdos_23` (k=2 / triangle-free). Do not present it as such.

## 5. Foundation-0/math0 state (2026-12-22)
- PR #309 "Add end-to-end Lean 4 proof of Erdos odd-girth >= 7 bipartization (N^2/49) and low-C5 bound": state OPEN, mergeable MERGEABLE, reviewDecision REVIEW_REQUIRED, comments 0, checks: CodeQL (python, actions, summary) all SUCCESS; updatedAt 2026-12-22T01:27:09Z. Files in branch `study/erdos23-odd-girth-7-sharp`: studies/erdos23-odd-girth-7-sharp/{Erdos23Bounds.lean, Erdos23EndToEnd.lean, README.md, REPORT_ERDOS23.md, verify_erdos23.py}. Lean theorems seen: `erdos_odd_girth_7_bipartization` (Thm A), `erdos23_low_c5_bipartization_ordered` (6000 * orderedC5 <= N^5), `erdos23_low_c5_bipartization` (60000 * countC5 <= N^5), `c7_blowup_sharp`.
- Open issues of interest: #173 "Erdos Problems: Solves, Records, and Open-Problem Progress" (3 comments; lists "Our results on Erdos problems"; no #23 entry seen in first 1500 chars) and #54 "[Breakthrough Tracker] Active Exact-Arithmetic Witnesses, Formal Obstructions & Cross-Domain Bridges" (40 comments). Neither was read in full. Tracker entry for PR #309 not confirmed.
- Template: [REDACTED_SECRET:unix_home_path]/Projects/math0/templates/paper.tex (the only top-level template). Example papers: results/erdos142-erdos-142/paper.tex, results/erdos319-erdos-319/paper.tex, results/erdos409-erdos-409-parts-i/paper.tex, results/oeis-a005590/paper.tex (others under results/*/paper.tex).
- Palomar spec example: results/oeis-all-r-fuss-catalan-quasimodular/ with comparator.json, formalization.yaml, Challenge.lean, Solution.lean, VerifyAxioms.lean, axiom_audit.log, SHA256SUMS, lakefile.toml; workflow .github/workflows/palomar-preflight.yml (calls PalomarRegistry/PalomarSubmission submission.yml, execution_profile palomar-standard-v1). Not yet inspected in detail: contents of comparator.json / formalization.yaml.

## 6. Final Law-4 verdict
- Theorem A: **OPEN_CONJECTURE_SOLVED_N2, PROVISIONAL** (k=3 instance of FS Conj. 14.12). No prior proof found in any source reached. Residual risk: EGS 1992 full text unread (summary says nothing on C_7 / odd girth, and the Erdos-problem registry and FS survey, which cite EGS only for k=1, would be wrong to omit a k=3 result there), and unfetched arXiv 2025-26 papers. Wording rule: say "k=3 case of a conjecture attributed to Erdos [FS13, Conj 14.12]", never "solves Erdos Problem 23" (#23 is the k=2 question and stays open).
- Theorem B: **N1** (new conditional strengthening, no prior hit). Not a resolution of #23.
- Sharpness (C_7 blow-up): standard and elementary; treat as folklore/inference, not a novelty claim.
- To upgrade to firm N2: obtain EGS 1992 PDF (Renyi library or Budapest proceedings scan) and grep for "C_7", "odd girth", "pentagon-free".
