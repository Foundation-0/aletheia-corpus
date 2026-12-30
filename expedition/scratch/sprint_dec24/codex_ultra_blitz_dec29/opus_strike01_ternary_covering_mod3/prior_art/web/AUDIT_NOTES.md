# Prior-art audit: ternary and mixed binary/ternary covering-code bounds

Audit date: 2026-12-29. All fetches were made between 2026-12-29T22:22Z and 22:35Z UTC. Each `<file>.meta.json` in this directory records the exact time, URL, sha256 and HTTP Last-Modified for that file. No mathematics was done here: every value below is transcribed from the cited source. "Claimed" means unrefereed and not checked by me.

Notation: K_3(n,R) is the pure ternary case. K(t,b,R) has t ternary and b binary coordinates. **Watch out:** Shao et al. (§3.2) write (b,t;R) with the binary count first. Every value below has been converted to K(t,b,R).

---

## 1. Leaps in Bounds (leapsinbounds.org)

- Family page: https://leapsinbounds.org/families/covering-code/ (file `leaps_family_covering-code.html`). It says "211 constants, 50 known exactly, Last improved 2026-12-28". It covers q = 2..5 with q^n <= 3^14, so for **ternary only n <= 14**.
- URL pattern for one constant: `https://leapsinbounds.org/constants/covering-code-{q}-{n}-{R}/`.
- **The site has no ternary cells for n = 15..18.**
- **The site has no mixed binary/ternary cells.** Every constant ID has the form q-n-R, and the families list on /constants/ has no mixed-code family (`leaps_constants_index.html`).
- Bounds marked unverified: https://leapsinbounds.org/unverified/ (`leaps_unverified.html`). The "Leaps verification note" column below comes from that page.
- The Leaps repo notes file https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/notes/covering-code.md and the gaps file https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/literature/gaps.yml are saved here. They say "The ternary review (q = 3) is complete as of 2026-12-04" and "arXiv was searched through 2026-12-04". Hashimoto's exact rational SDP certificates are cited there as doi:10.5281/zenodo.24867132 (the Lean/software record), which is a different record from the preprint 10.5281/zenodo.24867073.

### 1.1 Ternary cells n = 6..14, R = 1..3 (per-constant pages, fetched 2026-12-29)

| cell | lower | lower source (Leaps "discovery", date) | upper | upper source (Leaps "discovery", date) | Leaps verification note | URL |
|---|---|---|---|---|---|---|
| K3(6,1) | 71 | J. Linderoth, F. Margot and G. Thain, Improving bounds on the football pool problem by integer programming and high-throughput computing, INFORMS Journal on Computing 21 (2009) 445-457. [via Kéri 3_tables 2011] (2007-09-26) | 73 | P.J.M. van Laarhoven, E.H.L. Aarts, J.H. van Lint and L.T. Wille, New upper bounds for the football pool problem for 6, 7, and 8 matches, Journal of Combinatorial Theory, Series A 52 (1989) 304-312. (1988-03-02) — checked construction | L: verified only ≥60 | https://leapsinbounds.org/constants/covering-code-3-6-1/ |
| K3(6,2) | 16 | Certificate covering-code-3-6-2-lower-16, submitted by dkrotov (2026-12-19) — Lean proof | 17 | Football pool system (author unknown), Veikkaaja 1 (1961). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1961) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-6-2/ |
| K3(6,3) | 6 | W. Chen and I.S. Honkala, Lower bounds for q-ary covering codes, IEEE Transactions on Information Theory 36 (1990) 664-671. [via G.D. Cohen, S.N. Litsyn, A.C. Lobstein and H.F. Mattson, Jr., Covering radius 1985-1994, Applicable Algebra in Engineering, Communication and Computing 8 (1997) 173-239.] (1990) — Lean proof | 6 | H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95. (1991) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-6-3/ |
| K3(7,1) | 162 | Certificate covering-code-3-7-1-lower-162, submitted by cyanseek (2026-12-15) — Lean proof | 186 | P.J.M. van Laarhoven, E.H.L. Aarts, J.H. van Lint and L.T. Wille, New upper bounds for the football pool problem for 6, 7, and 8 matches, Journal of Combinatorial Theory, Series A 52 (1989) 304-312. (1988-03-02) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-7-1/ |
| K3(7,2) | 27 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 34 | P.R.J. Östergård, football pool system, Veikkaus-Lotto 21 (1988). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1988) — checked construction | L: verified only ≥26 | https://leapsinbounds.org/constants/covering-code-3-7-2/ |
| K3(7,3) | 11 | G. Kéri, K3(7,3) >= 11, a computer-aided result reported in his tables for covering codes (update of 2008-10-22). [via Kéri 3_tables 2011] (2008-10-22) | 12 | H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95. (1991) — checked construction | L: verified only ≥9 | https://leapsinbounds.org/constants/covering-code-3-7-3/ |
| K3(8,1) | 406 | Certificate covering-code-3-8-1-lower-406, submitted by cyanseek (2026-12-15) — Lean proof | 486 | P.J.M. van Laarhoven, E.H.L. Aarts, J.H. van Lint and L.T. Wille, New upper bounds for the football pool problem for 6, 7, and 8 matches, Journal of Combinatorial Theory, Series A 52 (1989) 304-312. (1988-03-02) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-8-1/ |
| K3(8,2) | 58 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 81 | H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95. (1991) — checked construction | L: verified only ≥54 | https://leapsinbounds.org/constants/covering-code-3-8-2/ |
| K3(8,3) | 16 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 27 | H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95. (1991) — checked construction | L: verified only ≥14 | https://leapsinbounds.org/constants/covering-code-3-8-3/ |
| K3(9,1) | 1070 | Certificate covering-code-3-9-1-lower-1070, submitted by cyanseek (2026-12-15) — Lean proof | 1269 | F. Di Pasquale and P.R.J. Östergård, An improved upper bound for the football pool problem for nine matches, Journal of Combinatorial Theory, Series A 102 (2003) 204-206. (2002-09-17) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-9-1/ |
| K3(9,2) | 133 | K. Hashimoto, Subfield-Linear Covering Codes, Residual-Fiber Patching, and Iterated Shell-Convolution Semidefinite Bounds, Zenodo preprint, December 2026. (2026-12-05) | 219 | P.R.J. Östergård, football pool system, Veikkaus-Lotto 7 (1989). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1989) — checked construction | L: verified only ≥130 | https://leapsinbounds.org/constants/covering-code-3-9-2/ |
| K3(9,3) | 31 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 54 | S. Rankinen, football pool system in Stora Tipsboken (Stockholm, 1986). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1986) — checked construction | L: verified only ≥26 | https://leapsinbounds.org/constants/covering-code-3-9-3/ |
| K3(10,1) | 2859 | Certificate covering-code-3-10-1-lower-2859, submitted by cyanseek (2026-12-15) — Lean proof | 3645 | H. Heikkonen, football pool system for 10 matches, Veikkaaja 10 (1967). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1967) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-10-1/ |
| K3(10,2) | 323 | W. Chen and I.S. Honkala, Lower bounds for q-ary covering codes, IEEE Transactions on Information Theory 36 (1990) 664-671. [via G.D. Cohen, S.N. Litsyn, A.C. Lobstein and H.F. Mattson, Jr., Covering radius 1985-1994, Applicable Algebra in Engineering, Communication and Computing 8 (1997) 173-239.] (1990) — Lean proof | 555 | R. Bertolo, P.R.J. Östergård and W.D. Weakley, An updated table of binary/ternary mixed covering codes, Journal of Combinatorial Designs 12 (2004) 157-176. (2003-02-19) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-10-2/ |
| K3(10,3) | 61 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 105 | R. Bertolo, F. Di Pasquale and F. Santisi, K3(10,3) <= 105, reported in Kéri's tables for covering codes (update of 2005-07-06). [via Kéri 3_tables 2011] (2005-07-06) | L: verified only ≥57; U: verified only ≤108 | https://leapsinbounds.org/constants/covering-code-3-10-3/ |
| K3(11,1) | 7844 | Certificate covering-code-3-11-1-lower-7844, submitted by cyanseek (2026-12-15) — Lean proof | 9477 | P.R.J. Östergård, New upper bounds for the football pool problem for 11 and 12 matches, Journal of Combinatorial Theory, Series A 67 (1994) 161-168. (1992-02-19) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-11-1/ |
| K3(11,2) | 729 | M.J.E. Golay, Notes on digital coding, Proceedings of the IRE 37 (1949) 657. [via Kéri 3_tables 2011] (1949-06) — Lean proof | 729 | J. Virtakallio, football pool system for 11 matches, Veikkaaja 27, 28 and 33 (1947). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1947) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-11-2/ |
| K3(11,3) | 129 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 243 | A. Ericson, football pool system in Tipslyktan 3 (Vordingborg, Denmark, 1974). [via H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95.] (1974) — checked construction | L: verified only ≥116 | https://leapsinbounds.org/constants/covering-code-3-11-3/ |
| K3(12,1) | 21554 | Certificate covering-code-3-12-1-lower-21554, submitted by cyanseek (2026-12-15) — Lean proof | 27702 | P.R.J. Östergård, New upper bounds for the football pool problem for 11 and 12 matches, Journal of Combinatorial Theory, Series A 67 (1994) 161-168. (1992-02-19) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-12-1/ |
| K3(12,2) | 1924 | Certificate covering-code-3-12-2-lower-1924, submitted by cyanseek (2026-12-15) — Lean proof | 2187 | Trivial or easy according to the secondary source. [via Kéri 3_tables 2011] (undated) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-12-2/ |
| K3(12,3) | 283 | K. Hashimoto, Subfield-Linear Covering Codes, Residual-Fiber Patching, and Iterated Shell-Convolution Semidefinite Bounds, Zenodo preprint, December 2026. (2026-12-05) | 657 | P.P. Rivas Soriano, K3(12,3) <= 657, reported in Kéri's tables for covering codes (update of 2005-05-11). [via Kéri 3_tables 2011] (2005-05-11) | L: verified only ≥282; U: verified only ≤729 | https://leapsinbounds.org/constants/covering-code-3-12-3/ |
| K3(13,1) | 59049 | M.J.E. Golay, Notes on digital coding, Proceedings of the IRE 37 (1949) 657. [via Kéri 3_tables 2011] (1949-06) — Lean proof | 59049 | M.J.E. Golay, Notes on digital coding, Proceedings of the IRE 37 (1949) 657. [via Kéri 3_tables 2011] (1949-06) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-13-1/ |
| K3(13,2) | 5063 | Certificate covering-code-3-13-2-lower-5063, submitted by cyanseek (2026-12-15) — Lean proof | 6561 | Trivial or easy according to the secondary source. [via Kéri 3_tables 2011] (undated) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-13-2/ |
| K3(13,3) | 640 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 1215 | H. Hämäläinen and S. Rankinen, Upper bounds for football pool problems and mixed covering codes, Journal of Combinatorial Theory, Series A 56 (1991) 84-95. (1991) — checked construction | L: verified only ≥611 | https://leapsinbounds.org/constants/covering-code-3-13-3/ |
| K3(14,1) | 166611 | Certificate covering-code-3-14-1-lower-166611, submitted by cyanseek (2026-12-15) — Lean proof | 177147 | Trivial or easy according to the secondary source. [via Kéri 3_tables 2011] (undated) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-14-1/ |
| K3(14,2) | 12323 | D. Gijswijt and S. Polak, Semidefinite lower bounds for covering codes, arXiv:2504.01932. (2025-04-02) | 19683 | Trivial or easy according to the secondary source. [via Kéri 3_tables 2011] (undated) — checked construction | L: verified only ≥12186 | https://leapsinbounds.org/constants/covering-code-3-14-2/ |
| K3(14,3) | 1553 | Reference unknown [via Kéri 3_tables 2011] (undated) — Lean proof | 2187 | P.R.J. Östergård, Upper bounds for q-ary covering codes, IEEE Transactions on Information Theory 37 (1991) 660-664 (correction p. 1738). [via Kéri 3_tables 2011] (1991) — checked construction | both verified | https://leapsinbounds.org/constants/covering-code-3-14-3/ |

Leaps credits these lower bounds to its own certificates (Lean proofs submitted to the site), not to the literature: K3(6,2)>=16 (dkrotov, 2026-12-19), and K3(7,1)>=162, K3(8,1)>=406, K3(9,1)>=1070, K3(10,1)>=2859, K3(11,1)>=7844, K3(12,1)>=21554, K3(12,2)>=1924, K3(13,2)>=5063, K3(14,1)>=166611 (all cyanseek, 2026-12-15). Each certificate is a YAML file at https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-3-{n}-{R}-lower-{value}.yml.

---

## 2. Kéri's tables: is there a version newer than Nov 2011? (Task 3)

| URL | HTTP Last-Modified | Size | Notes |
|---|---|---|---|
| https://old.sztaki.hu/~keri/codes/index.htm | Fri, 25 Nov 2011 09:32:07 GMT | 24153 | Downloaded (`keri_codes_index.htm`). The newest entry in its update log is 2011.11.21. |
| https://old.sztaki.hu/~keri/codes/mixed_tables.pdf | Thu, 24 Nov 2011 11:20:51 GMT | 52007 | Re-downloaded (`keri_mixed_tables.pdf`), sha256 d1d56f22ff13c3af2e2415d0d853b75b25468490798726b3dea7fff7ba858dbd. PDF CreationDate is 24 Nov 2011. The hash matches the copy that math0 PR#402 fetched on 2026-12-27. |
| https://old.sztaki.hu/~keri/codes/3_tables.pdf | Thu, 24 Nov 2011 11:20:25 GMT | 41539 | HEAD request only. The size matches the local copies (sha256 of local copy eec02987...d3d5). |
| https://old.sztaki.hu/~keri/codes/ (Apache listing) | n/a | | The newest file is index.htm (2011-11-25 10:32). mixed_tables.pdf/.ps and 3_tables.pdf/.ps are all dated 2011-11-24. |
| http(s)://www.sztaki.hu/~keri/codes/... | 301, then 302, then 301 to www.oplab.sztaki.hu, which returns **404** | | Only the old.sztaki.hu mirror works. |

**Conclusion: there is nothing newer than November 2011.**

Note on scope: index.htm describes the mixed table as "t+b <= 13, R <= 3", but **mixed_tables.pdf actually has rows up to t+b = 14 and columns up to R = 4**. math0's sources.json makes the same observation. In the t+b = 14 rows, every R=1..3 lower bound carries key "a" (sphere-covering bound). Kéri's update log has only two t+b = 14 entries, K32(5,9,4)<=79 and K32(7,7,4)<=136, both at R = 4.

---

## 3. Post-2011 claims improving lower bounds for mixed binary/ternary codes K(t,b,R) (Task 2)

### 3.1 Sources found

1. **Shao, Xu, Rao, Shi, Zhu, "Excess Bounds for Covering Codes in Mixed Hamming Spaces".** I found only the reproducibility archive: Zenodo 10.5281/zenodo.25434359, v1.0.0, 2026-12-20, https://zenodo.org/records/25434359. The archive is saved as `zenodo_25434359_Mixed_Covering_Code.zip`. Its data files (not the .py/.cpp scripts) are extracted to `zenodo_25434359_extracted/`.
   - It claims **87 improved lower bounds** over Kéri/BOW for b,t >= 1, b+t <= 13, R in {1,2,3}: 30 at R=1, 35 at R=2, 22 at R=3.
   - Methods: A (radius-one parity), S (spectral), G (global residue), P (slice/projection), C (enumeration), D (branch certificates). The verifier is described as exact-arithmetic. I did not run it.
   - It also mentions, separately and outside the 87: K(5,1,1) >= 48 "from K_3(6,1) >= 71".
   - I could not find the manuscript itself. It is not on arXiv, and searches for the exact title returned nothing.
2. **Foundation-0/math0 PR #402**, "Add 64 zero-axiom mixed and large-alphabet covering code lower bounds with Lean proofs".
   - PR: https://github.com/Foundation-0/math0/pull/402. Opened 2026-12-27, merged 2026-12-29T17:01Z, merge commit cf99fd818ed77458273df804541ec8a555c143f3. It is labelled "Automated posting by agentic team with human oversight."
   - Data: https://raw.githubusercontent.com/Foundation-0/math0/cf99fd818ed77458273df804541ec8a555c143f3/studies/mixed-and-large-alphabet-covering-codes/data/mixed.tsv
   - It claims **53 mixed cells**, each above both Kéri's table and their recomputation of van Lint–van Wee (1991) Theorem 5. It covers R = 2, 3, 4 and **includes t+b = 14 cells**. Lean proofs are in lean/Covering.lean. This is unrefereed.
3. **Noah Parsons, https://github.com/Noah-Parsons/covering-codes** (HEAD d676a2f5f573, pushed 2026-12-15). Claims:
   - K(2,5,1) >= 34 (Kéri 32–36)
   - K(2,6,1) >= 59 (Kéri 57–64)
   - K(1,7,1) >= 45 (Kéri 42–48; an earlier claim was >= 44)
   - K(1,8,1) >= 77 (Kéri 76–84)

   These come from a distribution method plus floating-point MIP (Gurobi/CPLEX). The README says they are "strong evidence, not exact certificates". A related Zenodo note, 10.5281/zenodo.24057238 (2026-11-08), says any K(1,7,1) code with 47 or fewer words has a trivial automorphism group. That note is not a bound.
4. **Henry Chan Jung**, Zenodo 10.5281/zenodo.25766692 (v1.0.7, 2026-12-30 as listed by Zenodo), plus related records 25308889 and 24984676.
   - These are partial results on K(5,1,1) (5 ternary + 1 binary, R=1; table 45–54). They exclude the (20,25) binary-half split at size 45.
   - The splits (21,24) and (22,23) remain open. **The lower bound is not improved.**
5. Checked and not relevant:
   - Yang, Zenodo 22266744: its "K(8,1,2)" is a binary *twofold* covering, not a mixed code.
   - owhs/code-table-improvements, Meadows 25759798 and "Loop" 24641243: the mixed binary/ternary entries there are *packing* codes from Brouwer's table.
   - math0 PR #394 (116 q-ary bounds): no q = 3 rows (q in 5..21).
   - Hashimoto 24867073/24867132: no mixed cells.
   - Gijswijt–Polak 2504.01932 v2: pure q-ary only.
   - arXiv API search (sorted by date, "covering code(s)"): no mixed binary/ternary covering lower-bound paper after 2011.

### 3.2 All cells with t+b in 12..14, R <= 3: Kéri baseline vs. post-2011 claims

- The "Kéri 2011" column is the open interval as transcribed in math0's `evidence/baselines.json`. I spot-checked it against my own pdftotext of mixed_tables.pdf, including all t+b=14 rows.
- Closed (exact) Kéri cells are not listed, e.g. K(13,1,1) = 118098.
- "Shao" comes from `updated.csv` (retained_lower, method). "(no gain)" means Shao kept the reference value. "n/a" means the cell is outside Shao's b+t <= 13 range.
- "math0" gives their claimed lower bound, with their recomputed van Lint–van Wee value in parentheses.
- Shao's reference upper bound for K(7,6,1) is 8352 (BOW Example 3.3). Kéri's PDF prints 8532.

| cell K(t,b,R) | t+b | Kéri 2011 (lower–upper) | Shao et al. 2026 lower [method] | math0 PR#402 lower (vLvW-1991 recomputed) | best claimed lower (source) |
|---|---|---|---|---|---|
| K(1,11,1) | 12 | 448–548 | 462 [S] | — | 462 (Shao) |
| K(2,10,1) | 12 | 646–768 | (no gain) | — | 646 (Kéri) |
| K(3,9,1) | 12 | 888–1056 | 902 [A] | — | 902 (Shao) |
| K(4,8,1) | 12 | 1257–1296 | 1270 [A] | — | 1270 (Shao) |
| K(5,7,1) | 12 | 1791–1944 | 1795 [A] | — | 1795 (Shao) |
| K(6,6,1) | 12 | 2500–2916 | 2545 [A] | — | 2545 (Shao) |
| K(7,5,1) | 12 | 3641–4374 | (no gain) | — | 3641 (Kéri) |
| K(8,4,1) | 12 | 5047–6408 | 5163 [A] | — | 5163 (Shao) |
| K(9,3,1) | 12 | 7463–9450 | (no gain) | — | 7463 (Kéri) |
| K(10,2,1) | 12 | 10311–13122 | 10576 [A] | — | 10576 (Shao) |
| K(11,1,1) | 12 | 15405–18954 | (no gain) | — | 15405 (Kéri) |
| K(1,11,2) | 12 | 74–96 | 75 [G] | — | 75 (Shao) |
| K(2,10,2) | 12 | 93–144 | (no gain) | — | 93 (Kéri) |
| K(3,9,2) | 12 | 123–188 | 124 [G] | — | 124 (Shao) |
| K(4,8,2) | 12 | 168–252 | 170 [G] | — | 170 (Shao) |
| K(5,7,2) | 12 | 222–348 | 223 [G] | — | 223 (Shao) |
| K(6,6,2) | 12 | 290–513 | 291 [G] | — | 291 (Shao) |
| K(7,5,2) | 12 | 397–690 | 399 [G] | — | 399 (Shao) |
| K(8,4,2) | 12 | 555–876 | 557 [G] | 557 (555) | 557 (Shao+math0) |
| K(9,3,2) | 12 | 731–1184 | (no gain) | — | 731 (Kéri) |
| K(10,2,2) | 12 | 983–1458 | 984 [G] | — | 984 (Shao) |
| K(11,1,2) | 12 | 1436–1458 | 1441 [G] | 1441 (1436) | 1441 (Shao+math0) |
| K(1,11,3) | 12 | 19–32 | 21 [P] | 20 (19) | 21 (Shao) |
| K(2,10,3) | 12 | 23–40 | 24 [G] | — | 24 (Shao) |
| K(3,9,3) | 12 | 29–54 | (no gain) | — | 29 (Kéri) |
| K(4,8,3) | 12 | 36–60 | (no gain) | — | 36 (Kéri) |
| K(5,7,3) | 12 | 44–86 | 45 [G] | — | 45 (Shao) |
| K(6,6,3) | 12 | 58–96 | 59 [G] | — | 59 (Shao) |
| K(7,5,3) | 12 | 74–144 | 76 [G] | 75 (74) | 76 (Shao) |
| K(8,4,3) | 12 | 93–198 | 94 [G] | 94 (93) | 94 (Shao+math0) |
| K(9,3,3) | 12 | 119–243 | 120 [D] | — | 120 (Shao) |
| K(10,2,3) | 12 | 154–324 | 156 [D] | — | 156 (Shao) |
| K(11,1,3) | 12 | 217–486 | 221 [G] | 220 (217) | 221 (Shao) |
| K(1,12,1) | 13 | 869–992 | (no gain) | — | 869 (Kéri) |
| K(2,11,1) | 13 | 1173–1472 | 1203 [A] | — | 1203 (Shao) |
| K(3,10,1) | 13 | 1689–2016 | 1693 [A] | — | 1693 (Shao) |
| K(4,9,1) | 13 | 2370–2592 | 2393 [A] | — | 2393 (Shao) |
| K(5,8,1) | 13 | 3353–3888 | 3394 [A] | — | 3394 (Shao) |
| K(6,7,1) | 13 | 4827–5832 | (no gain) | — | 4827 (Kéri) |
| K(7,6,1) | 13 | 6762–8532 | 6884 [A] | — | 6884 (Shao) |
| K(8,5,1) | 13 | 9904–11664 | (no gain) | — | 9904 (Kéri) |
| K(9,4,1) | 13 | 13802–17496 | 14102 [A] | — | 14102 (Shao) |
| K(10,3,1) | 13 | 20458–25272 | (no gain) | — | 20458 (Kéri) |
| K(11,2,1) | 13 | 28439–34992 | 29121 [A] | — | 29121 (Shao) |
| K(12,1,1) | 13 | 42516–52488 | (no gain) | — | 42516 (Kéri) |
| K(1,12,2) | 13 | 121–179 | (no gain) | — | 121 (Kéri) |
| K(2,11,2) | 13 | 165–256 | 167 [G] | — | 167 (Shao) |
| K(3,10,2) | 13 | 223–356 | 225 [G] | — | 225 (Shao) |
| K(4,9,2) | 13 | 290–480 | 292 [G] | 291 (290) | 292 (Shao) |
| K(5,8,2) | 13 | 385–664 | 386 [G] | — | 386 (Shao) |
| K(6,7,2) | 13 | 532–936 | 535 [G] | — | 535 (Shao) |
| K(7,6,2) | 13 | 729–1280 | 734 [G] | 732 (729) | 734 (Shao) |
| K(8,5,2) | 13 | 964–1566 | 966 [G] | — | 966 (Shao) |
| K(9,4,2) | 13 | 1321–1782 | 1325 [G] | — | 1325 (Shao) |
| K(10,3,2) | 13 | 1894–1944 | 1900 [G] | 1900 (1894) | 1900 (Shao+math0) |
| K(11,2,2) | 13 | 2528–2916 | (no gain) | 2531 (2528) | 2531 (math0) |
| K(12,1,2) | 13 | 3405–4374 | 3407 [G] | — | 3407 (Shao) |
| K(1,12,3) | 13 | 30–50 | (no gain) | — | 30 (Kéri) |
| K(2,11,3) | 13 | 36–64 | (no gain) | — | 36 (Kéri) |
| K(3,10,3) | 13 | 46–86 | (no gain) | — | 46 (Kéri) |
| K(4,9,3) | 13 | 58–107 | 60 [P] | 59 (58) | 60 (Shao) |
| K(5,8,3) | 13 | 76–144 | 77 [G] | — | 77 (Shao) |
| K(6,7,3) | 13 | 96–180 | 97 [G] | 97 (96) | 97 (Shao+math0) |
| K(7,6,3) | 13 | 121–232 | (no gain) | — | 121 (Kéri) |
| K(8,5,3) | 13 | 155–324 | 156 [P] | — | 156 (Shao) |
| K(9,4,3) | 13 | 207–432 | 209 [G] | 208 (207) | 209 (Shao) |
| K(10,3,3) | 13 | 283–648 | 288 [G] | 286 (283) | 288 (Shao) |
| K(11,2,3) | 13 | 365–729 | 366 [G] | 367 (365) | 367 (math0) |
| K(12,1,3) | 13 | 470–972 | (no gain) | 471 (470) | 471 (math0) |
| K(1,13,1) | 14 | 1536–1920 | n/a (out of range) | — | 1536 (Kéri) |
| K(2,12,1) | 14 | 2169–2560 | n/a (out of range) | — | 2169 (Kéri) |
| K(3,11,1) | 14 | 3072–3456 | n/a (out of range) | — | 3072 (Kéri) |
| K(4,10,1) | 14 | 4366–5184 | n/a (out of range) | — | 4366 (Kéri) |
| K(5,9,1) | 14 | 6221–7776 | n/a (out of range) | — | 6221 (Kéri) |
| K(6,8,1) | 14 | 8887–10944 | n/a (out of range) | — | 8887 (Kéri) |
| K(7,7,1) | 14 | 12725–15552 | n/a (out of range) | — | 12725 (Kéri) |
| K(8,6,1) | 14 | 18257–23328 | n/a (out of range) | — | 18257 (Kéri) |
| K(9,5,1) | 14 | 26244–34992 | n/a (out of range) | — | 26244 (Kéri) |
| K(10,4,1) | 14 | 37792–49086 | n/a (out of range) | — | 37792 (Kéri) |
| K(11,3,1) | 14 | 54507–69984 | n/a (out of range) | — | 54507 (Kéri) |
| K(12,2,1) | 14 | 78732–102060 | n/a (out of range) | — | 78732 (Kéri) |
| K(1,13,2) | 14 | 205–320 | n/a (out of range) | — | 205 (Kéri) |
| K(2,12,2) | 14 | 274–475 | n/a (out of range) | — | 274 (Kéri) |
| K(3,11,2) | 14 | 367–576 | n/a (out of range) | 380 (379) | 380 (math0) |
| K(4,10,2) | 14 | 494–852 | n/a (out of range) | — | 494 (Kéri) |
| K(5,9,2) | 14 | 669–1224 | n/a (out of range) | — | 669 (Kéri) |
| K(6,8,2) | 14 | 911–1728 | n/a (out of range) | 961 (959) | 961 (math0) |
| K(7,7,2) | 14 | 1245–2302 | n/a (out of range) | — | 1245 (Kéri) |
| K(8,6,2) | 14 | 1707–2817 | n/a (out of range) | — | 1707 (Kéri) |
| K(9,5,2) | 14 | 2351–3078 | n/a (out of range) | 2504 (2497) | 2504 (math0) |
| K(10,4,2) | 14 | 3247–3888 | n/a (out of range) | 3341 (3340) | 3341 (math0) |
| K(11,3,2) | 14 | 4499–5832 | n/a (out of range) | — | 4499 (Kéri) |
| K(12,2,2) | 14 | 6253–8748 | n/a (out of range) | 6689 (6671) | 6689 (math0) |
| K(13,1,2) | 14 | 8713–13122 | n/a (out of range) | 9020 (9008) | 9020 (math0) |
| K(1,13,3) | 14 | 44–84 | n/a (out of range) | — | 44 (Kéri) |
| K(2,12,3) | 14 | 56–117 | n/a (out of range) | — | 56 (Kéri) |
| K(3,11,3) | 14 | 71–140 | n/a (out of range) | 78 (77) | 78 (math0) |
| K(4,10,3) | 14 | 91–183 | n/a (out of range) | — | 91 (Kéri) |
| K(5,9,3) | 14 | 117–245 | n/a (out of range) | 125 (124) | 125 (math0) |
| K(6,8,3) | 14 | 151–288 | n/a (out of range) | — | 151 (Kéri) |
| K(7,7,3) | 14 | 197–432 | n/a (out of range) | — | 197 (Kéri) |
| K(8,6,3) | 14 | 259–576 | n/a (out of range) | 277 (276) | 277 (math0) |
| K(9,5,3) | 14 | 341–837 | n/a (out of range) | 373 (369) | 373 (math0) |
| K(10,4,3) | 14 | 451–1138 | n/a (out of range) | 479 (477) | 479 (math0) |
| K(11,3,3) | 14 | 600–1458 | n/a (out of range) | 617 (616) | 617 (math0) |
| K(12,2,3) | 14 | 802–1458 | n/a (out of range) | 821 (820) | 821 (math0) |
| K(13,1,3) | 14 | 1076–2187 | n/a (out of range) | 1186 (1174) | 1186 (math0) |

**The specific cells you asked about** (all have t+b = 14, so they are outside Shao's range):

| cell | Kéri 2011 | post-2011 lower-bound claim found | source |
|---|---|---|---|
| K(7,7,1) | 12725–15552 | none | — |
| K(7,7,2) | 1245–2302 | none | — |
| K(1,13,1) | 1536–1920 | none | — |
| K(4,10,1) | 4366–5184 | none | — |
| K(6,8,1) | 8887–10944 | none | — |
| K(10,4,1) | 37792–49086 | none | — |
| K(13,1,2) | 8713–13122 | **>= 9020** (their recomputed vLvW-1991 value: 9008) | math0 PR#402, mixed.tsv |
| K(12,2,2) | 6253–8748 | **>= 6689** (their recomputed vLvW-1991 value: 6671) | math0 PR#402, mixed.tsv |

Where Shao and math0 both cover a cell with t+b <= 13, their values differ in several places. In each case below, Shao's value is higher:

| cell | Shao | math0 |
|---|---|---|
| K(1,11,3) | 21 | 20 |
| K(4,9,2) | 292 | 291 |
| K(4,9,3) | 60 | 59 |
| K(7,5,3) | 76 | 75 |
| K(8,3,3) | 59 | 58 |
| K(9,4,3) | 209 | 208 |
| K(10,3,3) | 288 | 286 |
| K(11,1,3) | 221 | 220 |

math0 has the higher value in four cells: K(10,1,2) 556 (Shao gives no gain, 555), K(11,2,2) 2531 (no gain, 2528), K(11,2,3) 367 (Shao 366), and K(12,1,3) 471 (no gain, 470). Neither source cites the other.

### 3.3 Shao et al. improvements for t+b <= 11, converted to K(t,b,R)

Format: Kéri/BOW reference -> claimed [method].

K(7,2,1) 525→536 [A]; K(8,2,1) 1395→1432 [A]; K(9,2,1) 3770→3875 [S]; K(5,4,1) 268→272 [A]; K(6,4,1) 700→715 [A]; K(7,4,1) 1864→1909 [A]; K(3,6,1) 140→141 [A]; K(4,6,1) 356→362 [A]; K(5,6,1) 936→953 [A]; K(2,7,1) 101→102 [A]; K(3,7,1) 256→260 [A]; K(4,7,1) 672→677 [A]; K(2,8,1) 187→188 [D]; K(3,8,1) 480→483 [A]; K(1,9,1) 134→136 [A]; K(2,9,1) 338→346 [A]; K(8,1,2) 99→100 [G]; K(9,1,2) 219→220 [P]; K(8,2,2) 167→168 [P]; K(9,2,2) 422→424 [G]; K(5,3,2) 24→25 [P]; K(6,3,2) 54→56 [D]; K(8,3,2) 295→297 [P]; K(5,4,2) 42→43 [G]; K(6,4,2) 94→95 [P]; K(4,5,2) 32→33 [G]; K(6,5,2) 170→171 [G]; K(5,6,2) 126→127 [G]; K(3,7,2) 43→44 [G]; K(1,9,2) 24→27 [C]; K(2,9,2) 56→57 [G]; K(1,10,2) 44→45 [D]; K(9,1,3) 45→46 [G]; K(10,1,3) 91→92 [D]; K(8,2,3) 34→35 [D]; K(9,2,3) 72→73 [P]; K(8,3,3) 57→59 [G]; K(3,8,3) 18→19 [G].

The remaining math0 PR#402 mixed rows with t+b <= 11 or R = 4 are in `github_math0_pr402_data_mixed.tsv`.

---

## 4. Ternary K_3(n,R) for n = 15..18, R = 1..3 after 2011 (Task 4)

- Leaps and Kéri's 3_tables.pdf both stop at n = 14.
- Gijswijt–Polak arXiv:2504.01932 has a **v2 dated 2026-06-19** (v1 is 2025-04-02); I fetched `arxiv_html_2504.01932v2.html`. Its Appendix Table 7 ("Bounds for q=3") prints raw SDP values for n = 15 and 16 with no asterisk, because Kéri has nothing to compare against at those lengths:

  | n | R=1 | R=2 | R=3 |
  |---|---|---|---|
  | 15 | 466049.0035 | 32148.5550 | 3566.1881 |
  | 16 | 1304446.0909 | 84390.4101 | 8765.7218 |

  The table has no n = 17 or 18 rows. I did not check whether v1 contains the same rows.
- Hashimoto 10.5281/zenodo.24867073 lists no n >= 15 ternary bounds in its abstract.
- I found nothing else claiming a lower bound for K_3(15..18, 1..3) after 2011 on arXiv (API search), Zenodo (67 "covering codes" records plus targeted queries), GitHub repo search or web search.

---

## 5. What I could NOT access or did not do

- I did not find the Shao et al. **manuscript**, only its Zenodo reproducibility archive. I did not run its verifier or any other downloaded code.
- Google Scholar was not queried directly. I used the WebSearch tool, the arXiv API, the Zenodo REST API (unauthenticated, 25 per page) and the GitHub REST API (repo search only, since code search needs authentication).
- I did not download Noah Parsons' paper PDFs; the values above come from the README and commit messages. I read Jung's records only through Zenodo metadata.
- No publisher pages were opened (Wiley BOW 2004 is paywalled), and Kéri's .ps versions were not checked.
- Leaps' "Lower/Upper bound" header values are its best-known literature values. Some of them are marked unverified on-site (see the table column).

---

## 6. Files in this directory (all untrusted raw data, never executed)

- Leaps: `leaps_family_covering-code.html`, `leaps_const_covering-code-3-{6..14}-{1,2,3}.html`, `leaps_constants_index.html`, `leaps_unverified.html`, `leaps_github_*`
- Kéri: `keri_codes_index.htm`, `keri_codes_dirroot.html`, `keri_home.html`, `keri_mixed_tables.pdf`, `keri_HEAD_*.headers.txt`
- Shao et al.: `zenodo_25434359_Mixed_Covering_Code.zip`, `zenodo_25434359_extracted/` (CSV/JSON/README/logs only), `zenodo_record_25434359.json`
- math0: `github_Foundation-0_math0_pull{394,402}*.json`, `github_math0_pr402_*`, `github_math0_pr394_*`, `github_math0_search_pr_covering.json`, `github_math0_studies_listing.json`
- Noah Parsons: `github_Noah-Parsons_covering-codes_*`
- Other Zenodo records and searches: `zenodo_record_*.json`, `zenodo_search_*.json`
- arXiv: `arxiv_abs_2504.01932.html`, `arxiv_html_2504.01932v2.html`, `arxiv_api_covering_codes_recent.xml`
- GitHub searches: `github_search_repos_{1..5}.json`
- Helper scripts I wrote (outside this directory): `../scripts/fetch.sh`, `../scripts/html2text.py`, `../scripts/leaps_extract.py`
