# Door 57 — High-Distance Fault-Tolerant Quantum LDPC Codes Wave 3 (`d >= 9..14`, $w \le 8$, $k d^2 / n > 10$) for Unitary Foundation qLDPC Challenge

## Mission & Civilizational Payoff
Our first two qLDPC waves have already delivered **`18` verified upstream PRs** to `unitaryfoundation/qldpc-challenge` (`#19060` ALREADY MERGED onto upstream `main`, plus `#19061..#19066` and `#19089..#19101` spanning `d = 5..8`, including `[[111, 6, 8]]`, `[[44, 2, 8]]`, and `[[79, 16, 7]]` with $k d^2 / n = 9.9241$).

Now push into the **next frontier of fault-tolerant quantum error correction**:
**Strictly certified high-distance (`d >= 9, 10, 11, 12+`) AND ultra-high-rate-distance ($k d^2 / n > 10$, low stabilizer weight $w \le 8$, ideally $w = 6$ or $w = 7$) CSS quantum LDPC codes** that strictly beat or fill open gaps on the live `unitaryfoundation/qldpc-challenge` leaderboard!

## Mandatory Rules & Verification Discipline (`Laws 1-5`, `SOP-23`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Do NOT touch the RTX 3080 GPU or Lean (`lake`). Keep CPU thread count polite (`<= 6` threads if using C11/OpenMP) so host load stays healthy.
2. **EXACT LIVE LEADERBOARD FRESHNESS FIRST:**
   - Read the existing local checkout or clone/inspect `unitaryfoundation/qldpc-challenge` `main` (and check open PRs via `gh pr list --repo unitaryfoundation/qldpc-challenge --state open --limit 100` or existing cached reference in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2/` and `door31_*`!) so you know EVERY existing `(n, k, d, w)` entry on `main` AND every open PR (including our own `#19060..#19101`!) and ONLY claim genuine strictly-new / Pareto-dominating codes (`N1`)!
   - Inspect the exact official verifier & submission schema in `unitaryfoundation/qldpc-challenge` (`codes/`, metadata JSON/YAML, parity-check matrix format, official verifier scripts).
3. **ZERO HEURISTIC-ONLY DISTANCE CLAIMS (EXACT MATHEMATICAL CERTIFICATION ONLY!):**
   - Every submitted code `[[n, k, d]]` MUST have **100% EXACT certified minimum distance $d = \min(d_X, d_Z)$** (NOT merely upper-bounded by BP+OSD or random sampling!).
   - Build a blazing-fast **C11 exact CSS distance certifier** (`exact_css_dist.c`) using:
     - Exact `GF(2)` row-echelon / generator basis for $\ker(H_Z)$ and $\operatorname{im}(H_X^T)$ (and swapped $X \leftrightarrow Z$),
     - Exact Brouwer-Zimmermann / information-set enumeration + branch-and-bound / meet-in-the-middle over cosets of $\ker(H_Z) / \operatorname{im}(H_X^T)$ (or exact syndrome-table / weight-enumerator dual / ILP branch-and-bound with exact integer arithmetic) proving:
       1. Commutativity: $H_X H_Z^T = 0 \pmod 2$,
       2. Exact logical dimension: $k = n - \operatorname{rank}_2(H_X) - \operatorname{rank}_2(H_Z)$,
       3. Exact max stabilizer weight $w = \max(\text{row weights of } H_X, H_Z)$ and max qubit degree $q$,
       4. Exact witness logical operator $L_X \in \ker(H_Z) \setminus \operatorname{im}(H_X^T)$ of weight $d_X$ and $L_Z \in \ker(H_X) \setminus \operatorname{im}(H_Z^T)$ of weight $d_Z$, AND
       5. **EXACT EXHAUSTIVE PROOF** that NO logical operator of weight $< d = \min(d_X, d_Z)$ exists in $\ker(H_Z) \setminus \operatorname{im}(H_X^T)$ or $\ker(H_X) \setminus \operatorname{im}(H_Z^T)$!
   - Cross-check EVERY certified code with an **independent zero-shared-code pure-Python exact verifier** (`verify_door57_qldpc_exact.py`, zero bare `assert`s, `R4` 3-mode byte-identical stdout, plus adversarial mutation rejection tests — flipping a bit in $H_X$, breaking commutativity, claiming $d+1$, etc. MUST ALL BE REJECTED!).
   - Also run the **official `unitaryfoundation/qldpc-challenge` verifier** on every candidate code and confirm `rc=0`!

## Algebraic Search Strategy (Exact Structured Families — Go Beyond Naive Cyclic!)
Search systematically with C11 exact algebra + exact pruning across high-yield low-weight CSS families:
1. **Two-Block Group-Algebra (2BGA) Codes over Non-Abelian & Abelian Groups** ($|G| = \ell \in [20, 80]$, $n = 2\ell \in [40, 160]$):
   - Abelian: $\mathbb{Z}_\ell$, $\mathbb{Z}_a \times \mathbb{Z}_b$ (Bivariate Bicycle codes, weight `6`, `7`, `8` — e.g. $A = x^{a_1} + y^{a_2} + y^{a_3}$, $B = y^{b_1} + x^{b_2} + x^{b_3}$ and 4-term weight-8 variants!), $\mathbb{Z}_2 \times \mathbb{Z}_a \times \mathbb{Z}_b$.
   - **Non-Abelian 2BGA** (proven in Wang-Lin-Pryadko 2023/2024 to beat abelian BB codes at $n \in [40, 144]$!): dihedral $D_m$, dicyclic $\mathrm{Dic}_m$, semidirect products $\mathbb{Z}_p \rtimes \mathbb{Z}_q$, $A_4 \times \mathbb{Z}_m$, $S_3 \times \mathbb{Z}_m$, $S_4 \times \mathbb{Z}_m$, Frobenius groups $F_{20}, F_{21}, F_{42}, F_{55}$, $\mathrm{SL}(2,3) \times \mathbb{Z}_m$!
   - Remember the exact 2BGA CSS condition: $H_X = [L(a) \mid R(b)]$, $H_Z = [R(b)^T \mid L(a)^T]$ where left-multiplication $L(a)$ and right-multiplication $R(b)$ ALWAYS commute ($L(a) R(b) = R(b) L(a)$) for ANY finite group $G$, even non-Abelian!
2. **Generalized Lifted-Product (LP) Codes** over small group algebras $\mathbb{F}_2[G]$ ($2 \times 3$ and $3 \times 4$ protographs) achieving low weight $w \in \{6, 7, 8\}$ and high distance $d \in \{9, 10, 11, 12, 13, 14\}$!
3. **Target Pareto Frontier (High Civilizational Value):**
   - **Tier 1 (High-Distance Frontier):** Exact certified codes with **$d \in \{9, 10, 11, 12, 13, 14\}$**, $n \le 160$, $w \le 8$ (especially $w = 6, 7, 8$), strictly beating or filling open entries in `unitaryfoundation/qldpc-challenge`!
   - **Tier 2 (Efficiency Record Frontier):** Exact certified codes with **$k d^2 / n > 10.0$** (beating our Wave 2 peak `9.9241`!) at low weight $w \le 8$ (`w = 6` preferred!) and $d \ge 6$!
   - **Tier 3 (Compact High-Distance Gems):** Exact certified codes with $n \le 100$ and $d \ge 8, 9, 10$ (small-footprint fault-tolerant quantum memories!).
   - Aim for **`10–15` Pareto-optimal, 100%-exact-certified, official-verifier-passing `N1` codes**, all strictly disjoint from `main` AND all open PRs on `unitaryfoundation/qldpc-challenge`!

## Required Deliverables in Working Directory
1. `exact_css_dist.c` + `search_2bga_qldpc.c` (clean C11 source, deterministic seeds, exact distance certifier with zero heuristic shortcuts).
2. `candidates/` containing each certified code in exact `unitaryfoundation/qldpc-challenge` submission format + exact logical-operator witnesses (`L_X`, `L_Z`) + exact certificate proving no logical operator of weight `< d`.
3. `verify_door57_qldpc_exact.py` (independent zero-shared-code exact verifier, zero bare `assert`s, `R4` 3-mode parity -> `R4.txt`, adversarial rejection tests, plus official `unitaryfoundation/qldpc-challenge` verifier receipt for every code).
4. `results/pareto_table.csv` comparing every new code against live `unitaryfoundation/qldpc-challenge` `main` + open PRs (strictly checking Pareto dominance & zero duplicates!).
5. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`) + `STAGING.md`.
6. `DOOR57_QLDPC_WAVE3_REPORT.md` — concise, honest report with Law-4 novelty/scope tags (`N0`/`N1`), exact group-algebra formulas $(G, a, b)$, exact parameters `[[n, k, d]]`, weight $w$, $k d^2 / n$, exact certification runtimes, and clean upstream-PR readiness checklist.
