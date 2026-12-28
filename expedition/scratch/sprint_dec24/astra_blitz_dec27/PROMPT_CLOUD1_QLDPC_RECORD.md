# EARTH-SHATTERING BREAKTHROUGH HUNT #1 (CODEX CLOUD): World-Record Low-Weight CSS qLDPC Codes with Exact Certified Distance

You are running an autonomous frontier mathematical & algorithmic discovery strike on `gpt-6.3-astra` (`xhigh`). Your sole objective is to discover and **EXACTLY CERTIFY** at least one genuinely **RECORD-BREAKING** low-weight CSS quantum LDPC code `[[n, k, d]]` (targeting the Unitary Foundation qLDPC Challenge / Quantum Error Correction Zoo frontier!) that STRICTLY BEATS known published benchmark parameters at check weight $w \le 6$ or $w \le 8$, with **EXACT CERTIFIED DISTANCE** (NOT a heuristic upper bound!).

## Benchmark Frontier to Beat (Known Published Reference Points)
- **Weight $w = 6$ (Bivariate Bicycle / IBM Gross family & known 2BGA / lifted-product benchmarks):**
  - `[[72, 12, 6]]` ($k d^2 / n = 6.00$)
  - `[[90, 8, 10]]` ($k d^2 / n = 8.89$)
  - `[[108, 8, 10]]` ($k d^2 / n = 7.41$)
  - `[[144, 12, 12]]` ($k d^2 / n = 12.00$, IBM Gross code)
  - `[[126, 12, 10]]` / `[[120, 8, 12]]` / `[[98, 6, 12]]` / `[[84, 10, 8]]` / `[[108, 12, 8]]` / `[[160, 16, 10]]`
  - Smaller exact-certifiable sweet spots ($n \in [48, 128]$, $w = 6$):
    - Can you find a **$w = 6$** CSS code with $n \le 72$ and $k \ge 12, d \ge 8$ (or $k \ge 10, d \ge 8$, or $n \le 96, k \ge 12, d \ge 10$, or $n \le 120, k \ge 12, d \ge 12$, or $n \le 144, k d^2 / n > 12.0$ with **EXACT CERTIFIED $d$**)?
- **Weight $w = 8$ (Two-Block Group Algebra / Non-Abelian Group Algebra / Generalized Bicycle / Coprime BB / Trivariate Tricycle / Balanced Product):**
  - Can you find a **$w = 8$** CSS code in $n \in [48, 128]$ with **$k d^2 / n > 16.0$** (e.g. $n = 64..96$, $k \ge 12$, $d \ge 10..12$, or $n \le 128, k \ge 16, d \ge 12$) with **EXACT CERTIFIED $d_X$ AND $d_Z$**?

## Search & Algebraic Architecture Strategy (Use Your Cloud VM Python/C++ Compute!)
1. **Do NOT restrict yourself to standard abelian bivariate bicycle codes!** Explore ALL high-yield algebraic constructions over $\mathbb{F}_2[G]$:
   - **Non-Abelian Two-Block Group Algebra (2BGA) codes:** For finite non-abelian groups $G$ of order $\ell \in [24, 72]$ (dihedral $D_\ell$, dicyclic $\mathrm{Dic}_m$, semidirect products $\mathbb{Z}_p \rtimes \mathbb{Z}_q$, $S_4 \times \mathbb{Z}_2$, $A_4 \times \mathbb{Z}_m$, $\mathrm{SL}(2,3) \times \mathbb{Z}_2$, extraspecial groups of order 27/32/54/64, Frobenius groups of order 20/21/36/42/55/56), build $A = \sum_{g \in S_A} L(g)$ (left regular action) and $B = \sum_{h \in S_B} R(h)$ (right regular action) — because left and right multiplication ALWAYS commute ($L(g) R(h) = R(h) L(g)$ for ALL $g, h \in G$!), $A B = B A$ holds AUTOMATICALLY even when $G$ is non-abelian! Then $H_X = [A \mid B]$ and $H_Z = [B^\top \mid A^\top]$ satisfies $H_X H_Z^\top = A B + B A = 0 \pmod 2$ identically with blocklength $n = 2|G|$ and exact check weight $w = |S_A| + |S_B|$!
   - **Coprime & Twisted Bivariate / Trivariate Group-Algebra Codes:** $G = \mathbb{Z}_{m_1} \times \mathbb{Z}_{m_2}$ or $\mathbb{Z}_{m_1} \times \mathbb{Z}_{m_2} \times \mathbb{Z}_{m_3}$ with weight-3 + weight-3 ($w=6$) or weight-4 + weight-4 ($w=8$) polynomials, or asymmetric $(2,4)$ / $(3,5)$!
   - **Generalized Lifted Products over $\mathbb{F}_2[G]$:** $2 \times 3$ or $2 \times 4$ lifted matrices over small non-abelian/abelian rings yielding weight $w \in \{6, 8\}$!
2. **Exact Distance Certification (ZERO HEURISTIC CLAIMS!):**
   - Check what solvers are installed in your Cloud VM (`scipy.optimize.milp`, `ortools`, `pulp`, `z3`, `pysat`, `gcc`/`g++` — if `g++` is available, compile a fast SIMD/uint64 bitset C++ branch-and-bound / meet-in-the-middle / exact low-weight codeword enumerator over $\mathbb{F}_2$!).
   - **CRITICAL:** A heuristic BP+OSD / randomized search ONLY gives an UPPER bound $d \le d_{\text{found}}$! To claim a **CERTIFIED WORLD RECORD**, you MUST prove an exact LOWER bound $d \ge d^*$ (i.e., **PROVE NO vector $v \in \ker H_X \setminus \operatorname{im} H_Z^\top$ has Hamming weight $< d^*$, AND similarly for $d_Z$**, via exact ILP/SAT/branch-and-bound/exact coset-search over the quotient space — OR prove exact $d$ on a clean $n \le 96$ code where exact certification completes in seconds/minutes!).
   - If you discover BOTH (a) an **EXACTLY CERTIFIED** record code (exact proof of $d_X$ and $d_Z$ via exact MIP/SAT/branch-and-bound with zero gap!) AND (b) an even higher-$k d^2/n$ larger candidate ($n \in [108, 160]$) with tight randomized upper bound + exact partial lower bound, clearly separate **EXACT CERTIFIED** vs **UPPER-BOUND CANDIDATE**!
3. **Independent Zero-Shared-Code Verification:**
   - Verify $H_X H_Z^\top = 0 \pmod 2$ exactly over integers.
   - Verify $\mathrm{rank}_{\mathbb{F}_2}(H_X)$, $\mathrm{rank}_{\mathbb{F}_2}(H_Z)$, and $k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ with two independent Gaussian elimination implementations.
   - Verify exact max row weight ($w_X, w_Z$) and max column weight ($q_X, q_Z$).
   - Verify an explicit minimum-weight logical $X$ operator $L_X \in \ker H_Z \setminus \operatorname{im} H_X^\top$ of exact weight $d_X$ and an explicit minimum-weight logical $Z$ operator $L_Z \in \ker H_X \setminus \operatorname{im} H_Z^\top$ of exact weight $d_Z$, PLUS verify your exact lower-bound proof certificate (`no nontrivial logical of weight <= d-1`)!
   - Also test BP+OSD or exact syndrome-decoding threshold/logical error rate vs a matched baseline if time permits, AND report exact honest comparison against published benchmarks (never exaggerate or claim a known code as new!).

## Required Self-Contained Final Output
Your final response (which will be saved verbatim to disk via `-o`) MUST contain:
1. **Headline Summary Table:** Exact `[[n, k, d_X, d_Z]]`, check weights `(w_X, w_Z)`, qubit degrees `(q_X, q_Z)`, $k d^2 / n$, exact certification method (`EXACT_CERTIFIED` vs `UPPER_BOUND`), algebraic group $G$ and generator subsets $(S_A, S_B)$, and exact side-by-side comparison vs known published codes (`[[72,12,6]]`, `[[90,8,10]]`, `[[108,8,10]]`, `[[144,12,12]]`, etc.).
2. **Complete Self-Contained Reproducible Python Verification Script** (reconstructs $G, A, B, H_X, H_Z$ from the compact group-algebra generators, checks $H_X H_Z^\top = 0$, $k$, $(w, q)$, explicit minimum-weight logicals $L_X, L_Z$, AND reproduces the exact distance certification!).
3. **Self-Contained `Init`-Only Lean 4.37.1 Verification Module** proving the algebraic orthogonality theorem ($L(g) R(h) = R(h) L(g) \implies H_X H_Z^\top = 0$) and checking the top winning code's orthogonality & rank/logical witness!
4. **Honest Prior-Art & Scope Note:** Clearly distinguish genuinely new non-abelian/abelian parameter records from previously known codes, and state exact certification scope cleanly.
