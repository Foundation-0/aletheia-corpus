ALETHEIA-SCOPE: pure-lean
# Brief: CLAUDE-OPUS-62 — Exact Classification of Generic d-Rigidity of Complete Multipartite Graphs K_{n_1,...,n_k} in Dimensions d = 10, 11, 12, 13 & The General Split-Stress Completeness Theorem

## 1. Pure-Mathematics Context & Recent Discovery
In our recent verified study of Jung–Lew's conjecture on generic $d$-rigidity of complete multipartite graphs $K_{n_1,\dots,n_k}$ (building on Bolker–Roth 1980, Sun–Ye 2023, and Jung–Lew 2025; sibling files in `../opus60_jung_lew_3657/` and `../jl3657_blinded_audit_r1/`):
- Through $d \le 8$, **$K_{10,6,4}$ is the UNIQUE reduced exception** passing Maxwell + Pairwise bounds (P) yet failing generic $d$-rigidity (exact rational rigidity-matrix rank `123/124`, explained by a reducible-quadric / Bolker–Roth split stress).
- At $d = 9$, our referee audit discovered **4 reduced exceptions**: $K_{12,6,5}$ (`160/162`), $K_{13,6,5}$ (`170/171`), $K_{14,7,4}$ (`178/180`), and $K_{15,7,4}$ (`188/189`), plus inherited cone/extension $K_{10,6,4,1}$ (`143/144`).
- At $d = 13$, our referee audit discovered **$K_{17,7,4,4}$**, which passes Maxwell (`327 >= 325`, edge surplus `2`), all Pairwise bounds (P), and all Overlap bounds (O), yet fails generic $13$-rigidity (exact rational rank **`324/325`**) because the $17 + 15$ Bolker–Roth / Sun–Ye bipartition generates $F = 3 > 2$ independent self-stresses!

**OPEN FRONTIER QUESTION (Pure Combinatorial Rigidity Theory — CPU-Only Exact Arithmetic, ZERO Lean Builds in This Wave!):**
*(Note: Keep this wave 100% pure Python exact arithmetic / modular + exact rational $\mathbb{Q}$ witness linear algebra — do NOT run `lake build` or `leanchecker` in this job to keep host RAM/CPU lightweight.)*

## 2. Exact Research Objectives
1. **Formulate & Prove the General Multi-Partite Split-Stress Obstruction (`Split-Q`):**
   - For any complete multipartite graph $K_{n_1,\dots,n_k}$ in $\mathbb{R}^d$ with $N = \sum_{i=1}^k n_i \ge d+2$ and any nontrivial bipartition $A \sqcup B = \{1,\dots,k\}$ with sizes $a = \sum_{i\in A} n_i$, $b = \sum_{j\in B} n_j$ ($a+b = N$):
     - Derive the exact Bolker–Roth / Sun–Ye bipartite-stress dimension $F_d(a, b)$ and the exact **excess-stress criterion**: when does the subspace of self-stresses supported on the complete bipartite subgraph $K_{a,b} \subseteq K_{n_1,\dots,n_k}$ (or more generally, induced by an algebraic variety / reducible quadric / $r$-partite block projection!) force $\mathrm{rank}(R_d(K_{n_1,\dots,n_k})) < dN - \binom{d+1}{2}$ even when Maxwell + Pairs (P) + Overlap (O) all hold?
     - Derive the exact **minimal $d$** for every surplus $s = |E| - (dN - \binom{d+1}{2}) \ge 0$ at which a reduced exception with $k = 3$ vs $k = 4$ vs $k \ge 5$ parts can occur!
     - **Law-4 Discipline:** Explicitly credit Bolker–Roth (1980, Thm 1) and Sun–Ye (2023, Prop 5.3) as `N0` for the underlying bipartite/quadric stress mechanism, isolating our exact new classification theorems, minimal-dimension formulas, and any non-split discoveries as `N1_provisional`.

2. **Exhaustive Exact Classification in $d = 10, 11, 12$ (and Critical-Regime Exact Census in $d = 13, 14$):**
   - Enumerate ALL reduced window tuples $(n_1 \ge n_2 \ge \dots \ge n_k \ge 2)$ (and verify exact reduction/cone invariance!) passing Maxwell + Pairs (P) (and check Overlap (O)!) in **$d = 10, 11, 12$** (and targeted high-surplus / $k=3,4,5$ regimes in **$d = 13, 14$**).
   - Determine generic $d$-rigidity with **ZERO floating-point arithmetic**:
     - Fast exact screening over two independent large primes ($p_1, p_2 > 10^9$) at generic integer point configurations (remember: full rank mod $p$ is a **100% rigorous certificate of generic rigidity over $\mathbb{Q}$** via Schwartz–Zippel / determinant nonvanishing!).
     - For EVERY flexible candidate (rank deficient mod $p$), prove flexibility **EXACTLY over $\mathbb{Q}$** by constructing an explicit exact rational / algebraic-variety self-stress basis (or exact symbolic stress formula valid for ALL generic placements, verifying the exact rank drop via `fractions.Fraction` / exact integer Gaussian elimination AND checking whether the stress lies inside the `Split-Q` span or strictly outside it!).

3. **THE KILLER QUESTION — Is `Maxwell + P + O + Split-Q` Complete, OR Does a Genuine Non-Split Flexible Complete Multipartite Graph Exist?**
   - Test EVERY reduced flexible exception discovered across $d = 8, 9, 10, 11, 12, 13, 14$ against `Split-Q` (all $2^{k-1}-1$ bipartitions!).
   - Also check whether **3-part / $r$-part Veronese / quadric-intersection / projective-line-bundle stresses** (beyond 2-part splits!) can produce a flexible $K_{n_1,\dots,n_k}$ that passes Maxwell + P + O + **ALL** bipartition `Split-Q` bounds!
   - **Either outcome is a clean mathematical breakthrough:**
     - **Outcome A (Completeness Theorem through $d \le 12$ / $13$):** Exact complete table of all reduced exceptions through $d = 12$ (and $d = 13$ critical census), proving every single one is accounted for by `Split-Q` + exact closed-form count/characterization!
     - **Outcome B (Discovery of the First Non-Split Multipartite Obstruction!):** An explicit minimal $K_{n_1,\dots,n_k}$ passing Maxwell + P + O + ALL bipartition `Split-Q` inequalities, with an **exact zero-float proof of generic flexibility** and explicit characterization of the new non-split self-stress mechanism!

## 3. Mandatory Exact Verification, Mutation Testing & Hygiene
- **Zero floats anywhere** in verification or proof certificates (`int` / `fractions.Fraction` / exact modular arithmetic mod $p_1, p_2$ for rigidity certificates + exact algebraic stress proofs for flexibility!).
- **Zero bare `assert`s** across all `.py` files (verified via Python `ast.walk`!).
- Independent 0-shared-code verifier `verify_opus62.py` that re-checks:
  - Every discovered flexible exception's exact rational rank & stress dimension (and independent second configuration check!),
  - Every rigid tuple's mod-$p$ full-rank certificate (or exact reduction certificate),
  - Every `Split-Q` / `P` / `O` inequality evaluation,
  - Complete window enumeration bounds & zero missed reduced tuples!
- Mutation test suite `mutate_opus62.py` (`>= 60` nonvacuous mutations -> **`100%` killed, `0` survivors**).
- `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_opus62.py` and `mutate_opus62.py` -> byte-identical stdout, `0` stderr, recorded in `R4_PARITY.json`.
- `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` RC=0).
- Complete mathematical report: `OPUS62_MULTIPARTITE_RIGIDITY_D10_13_REPORT.md` (with full Law-4 novelty accounting `N0` vs `N1_provisional`, exact exception tables for $d = 8..13$, explicit theorems/proofs, and exact reproduction commands).
