# Wave 2 Frontier Strike W2-3: Erdős #361 Past the d=1/2 Wall (arXiv:2612.28414v1 Thm 1.6 Extension + Q3 Exact Threshold + 1337isnot1337 Audit)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/`. Create the directory if needed.
Prior Turn-0 excavation is at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/raw_paper.txt` (NOTE: read in <=500-line slices using `sed -n` or targeted `rg -n`, never dump whole file at once!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/link_dag.json`

## Mission (Aletheia Laws 1-5, SOP-22, SOP-25 — Pure Math Frontier Strike)
`arXiv:2612.28414v1` (Zhuang, Li/`daizisheng`, Cai, Yang; Dec 2026) proves $F_c(n) = n\cdot \Gamma_n(c) + o(n)$ via Theorem 1.6:
for every finite abelian group $G$, $\nu \in G$, and $0 < d \le 1/2$,
$$V_G(\nu; d) = B_G(\nu; d) = \max\Big\{S(d),\; d\cdot \delta_G(\nu),\; \max_{p \in P_G(\nu)} P_p(d)\Big\},$$
where $V_G(\nu; d)$ is the supremum of Haar-Lebesgue measure over closed additive monoids (or measurable subsets whose finite subset sums avoid $(1,\nu)$ — check exact paper definition in `REPORT.md` / `raw_paper.txt`!) in $[0,d] \times G$ avoiding target $(1,\nu)$.

Execute three concrete, falsifiable pure-math attacks:

1. **Break or Map the $d > 1/2$ Wall of Theorem 1.6 ($V_G(\nu; d)$ for $d \in (1/2, 1)$):**
   - Check the EXACT definition of $V_G(\nu; d)$ and $B_G(\nu; d)$ in `arXiv:2612.28414v1` (Theorem 1.6 & Window Lemma).
   - Notice: when $d > 1/2$, any element $x \in (1/2, d]$ has $x + x > 1$, so elements in $(1-d, d]$ can only pair with elements in $[0, 1-d)$ (except self-complementarity at $1/2$). The natural reflected conjecture is:
     $$V_G(\nu; d) \stackrel{?}{=} (d - 1/2) + B_G(\nu; 1-d) \quad \text{or} \quad \text{refined formula accounting for } |G|\text{ and } 2x = (1,\nu)!$$
   - Build a clean exact-rational (`fractions.Fraction` / exact LP / exact discretized grid + exact subset-sum DP) solver in Python (`verify_erdos361_wall.py`, `python3 -I -B`, 3x R4 parity, zero bare `assert`s) testing finite abelian groups $G \in \{\mathbb{Z}/1, \mathbb{Z}/2, \mathbb{Z}/3, \mathbb{Z}/4, \mathbb{Z}/5, \mathbb{Z}/6, \mathbb{Z}/2 \times \mathbb{Z}/2\}$ for $d \in \{5/9, 3/5, 2/3, 3/4, 4/5, 5/6\}$ and ALL distinct orbit types of $\nu \in G$ (both $\nu = 0$ and $\nu \neq 0$, 2-torsion vs non-2-torsion!).
   - **Kill / Win Gate:**
     * If an exact finite-group witness STRICTLY beats $(d-1/2) + B_G(\nu; 1-d)$ -> extract the **brand-new 4th extremal family** (exact closed form + Lean-ready theorem statement)!
     * If $(d-1/2) + B_G(\nu; 1-d)$ (or a clean corrected closed form!) holds across all tested $(G,\nu,d)$ -> prove the exact theorem extending Theorem 1.6 to all $d \in (1/2, 1)$ (or isolate the exact minimal obstruction where reflection fails!).

2. **Exact Finite-Regime Probe of Open Question `Q3` ($F_{1/2}(n) = \lceil n/6 \rceil + 1$ for even $n \ge 32$):**
   - Check Table 10 and Question Q3 in `REPORT.md` / `raw_paper.txt`.
   - Write a fast exact solver (`python3 -I -B`, bounded RAM/time) computing exact $F_{1/2}(n)$ for even $n$ beyond the paper's $n \le 100$ (push as far as exact DP/ILP/branch-and-bound cleanly reaches within ~60s, e.g. $n \in [2, 140+]$, and test all extremal constructions & near-extremal perturbations).
   - Check whether any counterexample occurs or identify the exact finite-defect structural inequality (connecting to $S(1/2) = 1/6$ and staircase $U_2$) needed to remove the tower-type $o(n)$ error!

3. **Adversarial Diff Against `1337isnot1337/solved-conjectures` (`erdos-361-critical`) & `erdosproblems.com/361`:**
   - Inspect `1337isnot1337/solved-conjectures`'s `erdos-361-critical` claim (via read-only `gh api` / `curl` from the public repo — remember we actively cross-pollinate math-only improvements with `1337isnot1337`!) and compare its exact theorem statement, threshold, and formula against `arXiv:2612.28414v1`'s Cor 1.2 / Cor 1.3 / Table 10.
   - Verify the exact `n/3` vs `n/6` upstream discrepancy on `erdosproblems.com/361` with an explicit small-$n$ witness.

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py` (3x R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/REPORT.md` (verbatim exact theorem/counterexample for $d > 1/2$, Q3 finite table & structural diagnosis, `1337isnot1337` math diff, and Lean 4 formalization readiness for `Foundation-0/math0`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/FINDINGS.md` (**strictly <=35 lines**: headline theorem/counterexample for $V_G(\nu; d)$ at $d > 1/2$, Q3 exact results, `1337isnot1337` diff verdict, exact script receipt, and next `math0` PR / `gpt-6.3-astra` Lean strike recommendation)

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
