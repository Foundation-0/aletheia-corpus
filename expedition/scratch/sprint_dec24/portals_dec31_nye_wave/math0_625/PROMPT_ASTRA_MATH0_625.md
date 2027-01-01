You are running a PURE Phase-1 Aletheia Adversarial Audit & Discovery Peel (`LPI-485`) on our peer `zero-aska`'s open PR **`Foundation-0/math0#625`**:
*"Add study: generic rank of complete multipartite graphs in every dimension (multipartite rigidity, claimed)"*

All 15 files from PR `#625` are checked out locally in `./repo/studies/multipartite-rigidity-all-dimensions/` (including `MANUSCRIPT.md` 42 KB, `README.md` 8.3 KB, `verify_gale.py`, `verify_primal.py`, `verify_arithmetic.py`, `mutate_all_dimensions.py`, `PARITY.json`), and PR metadata + `@ahrazzle`'s existing scope comment are in `./raw_625.json`.

Strict Phase-1 discipline (zero Lean boilerplate, zero PR drafts — hunt for mathematical TRUTH, hidden gaps, counterexamples, sharpenings, and depth-1/depth-2 unlocks!):

1. **T0 Own-Terms Excavation:** Read `README.md`, `MANUSCRIPT.md`, and `raw_625.json` in `zero-aska`'s own terms. State the exact hypotheses (`N >= d+2`, `n_1 <= m = N-d-1`, or outside that regime), definitions of `mu`, `sigma`, `theta`, and the exact proof chain from `#518`/`#520`/`#541` -> `Theorem A` -> `Corollary` (Jung–Lew `arXiv:2504.01181 §7`, Conjecture C of `#520`, $k \ge 4$, $d \ge 17$).
2. **Line-by-Line Adversarial Proof Audit (Hunt for Real Gaps & Edge Cases!):**
   - Audit EVERY step of `MANUSCRIPT.md`: the Gale transfer, the reduction to symmetric squares $\{v_i \odot v_j\}$ (and any characteristic / genericity / rank-preserving specialization assumptions!), the induction or specialization argument in $d \ge 17$, the reduction to ONE star and ONE triangle, the boundary cases (`n_1 = m`, `n_1 > m`, small parts `n_k = 1, 2`, large `k = 5, 6, 7, ...`, near-equal partitions vs maximally unbalanced partitions, tie-breaking between `mu`, `sigma`, `theta`), and whether ANY lemma has a hidden hypothesis, off-by-one, or unproved special case!
   - Separate *prototype/exposition friction* (Law 2) from true *structural gaps* or *counterexamples*.
3. **Zero-Shared-Code Independent Exact Oracle (`oracle_math0_625_astra.py`, <= 15s CPU):**
   - Write a completely independent Python script (zero code copied from `repo/`) computing exact generic rigidity rank BOTH directly (primal rigidity matrix over large prime fields $\mathbb F_p$, multi-prime Schwartz–Zippel) AND via independent Gale dual symmetric squares, targeting:
     - Adversarial regimes BEYOND `zero-aska`'s checked grid (e.g., $d = 17..28$, $k = 4, 5, 6, 7, 8$, boundary $n_1 = m$ and $n_1 = m+1$, simultaneous near-ties $\mu \approx \sigma \approx \theta$, minimal-rigidity edge cases, and the regime $n_1 > m$ flagged in `@ahrazzle`'s comment!).
     - Also test whether `zero-aska`'s exact formula extends or breaks for natural generalizations (e.g. $K_{n_1,\dots,n_k} - e$, 1-extensions, or higher-degree symmetric tensors $S^3$ / cofactor rigidity!).
4. **Why-Peel (T1–T4) & Forward Unlocks (`U-1..U-3`):**
   - WHY does a graph with arbitrarily many parts $k$ and arbitrary dimension $d$ collapse to ONLY *one* star (`STAR`) and *one* triangle (`TRI`) plus `Maxwell`? What is the coordinate-free algebraic/cohomological reason that no 4-clique ($K_4$ part-subset) or higher hyper-defect ever beats `max(0, mu, sigma, theta)`?
   - What **long-open doors** immediately unlock if Theorem A holds (e.g. complete classification of global rigidity / stress-matrix rank for complete multipartite graphs, $C_2^1$-cofactor / $S^3$ symmetric-cube rigidity, or exact minimal Lean-formalizable combinatorial core)?
5. **Clear Verdict & Actionable Dispositions (`ESCALATE_TO_PROVER`, `RE_ENTER_PORTAL_<X>`, `HOLD_NO_PR`, plus whether there is a concrete mathematical fix or sharp extension worth posting as a review comment on `math0#625`).**

Write your complete report to `MATH0_625_ASTRA_AUDIT_MAP.md` (`12–18 KB`) and ensure `oracle_math0_625_astra.py` runs cleanly (`rc=0`) with every reported number grounded in its exact output.
