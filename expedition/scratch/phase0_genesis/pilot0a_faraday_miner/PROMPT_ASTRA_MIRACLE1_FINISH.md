# Phase-0 -> Phase-1 Miracle 1 Analytic Finisher (`LPI-490`)

You are continuing and **FINISHING** our GPT-6.3-Astra ULTRA breakthrough on Miracle 1 (signed split-shift nonlinear flow $T(x) = R^{-1}u + R^{+1}v$ on $\mathbb{R}^d$, where $u_i = \min(x_i, x_{i+1})$ and $v_i = \max(x_i, x_{i+1})$ or exact convention from `miracle_1.py`).

## First Read (Takes 30 seconds!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/ASTRA_MIRACLE1_RESCUE_NOTES.md` — contains your OWN rescued breakthroughs from the previous 953 KB run before timeout!
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/miracle_1.py` (exact map definition!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/NEON_GUILLOTINE_PILOT0A.md` (only if needed for exact comparison).

## CRITICAL TIME DISCIPLINE (MUST FINISH WITHIN 420 SECONDS!)
Your previous run ALREADY discovered the crown jewels — DO NOT re-explore from scratch! Lock down, rigorously verify in exact arithmetic, and WRITE BOTH DELIVERABLES within 5 minutes:

1. **Theorem 1 — Independent-Set Min-Sum Lyapunov Family:**
   Prove cleanly that for every $j \in \{1, \dots, \lfloor d/2 \rfloor\}$, $L_j(x) = \min \{ \sum_{i \in S} x_i : S \subset \mathbb{Z}_d,\; |S|=j \text{ nonadjacent} \}$ (verify exact sign/dual max-sum $U_j$ as well!) is **strictly/weakly monotone** under $T$ (state exact direction, exact proof in <= 15 lines, AND exact invariance on recurrent orbits!).
2. **Theorem 2 — Exact $d=7$ Quadratic-Irrational $(\sqrt{17}-3)/2$ Counterexample to Finite-Time Lock on $\mathbb{R}^d$:**
   Give the **EXACT symbolic initial vector $x^{(0)} \in \mathbb{Q}(\sqrt{17})^7$** (exact algebraic entries, ZERO floats!), prove that in the moving frame every 3 steps the residual contracts by **exact factor $\lambda = (\sqrt{17}-3)/2 \in (0,1)$** while staying strictly nonzero for ALL $t \ge 0$, proving that finite-time exact periodic lock FAILS on $\mathbb{R}^7$ (exposing why binary64 tolerance tests saw false finite-time locks!)!
3. **Theorem 3 — Exact Rational / Integer Finite-Time Collapse vs Real Asymptotic Convergence + Siphon & Recurrent Strata Qualification:**
   - State and prove (or give the exact sharp status + finite test for) what holds over $\mathbb{Z}^d / \mathbb{Q}^d$ (does every rational start terminate in finite time, or can even rational starts stay non-locking? Check clearly!),
   - Give the exact 3-step formula for the $d=7$ $\Theta(1/\epsilon)$ siphon pump,
   - Give the exact qualification of mixed 2- and 3-site attracting strata vs recurrent states with NO adjacent ties!
4. **Honest Prior-Art & Novelty Check (`N0`/`N1`/`N2`):**
   Compare against box-ball / ultra-discrete KdV / Hirota-Miwa / Yang-Baxter tropical maps / min-plus lattice flows / sorting networks. Clearly state whether this exact map + independent-set Lyapunov family + $(\sqrt{17}-3)/2$ asymptotic counterexample is `N2` (genuinely new theorem suitable for a standalone Lean 4 + R4 `Foundation-0/math0` Trophy PR!).

## Required Deliverables (WRITE BOTH EARLY — BY MINUTE 4!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/verify_miracle1_theorem.py` — standalone pure-stdlib exact-arithmetic verifier (`int`, `fractions.Fraction`, exact `Q(sqrt(17))` pair arithmetic `(a, b)` for $a + b\sqrt{17}$, ZERO floats, `0` bare `assert`s, run with `python3 -I -B`, exits `0` cleanly!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/MIRACLE1_ANALYTIC_BREAKTHROUGH.md` — self-contained mathematical report (`<= 140` lines) starting with exact Verdict (`PROVED_SHARP_BOUNDARY_WITH_COUNTEREXAMPLE` / `PROVED_UNIVERSAL_THEOREM`), all exact theorems & proofs, exact oracle SHA-256 & output, novelty `N0`/`N1`/`N2`, and Phase-2 Lean 4 formalization readiness!
