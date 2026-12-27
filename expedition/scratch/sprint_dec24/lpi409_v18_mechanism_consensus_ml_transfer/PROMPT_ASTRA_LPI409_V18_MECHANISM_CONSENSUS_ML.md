# Stage-2 Multi-Agent Aggregation, Incentive Routing, Stable Matching & Fault-Tolerant Consensus Transfer

You are executing a rigorous, preregistered Stage-2 multi-agent / ensemble / decentralized-inference transfer study derived strictly from the verified 560-theorem formalisation at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/`

Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer`
Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable`

## Core Mandate (Exact-Operator Transfer — Zero Vocabulary Smuggling!)
First inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/FINDINGS.md` and `deliverable/lean/MechanismConsensus/*.lean`. Transfer its exact algebraic/combinatorial operators across four multi-agent ML & decentralized inference architectures, WITH explicit honest boundary & falsification stress arms:

1. **Pillar 1 — Preference Aggregation & Strategic-Judge Immunity (`arrow_iff`, `gibbard_satterthwaite`, `plurality_manipulable`, `borda_manipulable`, `runoff_manipulable`, `black`, `median_wins`, `odd_needed`, `cycle_beside_winner`) $\to$ Multi-Judge Reward/Ensemble Aggregation:**
   - Compare plurality, Borda, runoff, and Condorcet/median aggregation across paired synthetic multi-judge preference ensembles ($\ge 3$ candidate responses).
   - Measure exact manipulability rate when one biased/strategic judge misreports its ranking on unrestricted profiles vs **exact zero-manipulation immunity under odd-count single-peaked scalar rubrics** (`black`/`median_wins`)!
   - Explicitly test honest boundaries: (a) **even number of single-peaked judges** (`odd_needed`: tie vulnerability!), (b) **majority cycle sitting beside a dominant winner** (`cycle_beside_winner`: cycle does NOT prevent a Condorcet winner!), and (c) **2-candidate binary reranking** (`may_iff`/`majority_strategyProof`: immune without single-peakedness!).
2. **Pillar 2 — Truthful Compute-Slot Auctions vs Rebate & Collusion Failure (`groves_truthful`, `clarke_no_deficit`, `no_balanced_mechanism`, `rebate_breaks_truth`, `losers_gain_together`, `third_bidder_ends_revenue`, `small_auction_balances`, `larger_auction_fails`) $\to$ Competing-Agent Priority / Compute-Budget Routing:**
   - Compare Clarke-pivot truthful priority routing vs naive first-price / proportional-rebate / equal-rebate surplus-sharing allocation across paired competing-agent valuation tasks.
   - Measure truthfulness (zero single-agent gain from misreporting under Clarke vs positive manipulation under equal-rebate / first-price), zero-deficit guarantee, and exact budget-balance subsidy/surplus gap (`no_balanced_mechanism`).
   - Explicitly test ALL THREE honest failure/bypass boundaries: (a) **2-agent loser collusion** (`losers_gain_together`: two losing agents jointly inflate bids and BOTH gain!), (b) **non-monotone revenue under a 3rd bidder** (`third_bidder_ends_revenue`: revenue collapses `5 -> 0`!), and (c) **small discrete bid grids where budget-balanced truthful routing DOES exist** (`small_auction_balances` vs `larger_auction_fails`)!
3. **Pillar 3 — Two-Sided Deferred Acceptance vs Greedy Dispatch & Strategic-Receiver Misreporting (`accept_stable`, `accept_best`, `accept_worst`, `matched_invariant`, `proposer_strategyProof`, `receiver_gain_iff`, `crossed_gain`, `complete_list_gain`, `complete_two_by_two`) $\to$ Request-to-Expert / Task-to-Worker Two-Sided Matching:**
   - Compare deferred acceptance (task-proposing and worker-proposing) vs greedy score-first matching on paired synthetic two-sided preference/routing markets.
   - Verify zero blocking pairs under deferred acceptance vs nonzero blocking-pair instability under greedy dispatch, exact Rural-Hospitals invariance of matched capacity across stable matchings, and zero proposer gain from misreporting.
   - Explicitly test ALL honest receiver-manipulation boundaries: (a) **shortened-list truncation gain** on 2x2 markets (`crossed_gain`), (b) **complete-list misreporting gain** on 3x3 markets (`complete_list_gain`), (c) **exact safety of complete-list 2x2 markets** (`complete_two_by_two`), and (d) **exact iff condition** (`receiver_gain_iff`: receiver can gain iff it has $\ge 2$ distinct stable partners!).
4. **Pillar 4 — Exact $3f+1$ Byzantine vs $2f+1$ Crash/Non-Equivocating Quorums (`consensus_iff`, `equivocation_cost`, `crash_consensus_iff`, `quorum_safe_iff`, `fixed_quorum_unsafe`) $\to$ Fault-Tolerant Multi-Model Verification & Swarm Consensus:**
   - Test exact safety (zero conflicting commits) and liveness across paired multi-verifier ensembles under (i) equivocating Byzantine verifiers, (ii) non-equivocating / signed-commit faulty verifiers, and (iii) crash-only verifiers across `(n, f, q)` configurations.
   - Verify exact **`2q > n + f` safety cliff**: confirm that naive `q = 2f + 1` causes double-commit safety violations whenever `2(2f+1) <= n + f` (specifically `n = 5, f = 1, q = 3`, `fixed_quorum_unsafe`!), while `q = 2f + 1` IS safe at `n = 3f + 1`!
   - Verify the exact **`f`-node equivocation tax**: removing equivocation (via deterministic hash-committed messages) reduces minimum verifier count from `3f + 1` to `2f + 1`, AND explicitly quantify the honest throughput/quorum-size trade-off when `n > 3f + 1`!

## Strict Engineering, Formal Verification & Scientific Rigor Standards
- **CPU-Only & Resource Cap:** Strictly CPU (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`). Zero GPU usage.
- **Preregistration First:** Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running final paired-seed experiments (`16–20` preregistered contrasts across `16` paired seeds, exact two-sided sign test + exact rational Holm-Bonferroni correction using `fractions.Fraction`, including explicit honest stress/falsification arms!).
- **Lean 4.37.1 (`Init`-only) Formalisation (`deliverable/lean/`):**
  - Pin `lean-toolchain` to `leanprover/lean4:v4.37.1`.
  - Build a clean self-contained `Init`-only Lean 4 library (reusing core source modules cleanly under `Transfer/Source/` if helpful, AND proving **new genuine Stage-2 multi-agent transfer theorems** in `Transfer/*.lean` & `Transfer.lean` — e.g., multi-judge rubric manipulation vs single-peaked immunity, Clarke compute-auction truthfulness vs equal-rebate breakdown & 2-loser collusion witness, two-sided dispatch stability vs greedy blocking witness & receiver-gain iff, and verifier-quorum `2q > n + f` safety vs `q = 2f + 1` double-commit witness + equivocation-cost reduction!).
  - Compile with `lake build --wfail` (RC=0, zero warnings/errors), verify with `$HOME/.local/bin/leanchecker --fresh` (NEVER pass `--help` to `leanchecker`!) plus independent `#print axioms` check confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms. Save `deliverable/lean_replay.txt` and `deliverable/lean/check.sh`.
- **Independent Exact-Rational Oracle & R4 3-Mode Parity:**
  - Write `study.py`, `replay.py`, `verify_exact_oracle.py`, and `check_modes.py` (exact `fractions.Fraction` / `int`, zero bare `assert` statements, deterministic seeded execution).
  - Verify ALL CSVs and `oracle_replay.txt` are byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`mode_checks.json`).
- **Publication-Grade External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
  - Write `deliverable/FINDINGS.md` (`<= 2500 B`, crisp, dense, Raz's voice — include summary table of wins/ties/reversals + honest limits), `deliverable/MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` (full report with all preregistered contrasts, exact rational p-values, Lean theorem anchors, and honest limits), and `deliverable/README.md`.
  - **STRICT PROSE HYGIENE:** Zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` paths, **zero em-dashes (U+2014)**, zero `.html` files, honest `N0`/`N1` tags!
  - Verify `0` failures and `0` warnings on ALL three markdown files via:
    ```bash
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
    ```
- **Seal `deliverable/SHA256SUMS`:** Exclude `.lake/` and `__pycache__/`; verify `(cd deliverable && sha256sum -c SHA256SUMS)` exits 0 with 100% `OK`.
