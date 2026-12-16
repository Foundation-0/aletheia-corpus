# Task: Drop-In Exact-Arithmetic MoE Router Stability, Capacity-Cascade DP & Router Scaling Module (`Moissanite-Labs/siliquant`)

You are implementing a clean, standalone, zero-heavy-dependency production Python module + test suite in **`Moissanite-Labs/siliquant`**.

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PRs `#196`, `#197`, and `#198`:**
   - First inspect `gh pr view 196 --repo Moissanite-Labs/siliquant --json files`, `gh pr view 197 ...`, and `gh pr view 198 ...`.
   - Do **NOT** touch ANY file modified in `#196`, `#197`, or `#198` (`Makefile`, `siliquant/exact_guards.py`, `siliquant/kv_serving_guards.py`, `siliquant/asym_kv_allocator.py`, or their tests)!
   - Create strictly disjoint new files:
     - `siliquant/moe_router_guards.py`
     - `tests/test_moe_router_guards.py`
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Standard library (`fractions`, `math`, `dataclasses`, `typing`) only for `siliquant/moe_router_guards.py`. Zero bare `assert` statements anywhere in `siliquant/moe_router_guards.py` or `tests/test_moe_router_guards.py` (use explicit `if not ...: raise AssertionError(...)` or `unittest` so `-O` parity is 100%).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant-moe-router-guards`, create branch `feat/moe-router-guards` from `main`, push and open PR, wait up to 90s for CI, then `rm -rf $HOME/.cache/aletheia-work/siliquant-moe-router-guards` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml14_moe_router_caustics_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_asym_kv_allocator_receipt.txt`

## Exact Module API Specification (`siliquant/moe_router_guards.py`)
Implement clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float-safe wrappers packaging our certified MoE router quantization and capacity-cascade laws:

1. **Top-$k$ MoE Router Box-Stability Radius & Discontinuous Jump Bound:**
   - `moe_router_box_radius(x: Sequence[Fraction], router_rows: Sequence[Sequence[Fraction]], row_radii: Sequence[Sequence[Fraction]], top_k: int) -> RouterBoxRadiusResult`: Exact certified top-$k$ stability radius $\min_{i \in S_k, j \notin S_k} \frac{g_i(x) - g_j(x)}{\sum_m |x_m|(c_{im} + c_{jm})}$ over movable pairs (handling index ties cleanly; verifying `2/5` reversal witness!).
   - `moe_swap_jump_lower_bound(gate_weight_pk: Fraction, expert_diff_norm_sq: Fraction) -> Fraction`: Exact shared-gate limit jump norm squared $p_k^2 \|E_i - E_j\|_2^2$ and exact finite-step sensitivity witness (`5(2+t)/(6+4t)` approaching `5/3` from below).

2. **Router-vs-Expert Bit-Budget Crossover Oracle (`b_R` vs `b_E`):**
   - `router_vs_expert_allocation_check(split_sse_pair: tuple[Fraction, Fraction], aligned_sse_pair: tuple[Fraction, Fraction]) -> RouterBitAllocationResult`: Exact split-mass threshold deciding whether router-heavy `(8/2)` strictly beats uniform `(4/4)` (witness: threshold `401/29801`), AND explicit safe-router counterexample detector flagging when `INT2` router margin is already certified safe so expert-heavy `(2/4)` beats `(4/2)` (`4/49, 1/441, 0`).

3. **FIFO Capacity-Cascade Vulnerability Detector & Exact Min-Regret Capacity Assignment DP:**
   - `fifo_capacity_displacement_check(capacity: int, prior_count: int, added_before: int, removed_before: int) -> bool`: Exact displacement predicate $n < C \le n + \text{adds} - \text{removals}$ (verifying margin-4 victim displaced by $\delta = 1/512$!).
   - `exact_capacity_assignment_dp(scores: Sequence[Sequence[Fraction]], capacities: Sequence[int], top_k: int = 1) -> CapacityAssignmentResult`: Exact integer DP / exact branch-and-bound optimal capacity-constrained routing minimizing total routing regret with `0` capacity overflow violations, plus side-by-side comparison against FIFO greedy routing (verifying exact FIFO/nearest/DP regret witness `45, 36, 1/1024`).

4. **Router Row-Scale vs Hadamard Preconditioning Selector:**
   - `recommend_router_preconditioner(router_rows: Sequence[Sequence[Fraction]]) -> RouterPreconditionerResult`: Computes exact row-norm dynamic range ratio ($\max_i \|r_i\|_\infty / \min_i \|r_i\|_\infty$) vs intra-row peak-to-mean-square concentration ($\max_j r_{ij}^2 / (\|r_i\|_2^2 / d)$), recommending per-row scaling when cross-row imbalance dominates (`M2ML-14` finding where per-row beat raw/`FWHT`/`PCA` across `INT2`/`INT3`/`INT4`/`FP4`) vs `FWHT` + per-row scaling when intra-row outliers dominate.

5. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Deterministic zero-bare-assert verification of every witness above across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Testing, Audits & Shipping
1. Run `pytest tests/test_moe_router_guards.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes (`-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONPATH=.`) on BOTH files.
3. Run `$HOME/.local/bin/aletheia audit-check siliquant/moe_router_guards.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_moe_router_guards.py --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/moe-router-guards` to `origin`, open PR on `Moissanite-Labs/siliquant` via `gh pr create --body-file - <<'EOF'` (`apros` voice), wait up to 90s for CI checks, then `rm -rf $HOME/.cache/aletheia-work/siliquant-moe-router-guards` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_moe_router_guards_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196_197_198=YES`
- Exact pytest count, self-test check count, verified witness values (`2/5`, `401/29801`, `4/49,1/441,0`, FIFO/nearest/DP `45,36,1/1024`)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
