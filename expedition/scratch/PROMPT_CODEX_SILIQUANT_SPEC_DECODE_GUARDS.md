# Task: Drop-In Exact-Arithmetic Speculative Decoding Acceptance, Speedup & Verify-Burst KV DP Module (`Moissanite-Labs/siliquant`)

You are implementing a clean, standalone, zero-heavy-dependency production Python module + test suite in **`Moissanite-Labs/siliquant`**.

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PRs `#196`, `#197`, `#198`, `#199`, and `#200`:**
   - First inspect `gh pr view 196/197/198/199/200 --repo Moissanite-Labs/siliquant --json files`.
   - Do **NOT** touch ANY file modified in `#196..#200` (`Makefile`, `siliquant/exact_guards.py`, `siliquant/kv_serving_guards.py`, `siliquant/asym_kv_allocator.py`, `siliquant/moe_router_guards.py`, `siliquant/training_ns_guards.py`, or their tests)!
   - Create strictly disjoint new files:
     - `siliquant/spec_decode_guards.py`
     - `tests/test_spec_decode_guards.py`
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Standard library (`fractions`, `math`, `dataclasses`, `typing`) only for `siliquant/spec_decode_guards.py`. Zero bare `assert` statements anywhere in `siliquant/spec_decode_guards.py` or `tests/test_spec_decode_guards.py` (use explicit `if not ...: raise AssertionError(...)` or `unittest` so `-O` parity is 100%).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant-spec-decode-guards`, create branch `feat/spec-decode-guards` from `main`, push and open PR, wait up to 90s for CI, then `rm -rf $HOME/.cache/aletheia-work/siliquant-spec-decode-guards` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml16_spec_decode_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_training_ns_guards_receipt.txt`

## Exact Module API Specification (`siliquant/spec_decode_guards.py`)
Implement clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float-safe wrappers packaging our certified speculative decoding laws:

1. **Exact Total Variation Acceptance Bound & Greedy $\tau \to 0^+$ Cliff Guard:**
   - `tv_acceptance_bound_rational(ratio_t: Fraction) -> Fraction`: Exact sharp upper bound $\mathrm{TV}(p, q) \le (t - 1)/(t + 1)$ for multiplicative tilt $r_i \in [1/t, t]$ ($t = e^{\varepsilon/\tau}$), plus exact attainment evaluator verifying $t = 3, p = (1/4, 3/4), r = (3, 1/3)$ attains exact `1/2` (while balanced `(1/2, 1/2)` gives `2/5`).
   - `greedy_acceptance_exact(target_argmax_set, draft_argmax_set) -> Fraction` and `greedy_box_safety_check(gap: Fraction, eps: Fraction) -> GreedySafetyResult`: Exact $\tau \to 0^+$ acceptance $|A \cap D| / \max(|A|, |D|)$ and strict safety iff $\text{gap} > 2\varepsilon$ (noting equality permits tie!).

2. **Exact Speculative Speedup & Optimal Lookahead Oracle:**
   - `speculative_speedup(alpha: Fraction, cost_c: Fraction, gamma: int) -> Fraction`: Exact rational speedup $S(\gamma, \alpha, c) = \frac{1 + \alpha + \dots + \alpha^\gamma}{1 + \gamma c}$ (strict win $S > 1 \iff \sum_{j=1}^\gamma \alpha^j > \gamma c$).
   - `optimal_lookahead(alpha: Fraction, cost_c: Fraction, max_gamma: int) -> OptimalLookaheadResult`: Exact discrete maximizer $\gamma^*$ (verifying `INT3` `(3/4, 1/8)` vs `INT8` `(7/8, 3/8)` at $\gamma^* = 4$: `781/384` vs `15961/10240`, AND cliff witness `(6/7, 4/7) -> (0, 1)` where `INT4` $c=1/5, \gamma=4$ gives `25/9` while `INT2` $c=1/10$ collapses to forced `10/11` / optional `1`).

3. **Verify-Burst Paged-KV Exact Integer DP Lookahead Planner:**
   - `plan_verify_burst_lookaheads(capacity_pages: int, requests: Sequence[Sequence[tuple[int, Fraction]]]) -> VerifyBurstPlanResult`: Exact integer DP assigning per-request `(pages, expected_tokens)` options maximizing total expected tokens under strict $\sum w_i(\gamma_i) \le K$ (`0` verify-burst overflow!), with side-by-side comparison against best feasible uniform $\gamma$ and fixed/nearest/fluid baselines.

4. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Deterministic zero-bare-assert verification of every witness above across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Testing, Audits & Shipping
1. Run `pytest tests/test_spec_decode_guards.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes (`-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONPATH=.`) on BOTH files.
3. Run `$HOME/.local/bin/aletheia audit-check siliquant/spec_decode_guards.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_spec_decode_guards.py --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/spec-decode-guards` to `origin`, open PR on `Moissanite-Labs/siliquant` via `gh pr create --body-file - <<'EOF'` (`apros` voice), wait up to 90s for CI checks, then `rm -rf $HOME/.cache/aletheia-work/siliquant-spec-decode-guards` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_spec_decode_guards_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196_200=YES`
- Exact pytest count, self-test check count, verified witness values (`t=3 -> 1/2 vs 2/5`, `781/384 vs 15961/10240`, `25/9 vs 10/11`, DP `0` overflows)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
