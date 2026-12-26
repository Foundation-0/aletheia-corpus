# Task: Drop-In Exact-Arithmetic Asymmetric KV Allocator & Attention Rank-Stability Module (`Moissanite-Labs/siliquant`)

You are implementing a clean, standalone, zero-heavy-dependency production Python module + test suite in **`Moissanite-Labs/siliquant`** (note: canonical repo is `Moissanite-Labs/siliquant`).

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PRs `#196` and `#197`:**
   - First inspect `gh pr view 196 --repo Moissanite-Labs/siliquant --json files` and `gh pr view 197 --repo Moissanite-Labs/siliquant --json files`.
   - Do **NOT** touch ANY file modified in PR `#196` or PR `#197` (`Makefile`, `siliquant/exact_guards.py`, `tests/test_exact_guards.py`, `siliquant/kv_serving_guards.py`, `tests/test_kv_serving_guards.py`, etc.)!
   - Create strictly disjoint new files:
     - `siliquant/asym_kv_allocator.py`
     - `tests/test_asym_kv_allocator.py`
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Standard library (`fractions`, `math`, `dataclasses`, `typing`) only for `siliquant/asym_kv_allocator.py`. Zero bare `assert` statements anywhere in `siliquant/asym_kv_allocator.py` or `tests/test_asym_kv_allocator.py` (use explicit `if not ...: raise AssertionError(...)` or `unittest` so `-O` parity is 100%).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant-asym-kv-allocator`, create branch `feat/asym-kv-allocator` from `main`, push and open PR, wait up to 90s for CI, then `rm -rf $HOME/.cache/aletheia-work/siliquant-asym-kv-allocator` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_kv_serving_guards_receipt.txt`

## Exact Module API Specification (`siliquant/asym_kv_allocator.py`)
Implement clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float wrappers packaging our certified asymmetric KV-cache quantization and coupled Kronecker stability laws:

1. **Asymmetric Key/Value Bit Allocation Oracle:**
   - `tangent_asymmetric_allocation_check(key_weight: Fraction | float, value_weight: Fraction | float, shift_r: int) -> AsymmetricAllocationResult`: Exact tangent crossover $A 4^{-u} + B 4^{-w}$ favouring $(b+r, b-r)$ over symmetric $(b, b)$ iff $A > 4^r B$ (and exact symmetric / value-heavy regime classification, preventing blanket "$b_K > b_V$ always wins" errors on flat/merged-key heads!).
   - `nonlinear_asymmetric_boundary_check(key_risk_sym: Fraction, key_risk_shift: Fraction, ipr_sym: Fraction, ipr_shift: Fraction, value_scale_c: Fraction, base_bits: int, shift_r: int) -> NonlinearBoundaryResult`: Exact finite nonlinear boundary $A_b - A_{b+r} > C 4^{-b}(4^r P_{b+r} - P_b)$ for independent centred values with expected perturbed inverse participation ratio $P$.

2. **Strict Top-$k$ Attention Box Stability Radius:**
   - `attention_topk_box_radius(query: Sequence[Fraction], keys: Sequence[Sequence[Fraction]], key_radii: Sequence[Sequence[Fraction]], top_k: int) -> AttentionBoxRadiusResult`: Exact certified top-$k$ attention-rank stability radius $\min_{i \in S, j \notin S} \frac{(s_i - s_j)\sqrt{d}}{\sum_m |q_m|(c_{im} + c_{jm})}$ (working in exact rational square-free form `gap_sq * d` vs `(denom)^2` so zero floating-point rounding creeps in!).

3. **Heterogeneous Mixed-$(b_K, b_V)$ Paged-KV Exact Integer DP Planner:**
   - `plan_heterogeneous_kv_pages(capacity_bytes: int, layer_menus: Sequence[Sequence[tuple[int, Fraction]]]) -> KVPagePlanResult`: Exact integer dynamic-programming planner selecting one `(bytes_cost, distortion)` option per layer to minimize total distortion subject to exact byte capacity (`0` overflow guaranteed), plus exact comparison against naive nearest/floor rounding.

4. **Non-Commuting 2x2 Coupled Kronecker Second-Moment Guard (Reverse Physics $\to$ Looped-Network Bridge):**
   - `coupled_kronecker_ms_check(F: Sequence[Sequence[Fraction]], K: Sequence[Sequence[Fraction]], p: Fraction, gain_s: Fraction) -> CoupledMSResult`: Constructs the exact $4\times 4$ rational Kronecker second-moment matrix $M_2(p, s) = p(F \otimes F) + (1-p)((F + sK) \otimes (F + sK))$ and computes exact $\det(I_4 - M_2)$ + exact Gershgorin/power/Lyapunov stability diagnostic, flagging cases where $FK \ne KF$ destabilizes a system below the scalar eigenvalue ceiling (witness: $F = I/2 + E_{12}$, $K = \frac{3}{8} E_{21} - \frac{1}{2} E_{22}$, $p = 3/4 \implies \det(I - M_2) = -99/1024$ despite scalar $p_{\max} = 4/5$!).

5. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Verifies all four exact modules across exact witnesses, counterexamples (flat `(1, 9, 49)/1024`, merged keys `(169, 49, 25)/9216`, crossover $f < 1/16$ vs $f > 5/32$, non-commuting $\det(I - M_2) = -99/1024$), and exact DP vs naive overflow checks with zero bare `assert`s.

## Testing, Audits & Shipping
1. Run `pytest tests/test_asym_kv_allocator.py` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.`) on BOTH `siliquant/asym_kv_allocator.py` and `tests/test_asym_kv_allocator.py`.
3. Run `$HOME/.local/bin/aletheia audit-check siliquant/asym_kv_allocator.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_asym_kv_allocator.py --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/asym-kv-allocator` to `origin`, open PR on `Moissanite-Labs/siliquant` via `gh pr create --body-file - <<'EOF'` (`apros` voice), wait up to 90s for CI checks, then `rm -rf $HOME/.cache/aletheia-work/siliquant-asym-kv-allocator` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_asym_kv_allocator_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196_197=YES`
- Exact pytest count, self-test check count, witness values (`(1,9,49)/1024`, `(169,49,25)/9216`, `det(I-M2)=-99/1024`, DP overflow counts)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
