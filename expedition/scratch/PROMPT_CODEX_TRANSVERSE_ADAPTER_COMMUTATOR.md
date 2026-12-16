# Task: Drop-In Exact-Arithmetic Multi-Adapter Composition, Quantization Commutator & Looped Frechet Module (`Moissanite-Labs/transverse-interp`)

You are implementing a clean, standalone, zero-heavy-dependency production Python module + test suite in **`Moissanite-Labs/transverse-interp`**.

## Mandatory Constraints
1. **ZERO Merge Conflict with Open PRs `#26`, `#27`, `#28`, `#29`:**
   - First inspect `gh pr view 29 --repo Moissanite-Labs/transverse-interp --json files` (and check `#26`, `#27`, `#28` if relevant).
   - Do **NOT** modify ANY file touched by PR `#29` (`exact_stability/__init__.py` or any other file in `#29` — check the exact file list first! If `#29` creates `exact_stability/__init__.py`, place this PR in a completely disjoint new top-level package or disjoint directory, e.g. `adapter_commutator/` + `tests/test_adapter_commutator.py`, or check `Moissanite-Labs/transverse-interp` `main` layout so there is ZERO file overlap with `#26..#29`!).
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any docs or PR body. Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By`.
3. **Resource & Code Hygiene Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Standard library (`fractions`, `math`, `dataclasses`, `typing`) only! Zero bare `assert` statements anywhere in the module or test suite (use `if not ...: raise AssertionError(...)` or `unittest` so `-O` parity is 100%).
4. **Workspace Cleanup:** Clone `https://github.com/Moissanite-Labs/transverse-interp.git` into `$HOME/.cache/aletheia-work/ti-adapter-commutator`, create branch `feat/adapter-commutator-guards` from `main`, push and open PR, wait up to 90s for CI, then `rm -rf $HOME/.cache/aletheia-work/ti-adapter-commutator` (`CLEANUP_OK=YES`).

## Local Formula Receipts to Read First (Verbatim Truth — Zero Guessing!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml13_weight_edit_commutator_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit_receipt.txt`

## Exact Module API Specification (Disjoint Package, e.g. `adapter_commutator/guards.py`)
Implement clean, typed dataclasses and exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) + float-safe wrappers packaging our certified multi-adapter composition and quantization commutator theorems:

1. **Metric-Weighted Adapter Gram & Schur Right-Projection Oracle:**
   - `adapter_gram_condition(L, G, edits) -> AdapterGramResult`: Computes exact rational cross-edit Gram matrix $\mathcal{M}_{ij} = \operatorname{tr}(L \Delta W_i G \Delta W_j^\top)$, exact pairwise metric cosines, Gershgorin bracket $[1 - d, 1 + d]$ ($d = (k-1)\varepsilon < 1$), exact condition bound $(1+d)/(1-d)$, and $\sqrt{2}$ orthogonality threshold $3 - 2\sqrt{2}$ check.
   - `schur_right_project_edit(G, anchor_basis_U, target_edit) -> SchurProjectionResult`: Computes exact $G$-weighted right-projected edit satisfying $\Delta W_{\mathrm{proj}} U = 0$, exact Schur residual loss $y^\top (C - B^\top A^{-1} B) y$, and exact forgone frozen gap $\|A^{-1} B y\|_A^2$ (verifying right vs Euclidean vs two-sided witness `49/5`, `14`, `109/2`).

2. **TIES Sign-Voting & DARE Rescaled-Drop Exact Risk Diagnostics:**
   - `ties_sign_flip_audit(edits, top_fraction)` & `dare_excess_variance(L, G, edit, drop_p) -> DareVarianceResult`: Exact TIES majority sign-flip detector (witness: top-half `(1/8, 1), (-1/16, 0)` flips `+1/32 -> -1/16`, loss `17` vs `5/4` vs `1`) and exact DARE excess quadratic risk $\frac{p}{1-p} \sum \text{diagonal energy}$ (witness: $p = 1/3$, risk `180 + 184/2 = 272`).

3. **Fused vs Separate Quantization Commutator & Low-Rank Carry Width Guard:**
   - `quantization_commutator_audit(edits, fmt) -> CommutatorAuditResult`: Exact symmetric uniform `INT2`/`INT3`/`INT4` and `FP4 E2M1` half-gap bounds ($h = 1/2, 1/6, 1/14, 1/6$), peak separate vs fused bounds $h S$ vs $h r S$, equal-peak commutator ceiling $2 h s (k-1)$, and dual regime recommender classifying when separate beats fused (dynamic-range mismatch, e.g. `(1, 0) + (0, 1/32)`) vs when fused beats separate (coherent rounding/dead-zone cancellation, e.g. `(1, 1/32) + (1/32, 1)` or alternating `(±1, 1/32)`).
   - `low_rank_carry_bit_width(b: int, f: int, ranks: Sequence[int], shifts: Sequence[int]) -> int`: Exact signed carry width $b + f + \lfloor \log_2(\sum \operatorname{rank}_i \cdot 2^{\mathrm{shift}_i}) \rfloor$ (verifying aligned `3x4` full/symmetric `10/9` bits).

4. **Weight-Tied Looped-Block Discrete Frechet Amplification Guard:**
   - `looped_frechet_derivative(W, E, steps_T) -> FrechetResult`: Exact rational discrete Frechet derivative $D_T(W)[E] = \sum_{j=0}^{T-1} W^j E W^{T-1-j}$ and exact nonlinear discrepancy $(W+E)^T - W^T - D_T(W)[E]$ (verifying $W = I + s e_{12}, E = c e_{21}$ giving $c s \binom{T}{2}$ diagonal, $c s^2 \binom{T}{3}$ upper corner, and cross Gram $4 T \binom{T}{3}$ at $s=2$).

5. **Self-Test Entrypoint (`if __name__ == "__main__":`)**: Deterministic zero-bare-assert verification of every witness above across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Testing, Audits & Shipping
1. Run `pytest` (or `unittest` + `pytest`) on the new test suite (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. Run all 3 strict Python parity modes (`-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONPATH=.`).
3. Run `$HOME/.local/bin/aletheia audit-check <new_pkg_dir> --safety-scan` and `<new_test_file> --safety-scan` — verify `PASS` (`0` findings).
4. Commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push `feat/adapter-commutator-guards` to `origin`, open PR on `Moissanite-Labs/transverse-interp` via `gh pr create --body-file - <<'EOF'` (`apros` voice), wait up to 90s for CI checks, then `rm -rf $HOME/.cache/aletheia-work/ti-adapter-commutator` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_adapter_commutator_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR26_29=YES`
- Exact pytest count, self-test check count, verified witness values (`49/5,14,109/2`, TIES `17,5/4,1`, DARE `272`, dual `1/32` witnesses, carry `10/9`, Frechet `4T binom(T,3)`)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
