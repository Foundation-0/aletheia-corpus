# Task: Asymmetric KV-Cache Quantization (b_K vs b_V), Attention Rank Cliffs & PD-Disaggregation Bandwidth Unlock

You are executing an autonomous, CPU-only (< 150 MiB RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical & empirical science strike for `Foundation-0/f0`.

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`. Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0-asym-kv-pd` and `rm -rf` it after pushing and opening the PR (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script in the PR under all 3 modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` with `0` findings.

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml10_pd_disagg_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/NEURIPS26_CONVERGENCE_REPORT.md` (specifically the `0xSero/turboquant` and `OSCAR`/`flash-hadamard` entries)

## Scientific Objectives (Exact-Operator Derivation + Exact-Q Oracles + Out-of-Sample Empirical Ablations)
Strip asymmetric KV-cache quantization (`b_K` bits on keys vs `b_V` bits on values, as in TurboQuant / KIVI / KVQuant) to its bare exact operators and test every claim honestly (steelman first, falsify over-broad claims with minimal counterexamples):

1. **Exact First-Order & Tropical Softmax-Rank vs Linear Value Distortion Operator:**
   - For attention output $o = \sum_{i=1}^n p_i v_i$, $p = \operatorname{softmax}(s)$, $s_i = q^\top k_i / \sqrt{d}$:
     - Key quantization $\delta k_i$ induces logit shift $\delta s_i = q^\top \delta k_i / \sqrt{d}$, pushing through the nonlinear softmax covariance Jacobian $\delta p = (\operatorname{diag}(p) - p p^\top)\delta s$ PLUS a discrete **tropical attention-argmax / top-$k$ rank-flip caustic** whenever $|\delta s_i - \delta s_j| \ge s_{(1)} - s_{(2)}$ (connect rigorously via exact $\ell_1$-box / tropical upper-hull stability radius).
     - Value quantization $\delta v_i$ enters purely linearly as $\sum_i p_i \delta v_i$, with error variance contracted by the inverse participation ratio $\operatorname{IPR}(p) = \sum_{i=1}^n p_i^2 \in [1/n, 1]$.
   - Prove exact closed-form / exact-$\mathbb{Q}$ (`fractions.Fraction` + `int`, zero shared code between symbolic oracle and numerical verifier) formulas for:
     - Exact finite-difference & Jacobian sensitivity ratio between key-bit budget $b_K$ and value-bit budget $b_V$.
     - **Sharp Crossover Theorem:** Necessary and sufficient condition under fixed total KV bit budget $b_K + b_V = 2b$ for asymmetric $(b_K > b_V)$ to strictly beat symmetric $(b, b)$.
     - **Honest Counterexample Theorem (Refuting Blanket "$b_K > b_V$ Always Wins"):** Construct explicit minimal exact-$\mathbb{Q}$ attention instances where **$b_V > b_K$ strictly beats $b_K > b_V$** (e.g., flat/uniform attention or tightly clustered keys / high-value-norm dispersion / zero-covariance value regimes where softmax shift cancels while linear value noise dominates). Quantify exact crossover boundary.

2. **Coupling Asymmetric $(b_K, b_V)$ to Paged-KV Admission & PD-Disaggregation Blocking Flow-Shop:**
   - Couple $(b_K, b_V)$ page-byte footprints directly into the exact max-plus blocking flow-shop recurrence for prefill/decode (PD) disaggregation and weighted capped-simplex paged-KV admission:
     - Derive exact transfer-time compression gain and exact TBT-win boundary shift when migrating from $(b, b)$ to asymmetric $(b_K, b_V)$ or lower total bits $B_{\mathrm{tot}} = b_K + b_V$.
     - Compare exact integer DP paged-KV admission against naive nearest/floor/fluid rounding under heterogeneous mixed-$(b_K, b_V)$ layer menus (exact overflow counts, utilization, and feasible Pareto frontier).

3. **Key-Rotation & Outlier Preconditioning Comparison (CPU-Only, Deterministic Multi-Seed + Matched Nulls):**
   - Across `>= 20` deterministic seeds (keeping RAM `< 150 MiB` and total runtime `< 90s`), evaluate realistic heavy-tailed / outlier-channel attention blocks under:
     - Unrotated uniform quantization,
     - Per-channel key scaling,
     - Randomized `FWHT` (Walsh–Hadamard + random Rademacher signs),
     - Eigenbasis / PCA rotation (testing rotated quantization anisotropy / mismatch cliffs!).
   - Compare across $(b_K, b_V) \in \{2, 3, 4\}^2$ on exact attention output MSE, top-1/top-k attention rank-flip rate, and matched shuffled/isotropic null controls. Report where each method wins AND where it fails honestly.

4. **Mandatory Recursive "Why?" Peeling to Physical Bedrock & Unlock Horizon:**
   - Include a dedicated section peeling *"Why?"* layer by layer until physical/information-theoretic bedrock (rate-distortion / Shannon / softmax Jacobian curvature / tropical polyhedral boundary), explicitly including the line `BEDROCK_MARKER: YES` in the analysis report.
   - Map concrete depth-1/2 unlock candidates (strictly typed operators, zero vocabulary smuggling).

## Repository Packaging & Shipping (`Foundation-0/f0`)
1. Inspect `Foundation-0/f0` structure (check how recent `experiments/` or `studies/` PRs `#96..#101` are laid out) and match the exact canonical directory layout, placing all new work under a clean self-contained subdirectory (e.g., `experiments/asym_kv_quant_pd/` or matching existing convention) on branch `feat/asym-kv-quant-pd-operator`.
2. Include:
   - `README.md` (`apros` voice, honest `N0`/`N1` scope tags, exact tables & formulas, reproducible commands),
   - `ANALYSIS.md` (proofs, counterexamples, recursive Why-peel with `BEDROCK_MARKER: YES`, unlock frontier),
   - Exact-$\mathbb{Q}$ oracle + numerical ablation verifier script(s) & deterministic JSON/CSV summary artifact(s) (`WEIGHTS=0`, tiny text files only).
3. Run all 3 Python verification modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan`.
4. Commit with `Ahraz Arifuddin <shahid@askaconsult.com>`, push branch to `origin`, open PR on `Foundation-0/f0` using `gh pr create --body-file - <<'EOF'` (`apros` voice, clean summary, zero internal IDs/host paths/AI vendor names). Check hosted CI status once created.
5. Delete `$HOME/.cache/aletheia-work/f0-asym-kv-pd` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact theorems, counterexample numbers, DP vs naive overflow counts, rotation ablation summary
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
