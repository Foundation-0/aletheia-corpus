# Task: Exact-Operator MoE Top-k Router Quantization Caustics, Capacity-Overflow DP & Router-vs-Expert Bit Allocation (`Foundation-0/f0`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical & empirical science strike for **`Foundation-0/f0`**.

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0-moe-router-caustics`, branch `feat/moe-router-quant-caustics`, match the exact canonical directory layout of PRs `#96..#103` (zero file overlap!), push & open PR on `Foundation-0/f0`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml13_weight_edit_commutator_receipt.txt`

## Scientific Objectives (Exact-Q Theorems, Minimal Counterexamples & Out-of-Sample Multi-Seed CPU Ablations)
Strip quantized Mixture-of-Experts (MoE) routing, token-buffer capacity overflows, and router-vs-expert bit allocation to bare exact algebraic operators:

1. **Exact Discontinuous Top-$k$ Router Caustic & Output-Jump Operator:**
   - For top-$k$ sparse MoE output $y(x) = \sum_{e \in S_k(g(x))} p_e(g(x)) E_e(x)$ where $g(x) = W_g x \in \mathbb{R}^E$ and $S_k$ is the top-$k$ expert set:
     - Prove exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) box-stability radius $r_{\mathrm{route}}(x) = \min_{i \in S_k, j \notin S_k} \frac{g_i(x) - g_j(x)}{\sum_m |x_m|(c_{im} + c_{jm})}$ certifying `0` expert swaps under quantized router perturbation $|\delta W_{g,em}| \le c_{em}$.
     - Prove exact discontinuous output-jump decomposition across a single top-$k$ boundary crossing ($i \leftrightarrow j$): even as $\delta g \to 0^+$, the output jump is bounded below by the finite expert disagreement $p_{(k)} \|E_i(x) - E_j(x)\|_2$ (showing why continuous smooth-MSE router approximations miss catastrophic discrete swaps!).

2. **Exact Router-vs-Expert Bit-Budget Crossover (`b_R` vs `b_E`) + Honest Counterexamples:**
   - Under a fixed total byte budget across router matrix $W_g$ ($E \times d$, width $b_R$) and expert weights $W_1, \dots, W_E$ ($E \times d_{\mathrm{ff}} \times d$, width $b_E$):
     - Derive exact-$\mathbb{Q}$ conditions where allocating extra precision to the tiny router ($b_R > b_E$, e.g., `FP8`/`INT8` router + `INT2`/`INT3` experts) strictly beats uniform quantization $(b, b)$ by preventing discrete routing flips!
     - **Honest Counterexample Theorem (Refuting Blanket "Always Keep Router High-Precision"):** Construct explicit minimal exact-$\mathbb{Q}$ MoE instances where either (a) router margins exceed quantization box radius (`0` flips even at `INT2` router) OR (b) experts are strongly aligned/redundant while expert output norms are huge, so spending bits on experts (`b_E > b_R`) strictly beats spending bits on the router!

3. **Capacity-Factor Token-Buffer Overflow Cascade & Exact Min-Cost / Integer DP Assignment:**
   - Under finite per-expert token capacity $C = \lceil \alpha B k / E \rceil$ (standard MoE capacity factor $\alpha$):
     - Prove exact conditions under which a tiny router perturbation induces a **cascading capacity overflow** (dropping unperturbed tokens whose margin was large because newly flipped tokens fill the expert's buffer first!).
     - Compare naive greedy FIFO / nearest capacity truncation vs exact min-cost / integer-flow / exact DP capacity-constrained routing across heterogeneous token-importance batches (exact `0` overflow violation & minimal routing-regret certificates).

4. **Multi-Seed CPU Ablations + Matched Nulls (`>= 24` Seeds, `< 150 MiB` RAM):**
   - Compare unrotated uniform, per-row scaling, randomized `FWHT`, and eigenbasis/PCA rotation on router weights $W_g$ across `INT2`/`INT3`/`INT4`/`FP4 E2M1` with matched randomized-expert & isotropic-input nulls. Measure exact top-$k$ swap rate, capacity-drop rate, and end-to-end MoE output MSE, reporting honest failure modes (e.g., stale PCA under distribution shift).

5. **Mandatory Recursive "Why?" Peeling to Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* layer by layer to mathematical/information-theoretic bedrock (tropical codimension-1 piecewise-linear discontinuities, finite-buffer combinatorial pigeonhole bottlenecks, and parameter-count asymmetry $O(Ed)$ vs $O(E d d_{\mathrm{ff}})$), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/f0`)
1. Inspect `Foundation-0/f0` structure and create a clean disjoint subdirectory (matching PRs `#96..#103`) on branch `feat/moe-router-quant-caustics`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), standalone exact-$\mathbb{Q}$ + multi-seed ablation verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/f0` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/f0-moe-router-caustics` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml14_moe_router_caustics_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact theorems, counterexample numbers (`b_E > b_R` win), capacity-cascade & exact-assignment numbers, 24-seed `FWHT`/PCA/raw router ablation summary
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
