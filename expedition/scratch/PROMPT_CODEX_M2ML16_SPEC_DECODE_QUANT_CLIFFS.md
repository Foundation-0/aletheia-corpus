# Task: Exact-Operator Speculative Decoding Quantized-Draft Acceptance Cliffs, Temperature Discontinuity & Verify-Burst KV DP (`Foundation-0/f0`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical & empirical science strike for **`Foundation-0/f0`**.

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0-spec-decode-quant-cliffs`, branch `feat/spec-decode-quant-cliffs`, match the exact canonical directory layout of PRs `#96..#105` (zero overlap!), push & open PR on `Foundation-0/f0`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml10_pd_disagg_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt`

## Scientific Objectives (Exact-Q Theorems, Honest Counterexamples & Multi-Seed CPU Ablations)
Strip speculative decoding with a quantized low-bit draft model (`INT2`/`INT3`/`INT4`/`FP4 E2M1`) verifying against a higher-precision target model to bare exact operators:

1. **Exact-$\mathbb{Q}$ Acceptance Rate $\alpha = 1 - \mathrm{TV}(p, q)$ & Greedy $\tau \to 0^+$ Discontinuity Caustic:**
   - Under exact rejection-sampling speculative verification, single-token acceptance is $\alpha(p, q) = \sum_i \min(p_i, q_i) = 1 - \frac{1}{2}\|p - q\|_1$.
   - For softmax distributions $p_i \propto e^{z_i/\tau}$ and quantized-draft $q_i \propto e^{(z_i + \delta z_i)/\tau}$ with $|\delta z_i| \le \varepsilon$ (exact multiplicative perturbation $q_i = p_i r_i / \langle p, r \rangle$, $r_i \in [e^{-\varepsilon/\tau}, e^{+\varepsilon/\tau}]$):
     - Prove exact sharp rational-exponential Total Variation ceiling $\mathrm{TV}(p, q) \le \frac{R - 1}{R + 1} = \tanh(\varepsilon / \tau)$ (or exact tight ratio $\frac{e^{2\varepsilon/\tau}-1}{e^{2\varepsilon/\tau}+1}$ — verify exact constant `1` vs `2` for centered $|\delta z_i| \le \varepsilon$, giving exact sharp attainment on balanced two-point $p = (1/2, 1/2)$ with opposite perturbations $+\varepsilon, -\varepsilon$!).
     - Prove exact **greedy $\tau \to 0^+$ discontinuity caustic**: in the greedy limit $\tau \to 0^+$, $\alpha(p, q) = 1$ iff the quantized draft preserves $\arg\max(z + \delta z) = \arg\max(z)$ (certified by the exact $\ell_1$-box / tropical logit margin $\Delta_{\mathrm{margin}} = z_{(1)} - z_{(2)}$!) and jumps discontinuously from **`1` to `0`** the instant quantization flips top-1 — proving why greedy speculative decoding has a **zero-measure cliff** where smooth $\tau > 0$ bounds fail!

2. **Exact Speedup Crossover $S(\gamma, \alpha, c) = \frac{1 - \alpha^{\gamma+1}}{(1 - \alpha)(1 + \gamma c)}$ & Lower-Bit Draft Dominance vs Collapse:**
   - Given draft-to-target per-token latency ratio $c(b)$ (smaller for lower-bit `INT2`/`INT3`/`FP4` drafts) and acceptance rate $\alpha(b)$:
     - Prove exact-$\mathbb{Q}$ necessary and sufficient conditions for speculative speedup $S(\gamma, \alpha, c) > 1$ (exact threshold $\alpha > c$ at $\gamma = 1$, exact optimal lookahead $\gamma^*(\alpha, c)$ via discrete marginal gain!).
     - Prove exact-$\mathbb{Q}$ dual crossover witnesses:
       - **Lower-bit wins:** Explicit rational `(alpha, c)` pair where faster low-bit draft (`INT3`/`FP4`) strictly beats slower high-bit draft (`INT8`) at optimal $\gamma^*$.
       - **Lower-bit collapses below `1.0x`:** Explicit rational margin-cliff witness where dropping from `INT4` to `INT2` crosses the logit-margin caustic, collapsing $\alpha$ so $S < 1$ (slower than target-only decoding!).

3. **Verify-Burst Paged-KV Admission & Dynamic Lookahead $\gamma_i$ Exact Integer DP (`M2ML-10` $\times$ Speculative):**
   - When serving $B$ concurrent requests with heterogeneous draft lookaheads $\gamma_i \in \{0, 1, \dots, \gamma_{\max}\}$ under shared verify-buffer KV page capacity $K$ (each request consumes $w_i(\gamma_i)$ verify-burst pages and yields expected accepted tokens $E_i(\gamma_i) = \frac{1 - \alpha_i^{\gamma_i+1}}{1 - \alpha_i}$):
     - Prove exact integer DP allocation of per-request lookaheads $\{\gamma_i\}$ maximizing total expected throughput subject to $\sum_i w_i(\gamma_i) \le K$ (`0` verify-burst KV overflows!), and compare against naive uniform fixed-$\gamma$ and naive fluid/nearest rounding (quantifying exact overflow counts and throughput gains!).

4. **Multi-Seed Out-of-Sample CPU Ablations + Matched Nulls (`>= 24` Seeds, `< 150 MiB` RAM):**
   - Across `>= 24` deterministic seeds, compare raw uniform, per-row scaling, `FWHT`, and `PCA` on quantized draft LM-head logits (`INT2`/`INT3`/`INT4`/`FP4 E2M1`) across temperatures $\tau \in \{0^+, 0.25, 0.7, 1.0\}$ and matched shuffled/isotropic nulls. Report exact acceptance rate $\alpha$, greedy flip rate, optimal speedup $S(\gamma^*)$, and honest regimes where speculative decoding loses (`S < 1`) or where per-row beats `FWHT`!

5. **Mandatory Recursive "Why?" Peeling to Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* down to mathematical/information-theoretic bedrock (exact coupling identity $1 - \mathrm{TV}(p, q)$ of maximal coupling / rejection sampling, temperature-driven phase transition from smooth exponential family to piecewise-constant tropical argmax, and burst-capacity combinatorial bottleneck), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/f0`)
1. Inspect `Foundation-0/f0` structure and create a clean disjoint subdirectory (matching PRs `#96..#105`) on branch `feat/spec-decode-quant-cliffs`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), exact-$\mathbb{Q}$ + multi-seed ablation verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/f0` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/f0-spec-decode-quant-cliffs` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml16_spec_decode_quant_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact TV bound & attainment witness, greedy $\tau \to 0^+$ cliff, dual lower-bit speedup/collapse witnesses, verify-burst DP overflow counts, and 24-seed draft-quantization summary
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
