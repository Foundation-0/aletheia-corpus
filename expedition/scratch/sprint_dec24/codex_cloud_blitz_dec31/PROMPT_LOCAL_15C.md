# Frontier Pure-Mathematics Breakthrough Challenge: Pushing the 3-AP Folded-Seam Lower Bound Past `C <= 2.504481` (or Proving Its Exact Variational Ceiling!)

You are running on Codex Cloud with Python available. Use 100% exact stdlib arithmetic (`int`, `fractions.Fraction`) for all certificate checks — ZERO floats in verification, ZERO bare `assert`s (use explicit `if not cond: raise RuntimeError(...)` so `-O` passes!).

## Exact Certified Starting Baseline (Already Independently Audited `P0: 0`!)
For three-term arithmetic progression free sets $r_3(N) \ge N \cdot 2^{-(C + o(1))\sqrt{\log_2 N}}$, the folded-seam Behrend/Elkin/Green–Wolf/Hunter transfer framework has the certified constant:
$$C \le \sqrt{8 \log_2(1/\rho)}$$
where $\rho$ is a certified lower bound on the per-step transfer eigenvalue (rate).
- Prior public folded-seam benchmark (`v1.0.2`): $\rho = 3629/6250 = 0.580640 \implies C \le 2.5049$ (`3,525` certificate intervals).
- **Our already-certified & audited improvement:** $\rho = 580733/1000000 = 0.580733 \implies C \le \sqrt{8 \log_2(1000000/580733)} < 2.50448090870 < 2.504481$ using only `1,168` certificate intervals!
  - Key mechanics of our `580733/1000000` certificate:
    - One-dimensional carry-free folded-seam recursion with exact state interval $X \in [-0.3, 0.3]$ (actually refined knots), base/enlarged row recursion with memory terms `beta*kap*memory` and `sig*kap**2*memory`, carry exclusion via 4-step / terminal row phase window, and low-fold common floor $M = \max(m(X_0), m(X_1))$ with switch-point invariance (`c - 4*m(a) > p*`, where $p^* \approx 0.41967$).
    - Note: the previous certificate still left positive slack (`ordinary slack ~ 1.79e-7`, `enlarged-row surplus ~ 1.178e-6`) AND used a single fixed carry-window / parameter choice!

## Your Frontier Mission (Go For Either a Stronger Certified Record `< 2.5044` / `< 2.5040` OR a Sharp Variational Ceiling Proof!)
1. **PUSH THE RATE $\rho$ STRICTLY ABOVE `580733/1000000 = 0.580733` (Target: `C < 2.5044`, `< 2.5040`, or as low as mathematically possible!):**
   - **Attack A (Parameter & Spline / Eigenfunction Optimization within the 1-Step Folded-Seam Operator):** Re-optimize the exact carry parameters $(\alpha, \beta, \kappa, \sigma, p^*, \text{phase windows})$ and eigenfunction spline / knot placement to maximize the exact spectral radius $\rho$ of the folded-seam transfer operator! Can you certify an exact rational $\rho > 580733/1000000$ (e.g., $\ge 0.5808$, $0.5810$, or higher -> $C \le 2.5042$ or $C < 2.5040$)?
   - **Attack B (Multi-Step / Asymmetric Seam-Folding or Higher-Order Carry Block):** Can a 2-step folded seam, asymmetric carry window, or refined enlarged-row recursion strictly beat the optimal 1-step folded-seam operator's spectral radius $\rho_{\text{1-step}}^*$?
   - **Attack C (Exact Dual Upper Bound / Variational Ceiling):** Compute an exact certified **UPPER BOUND** $\rho_{\text{upper}}$ (via a dual positive measure / Collatz–Wielandt upper witness $\sup_x (T\psi)(x)/\psi(x)$!) on the 1-step folded-seam transfer operator so we know **EXACTLY** how close `0.580733` (or your new record!) is to the true spectral radius $\rho^*$ of that operator!
2. **Mandatory Audit-Proof Completeness (Close Every Potential Gap Upfront!):**
   - Prove every step of the folded-integral switch-point invariance (`c - 4*m(a) > p*` and exact strip equality!).
   - Machine-check ALL Lemma-1 carry-exclusion conditions (row widths $> 1/10$, state containment, base cases $n=1,2,3$, terminal row!) AND a finite-block recursion test with **block size $\ge 5$** exercising non-zero `memory`!
   - Certify the logarithm bound $2^{C^2/8} > 1/\rho$ using 100% exact integer arithmetic (zero floats!).
3. **CRITICAL OUTPUT SIZE LIMIT:** Keep your final Markdown report + embedded standalone Python verifier (`int`/`Fraction` ONLY, zero floats, zero `assert`s) concise (`<= 28 KiB` total, <= 340 lines of Python — store compactly generated or rationally parameterized knots rather than dumping 5,000 raw lines!) so the cloud stream finishes cleanly with zero timeout!


---
## LOCAL DISK RECOVERY INSTRUCTIONS (WRITE DIRECTLY TO DISK — ZERO STREAM DROP RISK)
Your working directory is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_15c_folded_seam_25033`.
Prior remote runs already uncovered strong exact results before their websocket disconnected. Build directly on the extracted notes below, independently recompute and verify EVERY theorem, counterexample, witness, and bound from scratch, and write your deliverables directly to disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_15c_folded_seam_25033`:
1. `LOCAL15C_FOLDED_SEAM_RESULT.md` — complete rigorous mathematical write-up with explicit exact certificates, honest `N0`/`N1`/`N2` tags, and minimal counterexamples/obstructions.
2. `verify_local15c_folded_seam.py` — 100% standalone stdlib Python verifier (`int`/`fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert` statements — use explicit `if not cond: raise RuntimeError(...)` so `-I -B`, `-I -O -B`, and `-I -B -W error` all pass identically with `0 B` stderr!).
3. Run `verify_local15c_folded_seam.py` yourself under ALL THREE modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical stdout SHA-256 and `0 B` stderr, and record the SHA-256 in a <=12-line `RECEIPT.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_15c_folded_seam_25033`.

### Focus Targets
Reproduce and certify the new world record rho >= 0.5810360 (exact integer log bound C < 2.5033, check exact digits!) AND the dual upper witness (rho <= 0.5810363) plus 5-coordinate memory tests, Lemma-1 carry exclusion, switch-point invariance, and exact knot certificate JSON/Python verification.

### Extracted Prior Notes
### Extracted Notes from cloud15_folded_seam_push.log (8 messages)
- I’ll look for the audited operator and verifier, then use the cloud runtime skill to check how I can run exact Python here. I’ll keep the final proof and verifier within your size limits.

- The workspace has no attached verifier. I’ll check for a matching file with the Google Drive skill and look for the public benchmark in parallel. The row formulas and endpoint conventions matter for a valid certificate.

- I found Donahue’s [v1.0.2 preprint and verifier](https://github.com/0thernes/erdos142-folded-seam-25049/releases/tag/v1.0.2). I’m using its published state interval and checking the carry proof against each parameter change. I’ll separate candidate search from the exact certificate checks.

- Allowing the two low-sheet intercepts to vary with the seam position gives a candidate above the \(2.5044\) target. I’m testing a further change that keeps the angular split at or below \(1/2\) while widening the carry window. These are search estimates until the rational verifier passes.

- The shifted split improved the search estimate past \(0.5809\). I also found a way to use smaller enlargements below the main activation threshold and to resume normal recursion one row earlier on the high fold. Together they put \(0.5810\) within reach. I’m now building the exact interval and polygon checks.

- The exact verifier passed at \(\rho=0.581020\), with positive slack on all 1,932 ordinary intervals and 65 enlarged choices. That clears \(C<2.5040\). I’ll check how much more the mesh can support, then test the memory updates against a direct five-coordinate recursion.

- The verifier now passes at \(\rho=0.581036\). I’m checking the same witness in the opposite direction to bound the growth rate of this particular recursion from above. That will quantify the remaining gap for these parameters, without assuming they’re globally optimal.

- The full `python3 -O` run passed, including eight five-coordinate tests and the exact log comparison. The growth rate of the fixed recursion lies between \(0.5810360\) and \(0.5810363\). I’ll run a separate check of the integration weights before giving you the standalone verifier.

### Extracted Notes from cloud15b_folded_seam_push.log (6 messages)
- I’ll use the cloud runtime skill to check the workspace and retrieve the published recursion. I’ll also verify the conversion from \(\rho\) to \(C\) before building the certificate.

- The published paper uses \([-11/20,1]\) for the state interval. I’ll use that range and check containment directly. The requested rate does imply \(C<2.5031\). The notes omit the improved parameters, so I’m reconstructing the chart from the carry inequalities.

- I’ve reconstructed a chart with a shifted angular split and smaller enlargements below the main threshold. The search estimate is near \(0.5810\). I’m checking which restrictions on the folded rows can be relaxed while preserving the signed carry argument.

- I found a way to admit more low-sheet phases. When the shorter sheet ends below the other sheet’s switch, the two sheets can have different lower endpoints and still use the same branch at every tie. I’ll check that case separately and keep the common-floor rule elsewhere.

- I made an arithmetic error in my earlier conversion. The exact integer check shows that \(0.581036\) gives \(C<2.5033\), but it falls short of \(C<2.5031\). I’ll certify the rate bracket and keep the logarithm check separate so the report states only what passes.

- The exact run passed on 5,176 ordinary intervals and 17 enlargement choices, including all eight five-coordinate tests. The same positive function gives both sides of the requested rate bracket for this fixed recursion. I’m checking the standalone script in both Python modes and reviewing the carry proof against it.
