Build and ship our **58th Pure-`Init` Lean 4 PR** on **`Moissanite-Labs/siliquant`** (`studies/moe-router-flip-asymmetry`), formalizing the clean-room exact-$\mathbb{Q}$ MoE Router-Flip Asymmetric Quantization Reversal theorem (motivated by public `arXiv:2611.04376` MoEResQ and directly guiding symmetric 2-limb NVFP4/FP4 MoE RL; 100% clean-room independent code and proofs — zero external code copied).

## Reference Verified Exact-Q Certificate (READ ONLY, our own clean-room prior output)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal683_moe_router_flip/verify_moe_router_flip.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal683_moe_router_flip/MOE_ROUTER_FLIP_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal683_moe_router_flip/MOE_ROUTER_FLIP_SUMMARY.md`

## Hard Hygiene & Quality Rules
- Clone `https://github.com/Moissanite-Labs/siliquant.git` (HTTPS ONLY, NEVER SSH or `/tmp`) into `$HOME/.cache/aletheia-work/siliquant_moe_router_flip`.
- Inspect existing `studies/` directories and `.github/workflows/` in `Moissanite-Labs/siliquant` first so your new study matches the repo's exact layout, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, and CI checks 100%!
- **Pure-`Init` Lean 4 ONLY** (NO Mathlib, NO `Std`, NO `sorry`, NO `axiom`, NO custom axioms, ZERO compiler warnings). Every single theorem MUST depend on `[]` axioms (verified by `#print axioms` on ALL exported theorems AND `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` exiting `0`; NEVER pass `-j 1` on `v4.36.0`!).
- **Substantive, non-vacuous mathematical theorems (aim for >= 50–70 Pure-`Init` theorems):**
  1. **Exact Symmetric vs Asymmetric Quantization Gap Laws (`QuantGap.lean`):**
     - For ANY quantizers $Q_1, Q_2 : \mathbb{Q}^d \to \mathbb{Q}^d$ with errors $e_1 = Q_1(x) - x$, $e_2 = Q_2(x) - x$:
       - Symmetric regimes (`Q_1` vs `Q_1`, `Q_2` vs `Q_2`) have EXACT ZERO rollout-train mismatch ($Q_1(x) - Q_1(x) = 0$, $Q_2(x) - Q_2(x) = 0$).
       - Asymmetric regime (`Q_2` vs `Q_1`): exact reverse-triangle lower bound $|Q_2(x)_i - Q_1(x)_i| = |e_2(x)_i - e_1(x)_i| \ge |e_1(x)_i| - |e_2(x)_i|$ (proved universally over exact `Int`/`Rat`!).
       - Exact 2-limb residual decomposition identity: $Q_2(x) = Q_1(x) + Q_r(x - Q_1(x)) \implies Q_2(x) - Q_1(x) = Q_r(-e_1(x))$ and $x - Q_2(x) = (x - Q_1(x)) - Q_r(x - Q_1(x))$.
  2. **Exact Top-$k$ Router-Margin Preservation & Cliff Flip Theorems (`RouterCliff.lean`):**
     - For ANY logit vector $z, z' : \mathrm{Fin}\, E \to \mathbb{Q}$ and pair of indices $a, b$ with $z_a - z_b = \Delta > 0$:
       - **Preservation Theorem:** if $|z'_a - z_a| < \Delta / 2$ and $|z'_b - z_b| < \Delta / 2$, then $z'_a > z'_b$ strictly (so if $\|z' - z\|_\infty < \Delta_{\text{margin}}/2$, EVERY pairwise ordering across the top-$k$ boundary is preserved with ZERO router flips!).
       - **Exact Flip Theorem:** if $(z'_b - z_b) - (z'_a - z_a) > z_a - z_b$, then $z'_b > z'_a$ strictly (the discrete argmax/top-$k$ winner flips!).
       - **Linear Router Perturbation Bound:** for linear router $z_a = \langle w_a, h \rangle$, $z'_a - z_a = \langle w_a, h' - h \rangle$, so symmetric quantization ($h' = h$) guarantees $z'_a = z_a$ and ZERO router flips at EVERY layer, whereas asymmetric quantization ($h' - h = e_2 - e_1$) flips the boundary whenever $\langle w_b - w_a, e_2 - e_1 \rangle > \langle w_a - w_b, h \rangle$.
       - **Non-Lipschitz Output Jump Theorem:** when the router switches from expert $a$ to expert $b$, the MoE output gap satisfies $\|E_b(h') - E_a(h)\| \ge \|E_b(h) - E_a(h)\| - \|E_b(h') - E_b(h)\|$, remaining $\Omega(1)$ even as $e_2 \to 0$!
  3. **Exact Constructive Reversal & Depth-Cascade Certificate (`ReversalCert.lean`):**
     - Certify in Pure-`Init` Lean 4 an exact rational MoE witness where:
       - Symmetric 1-limb (`Q_1` vs `Q_1`): rollout-train mismatch $= 0$, router match $= 100\%$;
       - Asymmetric (`Q_2` vs `Q_1`): router flips (`top-1` mismatch!), rollout-train L1 divergence strictly exceeds BOTH symmetric regimes;
       - Symmetric 2-limb (`Q_2` vs `Q_2`): rollout-train mismatch $= 0$, router match $= 100\%$, AND true-vs-quantized error is strictly smaller than symmetric 1-limb!
- Include clean-room Python verifier `verify_moe_router_flip.py` (copied/cleaned from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal683_moe_router_flip/verify_moe_router_flip.py`, 0 bare `assert`s, stdlib `int`/`fractions.Fraction` only, 0 floats, 0 internal IDs/host paths), `MOE_ROUTER_FLIP_CERT.json`, `SHA256SUMS`, and concise `README.md` (direct technical prose, author **Ahraz Arifuddin**, citing public `arXiv:2611.04376` cleanly, ZERO internal IDs / AI names / host paths / `Co-Authored-By` trailers).
- Run `3x` Python `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity, `sha256sum -c SHA256SUMS`, `flock /tmp/lean_build.lock lake build`, `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>`, and `"$HOME/.local/bin/aletheia" audit-check studies/moe-router-flip-asymmetry` (`PASS`).
- Ensure `git status` is clean of `.lake/`, `*.olean`, `__pycache__`, temp files.
- Set `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`, commit on branch `studies/moe-router-flip-asymmetry`, push (`git push -u origin studies/moe-router-flip-asymmetry`), and open the PR via `gh pr create --title "..." --body-file - <<'EOF'`.
- Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_moe_router_flip_pr_receipt.txt` with exact lines:
  `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
