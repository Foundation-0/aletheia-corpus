Fast clean-room exact-Q mathematical verification of the **MoE Router-Flip Asymmetric Quantization Reversal Operator** (motivated by public `arXiv:2611.04376` MoEResQ — 100% clean-room exact `int`/`Fraction` derivation, zero floats, zero bare `assert`s, zero external code). MUST finish in < 120s.

Write `./verify_moe_router_flip.py` using ONLY Python stdlib `int`/`fractions.Fraction` (deterministic JSON `./MOE_ROUTER_FLIP_CERT.json`), verifying these 5 exact theorems:
1. **Exact 2-Limb Residual Quantization Identity (`Q_2(x) = Q_1(x) + Q_1(x - Q_1(x))`):**
   Over an exact uniform/dyadic rational grid of step $\Delta = 1/q$ (e.g., $\Delta_1 = 1/4$, $\Delta_2 = 1/16$ or scale-shifted grid $Q_1(x)$ + residual $Q_r(x - Q_1(x))$ with $q_r = 4$), verify for all rational test vectors $x \in \mathbb{Q}^d$:
   - Single-limb error $|e_1(x)| = |Q_1(x) - x| \le \Delta_1 / 2$.
   - Two-limb residual error $|e_2(x)| = |Q_2(x) - x| \le \Delta_2 / 2 \ll \Delta_1 / 2$.
   - **Exact Asymmetric Gap Lower Bound:** $\|Q_2(x) - Q_1(x)\|_\infty = \|e_2(x) - e_1(x)\|_\infty \ge \|e_1(x)\|_\infty - \|e_2(x)\|_\infty$ (strictly positive whenever $|e_1| > |e_2|$), whereas BOTH symmetric regimes (`Q_1` vs `Q_1` AND `Q_2` vs `Q_2`) have EXACT ZERO rollout-train input mismatch: $Q_1(x) - Q_1(x) = 0$ and $Q_2(x) - Q_2(x) = 0$!
2. **Exact Top-$k$ Router-Margin Cliff Condition (`top_k_preservation_iff_margin_gt_gap`):**
   For a linear router $z = W_r h \in \mathbb{Q}^E$ ($E$ experts, top-$k$ selection, sorted gap $\Delta_{\text{margin}}(z) = z_{(k)} - z_{(k+1)} > 0$):
   - Prove/verify the exact sufficient preservation bound: if $\|z' - z\|_\infty < \Delta_{\text{margin}}(z) / 2$, then $\mathrm{TopK}(z') = \mathrm{TopK}(z)$ identically (0 router flips!).
   - Prove/verify the exact flip witness: whenever $z_a - z_b = \Delta_{\text{margin}} > 0$ ($a \in \mathrm{TopK}(z), b \notin \mathrm{TopK}(z)$) and $(z'_b - z_b) - (z'_a - z_a) > \Delta_{\text{margin}}$, the discrete top-$k$ expert set FLIPS (`a` evicted, `b` promoted), producing an $O(1)$ output discontinuity $\|y_{\text{roll}} - y_{\text{train}}\| \ge \|E_b(h) - E_a(h)\| - O(\varepsilon)$ even as $\|Q_2(h) - h\| \to 0$!
3. **Constructive Reversal Family (`asymmetric_strictly_worse_than_unrecovered`):**
   Construct an explicit exact-$\mathbb{Q}$ 2-layer / $L$-layer MoE (`E = 4`, `k = 1` or `k = 2`, `d = 4`, exact rational weights `W_r, E_1..E_4`) and test input ensemble ($100$ exact rational inputs) where:
   - True BF16/exact trajectory $y^*$ vs:
     - (A) Symmetric unrecovered 1-limb (`Q_1` rollout, `Q_1` train): exact rollout-train router match $= 100\%$, importance-ratio / policy divergence $= 0$!
     - (B) Asymmetric RolloutResQ (`Q_2` rollout, `Q_1` train): rollout-train router match DROPS sharply (e.g. `< 65%` across $L = 6$ layers!), and off-policy MoE output divergence $\|y_{\text{roll}} - y_{\text{train}}\|_1$ explodes FAR ABOVE both (A) and (C), causing GRPO importance ratio / advantage sign flips!
     - (C) Symmetric MoEResQ (`Q_2` rollout, `Q_2` train): exact rollout-train router match $= 100\%$, policy divergence $= 0$, AND true-vs-quantized error drops by $> 3\times$ vs (A)!
4. **Exact Depth-Amplification Bound (Cascade Across $L$ MoE Layers):**
   Verify across $L = 1..8$ MoE layers that a single layer-$\ell$ router flip injects an $O(1)$ perturbation $\delta h_\ell$ that stays amplified across layers $\ell+1..L$, driving multi-layer cumulative `top_k_match_frac` monotonically down with depth!
5. Run 3x `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity checks on `./verify_moe_router_flip.py`, write `./MOE_ROUTER_FLIP_CERT.json`, `./MOE_ROUTER_FLIP_SUMMARY.md` (<= 25 lines), and `./portal683_moe_router_flip_receipt.txt` (<= 20 lines with `CHECKS_PASSED`, `CERT_SHA256`, `SYM_Q1_MATCH`, `ASYM_Q2Q1_MATCH`, `SYM_Q2_MATCH`, `REVERSAL_VERIFIED`, `ERROR_RATIO_Q1_VS_Q2`, `LEAN_SEAMS`, `VERDICT=PASS`).
