## What each model sees

Each site reads a vector and predicts two numbers. Each model reuses the same attention layer six times during training. We then run the same learned weights for up to 48 steps without retraining. The first task asks how a signal spreads across an undirected graph. The second asks which way it moves round a cycle.

[SimplexCurl in Lean 4](https://github.com/Foundation-0/quotient-lp-bounds/pull/21) explains how to detect circulation by comparing the two ways around a triangle. [HodgeParseval in Lean 4](https://github.com/Foundation-0/math0/pull/321) gives the sharp step condition for a class of linear maps. The [derivation and counterexamples](HODGE_ATTENTION_THEORY_AND_WHY_PEEL.md) explain where that condition applies.

All six models use the update $X + h[-m(X-X_{in})+\Delta]$ with $h=0.4$, $m=0.30$. LayerNorm rescales the features at each site. The first MHA control already includes damping and LayerNorm on the queries and keys.


* `std_mha` computes queries and keys from LayerNorm of the current state plus the input. Values come from the current state. Each head normalizes its own scores.

* `std_mha_prenorm` uses LayerNorm of the current state for queries, keys and values. This also changes the input to the query and key projections, so the comparison cannot isolate value normalization.

* `kf_rev_attn` combines positive symmetric tables before dividing each row by its sum. The resulting average obeys detailed balance. Each pair exchanges equal weight after scaling by its row totals.

* Hodge-Split Attention (HSA) uses two heads for that average and two for directed motion. `hsa_ungated` leaves the motion unrestricted. `hsa_conservative` and `hsa_gated` cap it using the sufficient and sharp bounds respectively.

For a **frozen linear operator** the sharp condition for the whole class is $h(m^2+m\rho+\beta^2)\le 2m$. Here $\rho=1.4$ bounds diffusion and $\beta$ bounds rotation. Both gates use 90% of their squared budgets. We estimate norms from above by matrix powers. The learned scores and row weights change on each loop. The theorem does not certify the full network.

### Design and decision rules

For each of seeds 0 through 4 we use the same datasets, initial parameter tensors and batch order across arms. Each run trains on 1,024 examples for 75 epochs with 64 examples per batch. AdamW starts at 0.004 with cosine decay to 0.0004, weight decay 0.0001 and gradient clipping at 2. Each evaluation uses 256 new examples. There is no checkpoint selection.


* A uses 12 sites and solves $(\lambda I+I-D_W^{-1}W)u=\lambda s$ with $\lambda=0.22$. The shift lowers it to 0.08 and raises the maximum hub weight from 3 to 9. The input includes a whole adjacency row, so changing the number of sites would change the encoder.

* B uses nine sites in one or more cycles, fresh orthogonal IDs and a successor ID at each site. The target is $0.25(I-0.75U)^{-1}s$, where $U$ reads the successor. A direction hit means the predecessor of the positive anchor impulse gets a larger prediction than its successor. Ties miss.

* B also places a second impulse halfway around the anchor cycle. This can leak direction on odd cycles. The shift uses one 18-site cycle, projects IDs down to nine coordinates and places the second impulse independently. It changes several factors together. A symmetric score alone does not guarantee blindness. The rule must also respect reflection.

The strict test requires lower T48 mean squared error (MSE) than **both** MHA controls on every seed. A also requires T48/T6 MSE below 2 for sharp HSA and a KF cycle gap below 0.000001. The gap averages the largest three-edge product difference over the first 16 examples. It describes the spatial average only.

B also requires KF accuracy within 12 percentage points of 50% at T24, a sharp HSA lead over KF above 20 points at T24 and higher T48 accuracy than both MHA controls. We report the original checks on means separately. The shifted tests and comparisons with the other HSA variants are descriptive.

