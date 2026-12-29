# Dory second pass protocol

The BF16 teacher is nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16 at d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be. A and v1 are the original and Deconv packed snapshots. Use the v1 reader on both with 8,192 output rows per tile. Check hashes before fitting and the original balanced validation KL before the second pass. Reserve test parity for the first comparison after freezing.

## Data

Use the training offsets and int64 token hashes in pins.json. Each window starts with token 1 and predicts 256 targets. The original mixed fit used 64 windows in eight blocks. It had 32 selection windows and no independent hyper split. Use its first 48 mixed rows for scale fitting.

Preserve all 64 for the original eight-fold norm fit and all 32 reserved rows for selection. The eight hyper rows alternate four unused prose rows from the prose fit with four unused code rows from the corpus. They are separate from the released mixed fit, though earlier exploratory fits used them. Six selection prose windows follow training windows.

Keep test files closed until results/freeze.sha256 binds the protocol, input pins, fit code, selection, arm hashes and results.

Check both scored slices and full sources for any shared token 8-gram or decoded span of 64 characters. WikiText-2 raw test starts at token 180224. GSM8K main test and ARC-Challenge test start at zero. Each uses eight windows. The original model selection already assessed the controls on these tests.

## Scale and norm updates

Fit the 202 LUT4 and 29 INT8 mixer projections. The model has 23 Gated DeltaProduct linear attention layers, six full attention layers and 23 squared ReLU MLPs. It has no Mamba layer. The configuration stores 202 distinct 16-entry tables and authenticates them with a digest. There is no shared table for a global overwrite.

Use each actual student projection input x, including all four visits to the middle 24 layers. The sole local target is the original BF16 weight applied to x. For each output row form the vector z of group contributions from the decoded BF16 weight and residual e = target minus sum(z). Minimise squared error of e against z times relative scale changes d.

Penalise the squared mean of d by alpha times tau and the mean squared deviation by eta times tau. Tau is the sum of the Gram entries with a positive floor.

Use four held folds of 12 windows. Include no change and two scalar fits with alpha 0.05 or 1. Cross those penalties and a fixed zero mean with eta 0.25, 2, 16 for narrow inputs or 1, 8, 64 for at least 160 groups.

Sum held error over projections sharing the same input. Take the first minimum and refit on all rows. Clip d at 25%, multiply by gamma and apply to v1 scales. Round on the mirrorable FP16 grid within 25% of A.

Jacobi uses v1 throughout. M2, J85 and J90 use gamma 1, 0.85 and 0.90. G90 and G100 start at v1, probe the entire layer and commit before replay. As in the original mixed fit, seed four recurrent entries from the incoming prefix. Propagate commits within each visit and rerun the entire updated loop before the tail. Across visits the entries stay fixed during the sweep. No extra state enters inference.

## Choice

Choose M2_damp between J85 and J90 and GS_S1 between G90 and G100 by lower hyper KL. Only these two winners and M2 enter scale selection. Rank by balanced selection KL plus 0.05 times reference negative log likelihood (NLL). Prefer candidates with selection perplexity no higher than v1 when available. Break ties in the order M2, damped, sequential.

Fit the selected parent's final BF16 norm on the mixed set with the original scalar plus diagonal rule. Select the diagonal proposal by eight-fold KL plus 0.05 NLL. Refit on all blocks. Let +R replace the parent only if it improves the selection objective and does not increase selection perplexity. Freeze one BEST. Never substitute on test. Report both damping alternatives as diagnostics.

## Evaluation

Reflect each full state about A including the norm. Round 2A minus the fitted value once to its storage type. Report nonrepresentable offsets for the original v1 and BF16 folds. R divides the reflected KL increase from A by the absolute fitted change. Report strict window wins, full vocabulary forward KL, observed perplexity, top choice agreement and greedy matches to BF16 on both question sets.

Compute layer output relative RMS error to BF16 at every visit. Compare local projection errors on common v1 inputs separately from accumulated drift.

Require at least two additional points of A's KL reduction on Wiki and positive gains elsewhere. Interpret a strong majority as at least six of eight wins per split against each control. Require zero wins against A for every null, lower perplexity than A on each split and no significant increase from v1 by a one-sided paired exact sign-flip test on window NLL at 0.05.

Eight windows give limited power. Check the prediction separately for lower hyper KL and an R drop of at least one on at least two tests.

Verify all packed bytes and the original shard length. Compare cold logit hashes and KL. Alternate three pairs in AB, BA, AB order. Time 64 cached greedy steps after eight warmups with CUDA events. Require at least 95% median paired throughput retention and identical peak allocation.

Integrate NVML board power over each timed interval. Thermal state, ambient temperature, fans and dynamic power limits can change the readings. CPU, RAM and screen power are excluded.
