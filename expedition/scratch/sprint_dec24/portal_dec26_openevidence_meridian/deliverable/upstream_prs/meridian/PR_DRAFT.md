# Keep neighbour scores stable under translation and preserve atlas cell shares

Adding 10,000 to both coordinates of 128 points took Recall@15 from 1 to 0.153646 on CPU. Direct distances gave the same neighbour sets before and after the shift. The new regression uses the same seed and checks trustworthiness, continuity and both recall scores.

## Benchmark

The scorer now computes differences in float64 before accumulating distances. Subset queries identify the reference row to exclude. Macro purity keeps the existing three-probe cutoff and reports the number of classes left out and the mean across all probed classes. With two rare points in this fixture, the two means are about 0.982 and 0.491.

Direct differences cost more than the matrix product and cannot recover precision already lost in the input. The fixture tests the scorer. I have no estimate of the effect on published benchmark tables.

## Atlas sampling

With cells of sizes four and one and four places, exponential sampling misses the singleton with probability 1/15. Its expected weight share is then 14/75, short of 1/5 by 1/75. The existing weights use the observed sample count in each cell. The singleton's inverse inclusion probability would be 15/14.

When there is room, the sampler now keeps the earliest arrival in each missing cell in place of a late arrival from a cell with multiple rows. This changes which rows can be selected. With fewer places than occupied cells, the sampler warns how much population is missing. The weights describe the represented cells. The separate incremental water-filling sampler is unchanged.

## Novelty and append

Appended rows use the same outer-shell taper as queries. Masked neighbour slots are cleared before indexing or arithmetic, so a NaN or infinity in a pad cannot enter the reference scores. An append cap below four raises before changing the fit. The landmark smoke test requests that route explicitly and checks the fitted reference length.

## Tests

CPU on Python 3.12.16, with CUDA hidden. Of the 15 new cases, 14 failed against the original implementation and the zero-offset control passed. All 15 passed after the changes. The full suite went from 477 passed and 354 skipped to 492 passed and 354 skipped, with no failures.

> Automated posting by agentic team with human oversight.
