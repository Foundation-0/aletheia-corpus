# Gemma 4 E4B IT scale and centroid experiment

**Keep v1 (B3).** This experiment tested whether a second fit of Gemma 4 E4B IT's quantisation scales, lookup tables and final norm could bring its predictions closer to the BF16 teacher. A is the original packed model. B3 is the deployed fit. Lower forward KL means closer agreement.

The frozen choice was J_local_80 with the final norm refit (+R). It lowered perplexity on all four tests and reduced pooled KL from 0.0471520554 to 0.0470363267. It lost on hyper KL and ARC-C KL. It won 53/56 windows against A and 22/56 against B3. The [protocol](PROTOCOL.md) requires 54 and 48 respectively.

The reflection about B3 won two windows. The reflection about A won none. On ARC-C the norm refit retained 92.9986% of its parent's KL improvement from A, below the 99% minimum. The audit calls this outcome `KEEP_B3`. No v2 release was staged.

## Verify the record

Run `sha256sum -c SHA256SUMS` from this directory. Check the pre-test decision separately with `sha256sum -c results/freeze.sha256`. The first list covers the completed experiment. The second binds the protocol, code, calibration receipts and chosen model before test access. Neither digest supplies an independent timestamp.

The [selection](results/selection.json) lists the nine scale fits, five table experiments and final norm variant. Suffixes 80, 90 and 100 give step percentages. J uses the parent inputs throughout. GS updates one layer at a time. The dc suffix means that the teacher supplies both the inputs and outputs for the target side of the regression.

- [Decision](results/decision.json) lists gate outcomes, window wins, prediction tests and pooled layer traces.

- [Curves](results/curves.json) contains split-specific local errors, accumulated drift and Pearson kurtosis. The individual curve receipts retain projection errors and raw moments.

- [Verification](results/verification.json) records control comparisons, cold logit hashes and device cleanup. The four numbered test receipts hold 5, 5, 5 and 4 arms in frozen order.

- [Diagnostics](results/diagnostics.json) compares local error and drift with B3 and relates tail measurements to the change in lookup values.

- [Inputs](results/inputs.json) pins model digests and the 343 projection names. [Overlap](results/overlap.json) covers all training, tuning and selection windows against each test source.

## Reproduce offline

Use a fresh directory with the Python and shell sources and PROTOCOL.md. Set `PRIOR` to the baseline experiment directory containing its results subdirectory. Set `CODE_TRAIN` to the directory of training parquet files indexed by the prior overlap receipt. The run also needs the locally staged A and B3 releases, the cached Google checkpoint, WikiText, GSM8K and ARC Challenge.

The code resolves these inputs relative to the account's home directory. The GPU environment and resource guard must be installed as specified in guard.sh.

Run `bash run.sh`. The driver refuses an existing freeze or scratch directory. It reconstructs only training rows before selection. After the freeze it rebuilds the evaluation data and checks the entire token payload against its prior digest. Use `checks.py` for CPU tests and `audit.py` to recompute the decision from receipts. Use the same isolated Python interpreter as the driver.

Temporary model states and the candidate stay in the external cache. After reviewing the results run `cleanup.py` with that interpreter to remove generated scratch files. No release upload occurs.

The fixed loader embeds Gaussian levels in its short decode kernel. For fitted levels, binding.py selects the existing dense expansion path on short inputs. This can affect latency. The experiment makes no throughput or energy claim.
