# Calibrating the existing Dory group scales

Can a better match to BF16 increase perplexity? On these GSM8K and ARC-Challenge samples, the BF16 teacher itself assigns less probability to the observed targets than the original packed model does. It also has lower mean entropy. Fitting the teacher distribution and fitting observed text therefore give different rankings.

**NO_RELEASE.** Arm 3 won 24 of 24 KL comparisons and improved top-1 agreement on each split. KL fell 26.64% on GSM8K and 17.61% on ARC-Challenge. WikiText-2 fell 26.50%, short of the required 30%. Its PPL rose from 21.016333 to 21.079920. This ruled out a checkpoint and disk verification. The [audit](results/audit.json) gives the gate outcomes.

## Data and reproducibility

The experiment uses NVIDIA Nemotron Labs Dory 2.0 4B BF16 and Dory-2.0-4B-SphereMap-v4-LUT4. The reference files pin the teacher revision, packed runtime, input hashes, original scores and small fit. The [teacher audit](results/teacher.json) includes signed and absolute perplexity gaps for every historical comparison. Each test uses eight independent contexts of 256 targets. Token 1 precedes the first target.

WikiText-2 raw test starts at token 180224. GSM8K main test joins each question and answer. ARC-Challenge test joins questions and choices. Both start at zero. All three token hashes must match the pinned reference before scoring. The training splits of the two question datasets are never opened. The code uses the pinned offline snapshot files for WikiText and evaluation.

The [sample manifest](results/corpus.json) records 32 nonadjacent windows from across 2,541,807 WikiText-2 raw training tokens and 32 windows from different training shards of the local coding corpus. Each consecutive group of eight contains four of each. We exclude matches of eight tokens or 64 decoded characters against each complete test stream. Shorter strings can recur. No test scores enter the fit.

Coding data come from DSFFGFG456 and contributors, fable-5-coding-and-debugging-traces, revision dd283de3f8b7ab5ecb2f4a26a22717f162d71557, declared [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We select tool output in training rows and retokenise it. The manifest records provenance without redistributing the text. The five language labels are Go, Python, Java, C# and Bash.

## Fitting and controls

A is the original. The 2K baseline repeats the fit on 2,048 adjacent WikiText-2 training tokens at offset 32768. The two larger fits use 16,384 targets. For 48 and 192 groups that gives 341 and 85 tokens per group, up from 43 and 11. The comparison changes sample size, spacing and domain together. It cannot identify their separate effects.

The model visits 52 physical layers 124 times. Each fit expands the actual packed LUT4 or protected int8 weights to BF16. Group contributions are FP32 partial dot products over 64 columns. For each of the 231 mixer projections the solver sums validation error over eight held-out blocks. Each training solve excludes a complete block and all its recurrent visits. The final solve uses all blocks.

The first projections target the teacher on its own conditioned inputs. After folding their scales, it captures the last input and targets the teacher output minus the current student residual stream. It includes the loop gate. The sweep seeds four entries with the original recurrent block after fitting the prefix, advances all four together, then replays the updated block before fitting the suffix.

Arm 1 tests identity, scalar ridge and scalar plus group ridge. The scalar penalties are 0.05, 1 and an optional zero-mean constraint. Group penalties are 0.25, 2 and 16. Arm 2 quadruples each group penalty for down projections, proportional to group count at fixed sample size. Both test scalar-only down projections. Gains clip to [0.75, 1.25]. Tiny scales and updates that would underflow keep their original values.

The lower mean ratio of selected validation error to uncorrected error across projections determines the parent. The residual targets evolve with each cascade. These are local cross-validation scores conditional on earlier fits. They do not estimate the error of an entire cascade refitted eight times.

T and 3 use the existing BF16 parameter `model.norm_f.weight`. T multiplies all channels by one scalar. Arm 3 adds a regularised diagonal correction to the gain, without a bias. Both use one Newton step with step multipliers 0.5, 1 and 1.5. Diagonal curvature uses the softmax Fisher diagonal with ridge 0.002, 0.02 or 0.2. The objective is forward KL plus 0.05 times observed NLL, keeping fidelity primary.

Every block scores proposals from the other seven blocks with the folded BF16 rounding. The lowest mean objective among identity, T and 3 selects the candidate before evaluation. This is a finite search conditional on the fitted cascade. Arm 4 retains the selected norm and shuffles the parent's gain increments within each projection using seed 15005. It checks sorted multisets before FP16 rounding.

## Measurements

The [audit](results/audit.json) contains the scores, gate arithmetic, four-pass errors and greedy comparisons. Forward KL uses the full teacher distribution. Top-1 is agreement with its argmax. Perplexity is the exponential of mean target NLL. Logit RMS and population standard deviation are computed over the vocabulary before averaging over positions. All logs use base e.

Each window row records NLL, KL, agreement fraction, entropy, RMS, standard deviation, the target NLL difference from BF16 minus KL, and the derivative of NLL with respect to a logit multiplier at one. This residual separates the observed target effect from the expected log loss under the teacher. A positive derivative means slight softening lowers NLL locally.

Layer 38 uses the square root of summed squared error divided by summed squared teacher activation, separately for each visit. Greedy comparisons use the first 32 targets in each window plus the initial token, then 16 independent greedy steps with per-loop caches. Exact match counts entire continuations. Agreement counts equal token positions after any divergence. This measures imitation.

Four alternating decode pairs use CUDA events after eight warmup tokens and time 64 tokens each. Each pair uses the same 33-token prompt. The energy calculation integrates timestamped NVML power by trapezoids over each timed interval. Board readings exclude the rest of the laptop and depend on power and thermal limits. The audit repeats the integration from the compressed raw samples.

## Local reproduction

Use the original offline cache, packed model directory, coding shards, GPU virtual environment, NVML module, CUDA compiler and resource guard on this host. No earlier experiment directory is needed. Run in the directory containing this file. The guard controls each GPU process. The default run needs roughly 13 GiB of temporary disk for activations. It never writes a checkpoint.

```bash
sha256sum -c SHA256SUMS
./tests.sh
./run.sh ../repeat
python3 -I -B audit.py ../repeat
```

Run one stage by adding `teacher`, `trace`, `small` or `fit` after the output directory. Run the trace first if its temporary files have been removed. The fit stage checks a safetensors round trip in RAM on all three splits. Only an independently verified staged checkpoint could satisfy the disk requirement.

## Why the earlier controls can win on perplexity

For target y, teacher p and candidate q, the observed excess loss is log p(y) minus log q(y). Its expectation under p is forward KL. Subtract that expectation to isolate the target-dependent term. The following differences use the same 2,048 positions per test. Numbers are in nats except for the last column, which is signed perplexity relative to BF16.

| Sample and earlier fit | KL | Target term | NLL change | PPL gap |
|---|---:|---:|---:|---:|
| GSM8K original | .039431 | -.054766 | -.015335 | -.079290 |
| GSM8K group fit | .032861 | -.046228 | -.013367 | -.069181 |
| GSM8K shuffled | .056949 | -.073899 | -.016951 | -.087572 |
| ARC original | .031822 | -.033926 | -.002104 | -.019680 |
| ARC group fit | .027142 | -.027612 | -.000469 | -.004393 |
| ARC joint scalar fit | .041236 | -.048148 | -.006912 | -.064501 |

The change in the target term outweighs the KL penalty for the shuffled GSM8K control and the scalar ARC control. The teacher also has a positive NLL derivative with respect to logit gain on both samples. This supports a role for sharpness. It does not establish that temperature alone accounts for those controls.

## Calibration decision

All 23 down projections in both arms selected group gains. Against the best scalar or unchanged option per projection, their pooled validation error fell 0.789% in arm 1 and 0.805% in arm 2. Arm 2 won the mean normalised error comparison, 0.937427 against 0.937859. The [selection record](results/selection.json) precedes all new test results.

| Readout on arm 2 | Calibration KL | Calibration NLL | Combined loss |
|---|---:|---:|---:|
| Unchanged | .02151889 | 2.35678578 | .13935818 |
| Scalar | .02141566 | 2.34799733 | .13881552 |
| Scalar and diagonal | .02146312 | 2.34690375 | .13880831 |

Both norm fits chose a multiplier of 0.98400605 before BF16 rounding. The diagonal used a ridge penalty of 0.2. Its NLL gain gave it a narrow lead under the combined loss, while the scalar alone had lower calibration KL. The null preserved the winning norm and the exact multiset of unrounded updates within each projection.


## Generalisation and sharpness

Both larger cascades beat the smaller group fit on GSM8K and ARC KL before any norm change. Arm 1 had the lowest GSM8K KL, 0.028395. Arm 2 had the lowest ARC KL, 0.025786. Both lost some of the smaller fit's WikiText-2 advantage. This supports a calibration tradeoff. The [update statistics](results/diagnostics.json) give RMS gain changes and clipping by group count.

The scalar alone took arm 2 from 5.143234 to 5.094521 GSM8K PPL and from 9.307900 to 9.257922 ARC PPL. Entropy increased on both and KL rose slightly. The diagonal term then moved PPL to 5.093362 and 9.245986. Most of the PPL reduction came from softening. Both final OOD perplexities are farther from the teacher than the original model's.

| Split | BF16 entropy | Original | Arm 2 | Scalar | Arm 3 |
|---|---:|---:|---:|---:|---:|
| WikiText-2 | 2.366406 | 2.387910 | 2.369418 | 2.450369 | 2.460171 |
| GSM8K | 1.170125 | 1.185862 | 1.180504 | 1.218849 | 1.221930 |
| ARC-Challenge | 1.727656 | 1.766760 | 1.746562 | 1.802425 | 1.804266 |

## Verification

The fit process peaked at 6,364.9 MiB allocated by PyTorch and 6,901.2 MiB reported by NVML. The board used 23.8612 Wh over that process, including fitting, scoring, reload and timing. This differs from the timed decode energy. The layout check covers all 1,008 original tensor names and verifies shapes and dtypes of the 232 replacement slots. Only the 231 scale tensors and final norm are eligible to change.

Run `./verify.sh` to rebuild the audit, report, test logs and checksum manifest from the saved measurements. It checks the provisional files before recording the verification outcome and checks the final files again. The pre-run and post-run hashes cover every file in the two model directories. Each completed GPU stage records live bytes after cleanup and the observed MiB after process exit.

## Repeated small fit

The [2K projection results](results/fit_small.json) match the earlier file byte for byte. The audit checks every window of the repeated fit and the original against the reference. The layer 38 calibration column uses the same 64 mixed windows for every arm, including 2K. This explains why those errors differ from measurements taken on the earlier eight training windows.

The reduction in average KL did not extend to every decoding measure. The smaller fit matched 101 of 128 greedy GSM8K tokens and 83 of 128 ARC tokens. Arm 3 matched 77 and 66, respectively. A single early disagreement changes the context for subsequent tokens. These eight-prompt checks measure short continuations and give little evidence about task accuracy.
