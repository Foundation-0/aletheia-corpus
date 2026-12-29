# Dory group calibration | NO_RELEASE

Arm 3 cut GSM8K KL by 16.6611% and improved 8/8 windows. GSM8K perplexity rose from 5.130874 to 5.140983. Folding the final norm reduced it to 5.140313, still above the 5.107906 limit. No checkpoint was written.

## Held-out scores

PPL scores the target text. Forward KL compares the teacher distribution with the model in nats. Top-1 is agreement with the teacher in percent. Each split has 2,048 targets.

| Arm | WikiText-2 PPL | KL | Top-1 | GSM8K PPL | KL | Top-1 | ARC KL |
|---|---:|---:|---:|---:|---:|---:|---:|
| A Original | 21.016332896176852 | 0.05194951234891422 | 87.98828125 | 5.130873724161199 | 0.03943084929740266 | 93.359375 | 0.03182207580222108 |
| B Output scalar | 20.933517116050098 | 0.04580576762855014 | 88.28125 | 5.118700833793613 | 0.03560523617523283 | 94.140625 | 0.030279749018487172 |
| 1 All scalar | 21.20501400328092 | 0.06044677578476886 | 86.279296875 | 5.157071779511457 | 0.041938726526004916 | 93.603515625 | 0.04130057288496149 |
| 2 Joint scalar | 21.26509509480377 | 0.06046773187760817 | 86.1328125 | 5.155333177715786 | 0.04127843691566886 | 93.75 | 0.04123598292349997 |
| 3 Group | 20.918113730839437 | 0.0337906034559473 | 89.599609375 | 5.140982532702177 | 0.032861233855228225 | 93.75 | 0.02714237228449448 |
| 4 Group + norm | 20.903821979453664 | 0.03367956467133668 | 89.35546875 | 5.1403128927020925 | 0.03294083556620142 | 93.994140625 | 0.027155351448753896 |
| 5 Shuffled | 21.2133395736795 | 0.07073655007124227 | 85.64453125 | 5.122591297555954 | 0.05694865383880074 | 91.552734375 | 0.04857289915241902 |

The affine control scored 20.966580203785792 and 5.107905820795824 PPL on WikiText-2 and GSM8K. The two baselines and this control reproduced all archived window scores.

| Gate | Result | Evidence |
|---|---|---|
| K-1 | FAIL | GSM8K PPL exceeded the limit. Top-1 agreement rose and the shuffled gains worsened KL on both tests. |
| K-2 | PASS | Arm 3 beat B by 0.002744002 GSM8K KL. The median residual fell 25.1559 percentage points. |
| K-3 | Incomplete | 0 extra bytes. Median speed change -0.0208% against a ±1% limit. RAM reload gave `max_logit_diff = 0.0` on both splits. K-1 blocked disk staging. |
| K-4 | PASS | Seven tests in each of three Python modes. Both prose checks and the file manifest passed. |

## Calibration on 2,048 WikiText-2 train tokens

Dory has 231 mixer projections. The MLP uses squared ReLU between up and down. Linear attention includes z, a and b gates. The joint fit holds four loop entries fixed for one sweep and then reruns the recurrence. Values below are relative root mean squared errors at layer 38.

| Arm | Pass 1 | Pass 2 | Pass 3 | Pass 4 |
|---|---:|---:|---:|---:|
| A | 12.3873% | 24.5831% | 20.5132% | 10.5321% |
| 1 | 13.0744% | 24.2409% | 20.4230% | 11.2934% |
| 2 | 13.5103% | 24.3869% | 20.2819% | 10.8942% |
| 3 | 8.2641% | 15.9573% | 13.9756% | 6.7702% |

On the first teacher input to each layer, the median error left after optimal scalar correction went from 99.2163% to 74.0604% of the original squared error across 159,744 channels. The pooled reduction was 21.2073%.

The group fit reduced local validation error by the percentages below relative to the best scalar grid choice. These are separate local measurements. They cannot assign changes in final KL to each projection.

a 5.777%, b 5.329%, down 1.661%, k 7.251%, o 2.202%, out 0.293%, q 8.115%, up 3.533%, v 8.046%, z 7.164%

## Alternating decode pairs

CUDA events timed 64 greedy tokens per run after eight warmups. NVML measured GPU board power. Each energy row covers 256 timed tokens.

| Arm | Pair 1 tok/s | Pair 2 | Pair 3 | Pair 4 | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 36.738319 | 36.715856 | 36.732312 | 36.742877 | 71.736196 | 1.953010 | 0.512030 | 0.138881 |
| 3 | 36.702442 | 36.718528 | 36.737542 | 36.724891 | 72.190921 | 1.966004 | 0.508646 | 0.139805 |

Both guarded runs ended with zero PyTorch bytes allocated. The GPU reported 2 MiB after each exit. All original model and teacher file hashes matched.

The [reproduction guide](deliverable/README.md) describes the split hashes, fit, null and tests. [Full measurements](deliverable/results/cascade.json) include all windows and power intervals.
