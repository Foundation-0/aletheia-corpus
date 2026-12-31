The original linear probe answered more questions than either new residual attention model on both tests. We froze the encoder and span extractor, then tested the same 32-slot ledger on two sets of sentence forms at 4K, 8K and 16K tokens. We had seen results on the first set before designing this comparison. The second used fresh wording, names and filler. We locked every threshold on validation before scoring either set.

| Correct answers out of 216 | Earlier forms | Fresh forms |
| --- | ---: | ---: |
| Linear probe | 157 | 121 |
| Same weights, thresholds centered on the validation optimum | 147 | 112 |
| Single-layer bottleneck transformer | 59 | 54 |
| Residual attention without ledger input | 146 | 116 |
| Residual attention with ledger input | 146 | 115 |
| Same with an object check before deletion | 146 | 115 |
| Annotated actions with predicted operands | 216 | 209 |

The residual head kept the full-width probe and added attention over the words in each clause. Its extra output started at zero. Both the probe and the residual head got every validation label right on all three seeds. Centering the thresholds reduced the probe’s false writes on fresh forms from 46 to 28 out of 1,728, but cost nine correct answers.

With R standing for mentor, friend or partner, the bottleneck wrote all 72 negations of the form “X's current R is not Y.” The ledger-aware residual head rejected all 72. Yet it wrote 28 of 72 instances of “Someone else, not Y, is the R of X.” All 28 had the correct operands.

Abstention cost more answers. On the fresh set, it accounted for 85 of the residual head's 101 misses. A later overwrite accounted for 10, a wrong link for five and a query error for one. The object check never encountered a proposed deletion with a conflicting live object.

No learned head met the per-seed requirements on both sets. We stopped at 16K.
