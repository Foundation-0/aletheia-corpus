# SOP-25 x SOP-27 Why-Peel: Tidepool v2.5

Decision: NEXT_STRUCTURAL_PEEL, with evidence-quality repair first.

1. Why no 220-second promotion? The exploratory v2.5 mixture BPB 3.5561 is above AR 2.5600 and the comparison is not controlled.
2. Why is it not controlled? The 30-second jobs ran separately, not interleaved, and receipt binary hashes differ.
3. Why not assign the gap to a particular component? The component removals are separate runs with varying update counts; only two removals completed and there is no factorial interaction estimate.
4. Why examine Engram first? Its removal is associated with +1.1091 BPB in these receipts, much larger than the -0.0033 TwinHead removal difference, but timing and binary confound that association.
5. Why not claim retention degradation? The 0.381105 and 0.241090 figures use different estimators and model states. Matching the projection, samples and trained checkpoints is necessary.

| Sieve | Result | Decision |
|---|---|---|
| T1 validity | Self-test 234/234; receipt hashes differ | Freeze and verify one executable |
| T2 causal isolation | No interleaving or full factorial; two 30s removals | Implement timed interleaving and short factorial arms |
| T3 practical value | Quality gap +0.9961 BPB; 1.139x observed speed | Replicate paired across seeds before promotion |
| T4 transfer and cost | W4 parity reported, complete gate and retention comparisons incomplete | Audit full model serialization and compare matched retention before 220s |

Falsifier: a matched, interleaved pilot that closes the AR BPB gap and meets all prespecified gate thresholds would overturn this peel. Run one-factor and interaction contrasts only on a common binary, seed, corpus and timing protocol.
