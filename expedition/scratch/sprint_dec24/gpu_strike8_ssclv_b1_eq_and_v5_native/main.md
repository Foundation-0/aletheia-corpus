## Greedy decoding

**Gate 1 FAIL.** The repaired verifier matched all 384 greedy tokens at every draft depth and block width, including each of three repeats. The bytes of the final convolution buffers, recurrent matrices and attention caches matched in all 72 prompt runs.

The fastest setting drafted three tokens at depth two. It generated 17.412 tok/s at 0.22058 tok/J against 19.454 tok/s at 0.24478 tok/J for fixed four. It reached 0.8950 times the speed and 0.9011 times the efficiency. The required ratios were 1.12 and 1.10.

The fastest cycle spent 123.08 ms drafting and 54.65 ms verifying. Saving the prefix, restoring the missing passes and committing the answer together took 1.88 ms. The decoder committed 3.124 tokens per cycle. It needed about 3.91 at that cost to reach the speed target, before the short remainder.

At depth three even full acceptance would give at most 20.15 tok/s at the measured cycle costs. The speed target was 21.79 tok/s. Depth two saved enough work to raise that estimate above the target. Its acceptance fell from 70.80% at three proposals to 48.52% at eight.

The validation screen accepted 100 of 104 proposals on a continuation with only six distinct tokens. That screen qualified depth two for testing. It substantially overstated acceptance on the three live prompts.

### Why output agreement did not settle the state question

The first implementation also matched all 384 tokens. Its final cache differed on every speculative run. On the first prompt with three proposals at depth three, the first three commits matched. The fourth differed. By the end 4,219,970 values in 39 tensors differed, with a largest absolute error of 0.125.

The repair keeps the packed weight operations batched. It restores single-position reductions and recurrent arithmetic and clears unused attention entries. In a paired diagnostic with the same attention cleanup, the original arithmetic matched 3 of 39 commits and the repair matched all 39.

Several arithmetic operations changed together. The comparison isolates the effect of that group and leaves the first individual rounding difference unresolved. The checks establish agreement on the measured histories. They cannot guarantee every future prompt or kernel version.

## Single-stream depth control

**Gate 2A PASS on the five-round medians.** At batch one, direct output reached 1.25588 to 1.25946 times the fixed speed and 1.25537 to 1.26091 times the tokens per joule. All 6,144 answers matched. Each model solved 1,024 of 1,024 hard programs. The shallow controls solved 51, 53 and 47 at this batch size.

The first C++ dispatcher reached 1.242 to 1.245 times the speed. The follow-up reuses the four-byte flag as the depth record, reads the chosen graph's output directly and polls the stream. These changes were tested together. Each timing comparison uses that implementation's own static four-pass baseline.

Energy varied across repeats. In the first pair for seed 11, the fixed run averaged 66.19 W and the adaptive run averaged 79.98 W. Pooling joules over all five rounds gives 1.21414 times the efficiency on that seed. The median comparison and pooled comparison answer different questions.

**Batch 64 FAIL. Batch 2,048 PASS.** The original dispatcher delivered about 1.20 times the speed at 64 and 1.317 to 1.319 times at 2,048. Each size had zero flips across 6,144 predictions. Every easy program exited at two passes and every hard program used four.
