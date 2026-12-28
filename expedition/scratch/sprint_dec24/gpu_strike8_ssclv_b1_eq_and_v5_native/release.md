**Hybrid original loader timing PASS.** Against the original v4 loader, v5 retained 99.698% of speed and 100.596% of efficiency in a separate six-round comparison. Both timing tests apply the 99.5% floor to both ratios.

The original v4 loader and the matched v4 implementation agreed on 21 of 64 generated positions. The second v5 measurement reproduced 64 of 64. The loader table compares each stream to its own version in the matched test. Both loaders use the same prompt and number of steps. The v4 generation histories differ.

The two v4 paths use different sign storage and prefill tiling. The test does not isolate the first change in arithmetic. The separate speculative decoding experiment uses the original packed loader throughout.
