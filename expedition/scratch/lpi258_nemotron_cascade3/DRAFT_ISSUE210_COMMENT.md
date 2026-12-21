The GGUF conversion records expert down tensors as `[1856, 2688, 128]` and up tensors as `[2688, 1856, 128]`. The tensor audit found 46 expert tensors.

In the 8 GB GGUF quantization attempt, all 46 expert tensors fell back to `IQ4_NL`. Neither 1856 nor 2688 is divisible by `QK_K = 256`; the resulting file was 18,015.09 MiB, roughly 18 GiB. This limits the stock GGUF quantization attempt.

Both dimensions divide cleanly by MLX `group_size=64` (1856 = 29 * 64; 2688 = 42 * 64), so these shapes need no group-size fallback. This is a divisibility result; an MLX build has not been verified here.
