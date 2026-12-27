## Wave 8 on M1 Max

Thanks, orda-aska. Your Wave 7 cases caught silent decode errors, a second rounding charge and a wire comparison that changes winner with the layout. Could you rerun these three revisions on macOS ARM64 and report the first mismatch, if any?

| Revision | Check |
|---|---|
| #56 at `b3c6128438a33919645e8a2af5d1e7753154c7fa` | In the CPU emulator, do the overflow cases give NaN and count -1 while a masked zero-length row stays zero? Check tensor views, invalid lengths and N = 0 too. |
| Moissanite-Labs/weft-loom#57 at `c8387cb9dc5deb7526b52a2dab86a7280fc78f16` | Do the layer, symbol and cycle cases agree? L3 should display 10,758.73 with one rounding allowance. |
| Foundation-0/silic0n#12 at `e817fc673f887d444f74643caaf2023623184889` | Can you reproduce the base-64 conflict and the trace reversal? The matched area-EDP ratio falls to 0.7949x with adjacent groups. |

For Metal, can you compare the retained IDs with the shared fixture from #58 before timing? Separate runs at word bases 0 and 64 would distinguish the alignment effect from the layout.

**Dory 2.0 4B SphereMap v2** is staged in two 2.6391 GiB tiers. The BF16 source certificate goes from 23/23 down projections over the ANE Q15.16 limit to 0/23 after Peel2, with 22,009.27 margin to 32,768. Tier 2 IH-4 gains 1.979 dB in mean weight signal-to-quantisation-noise ratio over Tier 1. Could you check the two-spike split on the 16-core ANE and report any fallback?

[CDQI v4](https://github.com/Moissanite-Labs/holosphere/pull/31) at `d9a421b6058` gives 1,128.38x Q15.16 headroom across 608 rows without Peel2 in the CPU certificate. Can native ANE accumulation and rounding confirm the bound?

