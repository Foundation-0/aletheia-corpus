# Weil purity bundle receipt

- [Study bundle](baez_pmp1_minimal_trace_weil_purity/README.md) contains exactly nine files. All eight SHA-256 entries passed. Python cache files and directories totaled zero.
- Both exact engines agreed on 29 polynomial controls, including nine sharpness pairs and repeated and boundary roots.

- The engines regenerated 165 smooth models, including all 162 monic square-free quintics over $\mathbb F_3$, with 660 extension-count comparisons and 328 held-out counts.

- All 28 source changes in 14 pairs produced mathematical rejections. Both engines refused each of the 14 certificate changes.

- The 24 exception controls yielded `crash_as_kill=0`. The live self-check rejected scoring that credited crashes as kills.

- All 44 guard controls and 34 exactness scanner controls passed. The containment controls created zero files under their test roots.

- The strict `apros` gate with `--dupes --strict` reported zero failures and zero warnings for both public Markdown files.

- Runtime was 10.124 s with `-I -B`, 10.246 s with `-I -O -B` and 10.150 s with `-I -B -W error`.

- The `/dev/shm` copy with `0444` files and a `0555` directory ran in 11.082 s and was removed afterward.
- All four replays exited zero with empty stderr and byte-identical stdout.

- Stdout SHA-256 is `63a08d1b546348695223f0bfcb45eaf7854d89a91a6d385c99e1fed9e8072a6b`.
