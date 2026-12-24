# LPI-329 · Qwen2.5-1.5B permutation probe
**ISOTROPIC_NEGATIVE** · Skip zero-shot upcycling. No cloud launch. Cost $0.00.
Seed 329, 32 fit and 32 disjoint C4 evaluation documents, t=1–255, 8,160 tokens each split, seven layers.
Best 40% or 50% mean gain over energy sorting 1.034248× at tile 64, 40% token routing. Maximum simultaneous 2× wins 0/7.
Seven-layer mean RSE at tile 64 in order of identity / random ×3 / energy / token fit / doc fit / neuron oracle.
- Token 3584 · 0.296169 / 0.296524 / 0.234106 / 0.226354 / 0.259486 / 0.026823
- Token 4480 · 0.224715 / 0.224996 / 0.174495 / 0.169789 / 0.195023 / 0.012874
- Token 6400 · 0.103425 / 0.103624 / 0.077985 / 0.076967 / 0.088506 / 0.001628
- Document 3584 · 0.460041 / 0.460583 / 0.318318 / 0.351389 / 0.394305 (block arms only)
Best clustered means 0.169789 at 50% and 0.076967 at 25/35 miss 0.08 and 0.05.
40%, tile 64, B=8 / 32 union (%) · token fit 93.603 / 99.855, energy 84.632 / 96.498, V5 93.862 / 99.767.
Document routing at the same width and tile · doc fit 88.929 / 98.367, energy 73.903 / 89.592 (%).
Tile 256 at 50% uses 17 tiles plus 128 channels. Both neighboring whole-tile cases are reported.
Worst full-width token rel-L2 4.67203381e-06. Guarded harvest 34.065 s, GPU peak 68 °C, 0 B allocated at exit, ≤2 MiB post-exit.
R4 A/B/C identical, 25/25 faults rejected, zero bare asserts. [Full report](lpi329_perm_block_probe/LPI329_PERM_BLOCK_REPORT.md).

SHA-256 digests

- `results.json` `650fb551eb788f015439f1e1ec8aaa8dd7db402ef91dce4b1e190fd83edfa7e3`
- `probe_perm_blocks.py` `645ffe4a5909e352a23359ed39d3dc83a119ee710d280f2af8f56b9d232480fa`
- `verify_perm_blocks.py` `750200e54727b92797ec1bbdfb2190d21afd62dba6f48e791ecd06cd5e49f951`
- `LPI329_PERM_BLOCK_REPORT.md` `4a4281c97b3cc15917dc04fbd88bd4bb2f15efd7767e44ac1fb9acc0a67c56b2`
- `r4_A.out` `02a1db9f50e276eb3cd9103b5596372b20dac303ddbded70ae5e0e955c03e8ad`
- `report.py` `cbdb15fed290f8bc2d0d6cfbee18c93e726a895d7ffea6138157a93d1c274bb6`
