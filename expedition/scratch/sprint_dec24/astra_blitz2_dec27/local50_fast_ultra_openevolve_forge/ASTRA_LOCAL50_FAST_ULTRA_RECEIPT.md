# CascadeElites verification receipt

[Package](deliverable/README.md) and [integration guide](deliverable/FOLD_INTO_SYSTEM_GUIDE.md). CPU only, two numerical threads, no accelerator or external generation calls.

## Source audit

[OpenEvolve](deliverable/OPENEVOLVE_ANALYSIS.md) at `e289fc8a1e640f922fabd5eb58dfa2fce76ebeb1`. Static review covered 685 main paths, three branch tips and 62 open proposals, including four drafts. The temporary checkout was removed.

Upstream mixes 20% random, 70% elite and 10% weighted draws. It sends the top 10% both ways every 50 leading island generations. A stopped cascade can return partial scores. Migrant copies can lose feedback.

The new search fixes bins, keeps Pareto trade-offs, copies evidence one hop, records exact failures and checks all four verdicts. It supports literal patches, rewrites, timed workers, replay, paired controls and linked SHA-256 digests.

## Measurements

Each comparison used 32 paired seeds. With 768 proposals, held-out 3-bit error fell 10.73% against the chain and 29.40% against random search. At 4 bits the gains were 7.09% and 33.88%. These are synthetic matrices.

With 1,024 proposals the 49-product circuits averaged 178.59 additions against 181.59 and 181.38. The archive beat the chain 24 times and tied eight. Both reached 177. The archive retained all eight layouts on every seed.

Throughput ratios against the chain were 0.962, 0.984 and 0.933 for 3 bits, 4 bits and circuits. Against random they were 0.651, 0.420 and 1.104. At equal CPU time the respective gains over the chain were 10.75%, 7.86% and 1.50%.

Stage 1 skipped 3,019 of 49,152 full table checks. It avoided 9,274,368 coordinate evaluations gross and 6,128,640 net of proxy scans. All circuit probes passed. Stage 2 quarantined a perfect training fit that failed validation.

## Checks

All six paired tests passed. All 25 unit tests, ASan, UBSan, tamper controls, deterministic replay and both fixed-rate codec smoke tests passed.

Lean 4.37.1 used only Init. All 19 theorems reported zero axioms. `lake build --wfail` and `leanchecker --fresh -v CascadeProofs` passed.

The strict apros gate with duplicate checks passed all four package documents with zero failures and zero warnings.

SHA256SUMS verified 47 of 47 files. Manifest SHA-256 is `67dcd62569278944d6424c1a035ffb03ef9f7c0e472d36dab3d039d90e9a41a6`.
