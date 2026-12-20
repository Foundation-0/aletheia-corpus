# LPI-205 Batch B executive receipt — 2026-12-20

- Report: `REPORT_BATCH_B_GLIMMER_POSTTRAIN.md`; all seven portals investigated.
- Coverage limitation: K-11 zero-skim / every outbound link / all PR diffs are not certified.
- Glimmer clone `siliglimmer_repo`: main `965ad2ca`, 2 commits, 0 PRs, 0 issues.
- Original BF16 gauge gate FAILED (0.125–0.25 vs <=0.02); FP32 passed.
- Power-of-two D_v+D_mlp zero error on 2 layers is exploratory, not full Gate A or quality.
- Baseline 1.4503x DFlash misses 1.8x; vision smoke empty; Tier 1 full build unrun.
- Owner chose fresh no-gauge/floor/ceil prereg, 6.51 bpw and existing G0–G6.
- 8 GiB 3080 cannot directly fit 22.567 GiB Tier 1 weights; offload pilot needed.
- Nibbling: Small RL teachers + on-policy distillation; held-out efficiency gains, OOD accuracy mostly erased; up to 400 B200s; weights non-commercial gated.
- Inkling Mini Base is looped 26.4B MoE, native NVFP4/MXFP8; prior local diff 324/1244 tensors, not full or causal attribution.
- TinkerBench: 20 tasks, 10 public, hidden quality/cost evaluation; official runs incur Tinker and other costs.
- Google Specializer: gated data profiling, split/metric checks, route prompt/SFT, independent auditor veto; simulated research prototype.
- inference-optimization is a searchable technique catalog, not a kernel package; PR #23/#24 open; author repository inventory saved.
- pretrain-index indexes technique literature and graph edges, not pretraining example corpora; main only, no PRs/issues.
- Seven isolated SOP-19 interpositions succeeded; candidate hits are not proof; JSON in `interposition/`.
- Five $0-cloud Stage-1 proposals have explicit controls and kill gates; none run.
- No paid cloud, model training, upload, or publication occurred.
- GitHub paginated snapshots in `github_metadata/`; clones preserve source material.
