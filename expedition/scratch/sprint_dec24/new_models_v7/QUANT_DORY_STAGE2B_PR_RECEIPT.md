# Dory 2.0 Stage 2 and 2B packaging receipt

- Local branch `feat/dory2-exact-parallel-rollback-and-wy`.
- Commit `c3599e3776d123fd604911810224b4cd74ede364` on `origin/main` at `63488efb35bb7ce019c8f8ba43d570e123267950`.
- Worktree `quant_dory_stage2b_wt` is clean. Study lives in `experiments/dory2_stage2b/`.
- Zero path overlap with PRs #215 and #217.
- Includes WY lowering, graph verification and prefix rollback, A3 rounding and recorded telemetry.
- The isolated staged package passed `-I -B`, `-I -O -B` and `-I -B -W error` byte for byte.
- CPU stdout SHA-256 `204926874ec0f1b975e51a7acf248ab3661a176275ec130ba63d1ab5e45d290b`.
- Checks covered 64 WY prefixes per dtype, 1,620 rollback cases and 36 recorded speculative prompt runs.
- Backend source and parallel specialization matched the archived digests. The WY transform applied.
- Archived WY timing compares fused sequential with fused WY.
- Root README, study README and PR body passed the apros duplicate gate with 0 failures and 0 warnings.
- Hygiene audit covered 11 changed files and the PR body. Zero newly introduced matches or weight artifacts.
- `CUDA_VISIBLE_DEVICES=""`, zero GPU use, `WEIGHTS=0`, zero pushes and zero PR creation.
- [Local PR body](QUANT_DORY_STAGE2B_PR_BODY.md)
