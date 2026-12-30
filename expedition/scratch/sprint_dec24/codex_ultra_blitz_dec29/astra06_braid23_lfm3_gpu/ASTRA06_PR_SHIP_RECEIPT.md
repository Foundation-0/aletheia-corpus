# PR Ship Receipt

Date: 2026-12-29 (UTC). CPU-only (CUDA_VISIBLE_DEVICES=""), zero GPU, zero Lean.

## PR 1: Moissanite-Labs/kernels

- URL: https://github.com/Moissanite-Labs/kernels/pull/91
- Branch: `fix/lut4-custom-buffer-routing`
- Commit: `783db82d4d34bcba754fa719f0f15643a382df71`
- Study: `studies/lut4-custom-buffer-relabel-fix/` (14 files)
- Verifier: `verify_lut4_relabel_study.py`
- R4 stdout SHA-256 (3 modes, byte-identical): `b30d2bfbdf24a07881385d3c01473dff2780500cd8643fe5f674066043838c06`
- R4: rc=0/0/0, stderr=0/0/0. SHA256SUMS: ALL OK (staged + fresh clone).
- apros `--dupes --strict`: README 0/0 (staged + live), PR body 0/0 (staged + live).
- Weights: 0. Cross-references PR #82 (target file on that open branch, not main).

## PR 2: Moissanite-Labs/holosphere

- URL: https://github.com/Moissanite-Labs/holosphere/pull/37
- Branch: `feat/lfm3-local-covariance-and-paired-birth`
- Commit: `5ee60c836f2682046809aaf7a53d98ebb2970dc5`
- Study: `studies/lfm3-local-covariance-and-paired-birth/` (25 files)
- Verifier: `verify_covariance_and_birth.py`
- R4 stdout SHA-256 (3 modes, byte-identical): `10a34081761651bae65d6427191d8360fd26bd475769dfdffdb39233fc7acdbe`
- R4: rc=0/0/0, stderr=0/0/0. SHA256SUMS: ALL OK (staged + fresh clone).
- apros `--dupes --strict`: README 0/0 (staged + live), PR body 0/0 (staged + live).
- Weights: 0. Cross-references kernels PR #91.

## Verdicts (honest)

1. LUT buffer routing fix: PASS (207/64 -> 0; 108/108 fixtures / 1,728 outputs; 100.217% median cached; dense CPU-vs-fused differs on 8/64 supplemental outputs outside basis).
2. Frozen LFM3 covariance: PARTIAL (M2 KL 0.173483634 -> 0.146780126, -15.39%, 23/24 vs 0/24 reflected; U7 lost to blind-pair and M2; tokenizer merge 3 -> 1 lineage).
3. Paired zero-shock birth: PARTIAL (zero shock 9/9; paired joint 1.3005937 beats reset 1.3248602, unpaired 1.3267606; 95.91% graph accuracy below exact promotion gate).

Staging: all clones under `$HOME/.cache/pr_stage/`, deleted after fresh-clone verification.
