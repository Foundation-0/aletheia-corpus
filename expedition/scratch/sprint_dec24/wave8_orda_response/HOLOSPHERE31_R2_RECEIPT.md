# Holosphere PR 31 R2 Receipt
- Commit `7d50c7cbfd766f05da0ca329f2e8f8aeb4eb17e9` pushed to `feat/cdqi-post-transformer-v4`; temporary worktree removed.
- 3x R4 (x86-64 CPU, CUDA disabled, WEIGHTS=0): `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, non-empty, zero stderr.
- Identical stdout SHA-256 `fc4ccac6190d765730428ddb2721d2da9d0d392a2a9d3fad6bd4410de57fcf8d` (3/3).
- SHA256SUMS regenerated over 4 tracked files (README.md, SPEC.md, WHY_PEEL.md, verify_cdqi_v4.py); `sha256sum -c` 4/4 OK.
- Hygiene clean: zero /home/, /Users/, secrets, internal IDs, __pycache__, bare asserts.

## Four verified fixes (orda-aska ARM64 audit)
1. ARM64 pruning: init seed pinned to 20261226; ±1e-7 perturbation moves legacy 512 cluster skip 54.05% to 49.54% (ARM64 was 49.38%, under old 50% gate; recall 69/72 passed). No native ARM64 rerun.
2. Key-ID-free PCA: default partition now PCA median-split (<=5 entries/leaf); entries skipped 60.99%/71.89% vs legacy key-ID 52.34%/46.77% at 256/512, 8/8 seed pairs both lengths.
3. FP16 CBNorm64 prescale: separate gate/up max-abs prescaling; norm 436 reference 256/256 to 0/256, all nine 2,304/2,304 to 0; norm 16 fixed 0/4,608 (max abs 0.00722).
4. N* derivation: WHY_PEEL.md derives N*=35,575 (equality 3984375/112); exact rational check -29/53125 µs at 35,574 and 1/6375 µs at 35,575. Plain W4 matches W4-H64 within 1.16pp (32-1,024 tokens).
- Zero bound violations across 1,222,918 cluster checks on nine checkpoints; Q15.16 covers 612/612 rows per checkpoint incl. 4 biases.

## Live reply
- Posted https://github.com/Moissanite-Labs/holosphere/pull/31#issuecomment-8106684153 ; live body byte-identical to staged reply_final.md.
- Disclosure line already present in PR body (not duplicated). Live apros `--dupes --strict`: 0/0 PASS on docs, reply, and live readback.
