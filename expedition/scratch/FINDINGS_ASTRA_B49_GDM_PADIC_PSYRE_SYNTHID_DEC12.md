# Exact routing, systolic backpressure and sampling boundaries
[PR 29](https://github.com/Moissanite-Labs/silikernels/pull/29) · `202f7003fe53135bed8f47b8b31905bac75ba184`
`feat/exact-berkovich-systolic-boundary` → `main` · 15 new files, 1,768 lines, zero edits or deletions.
Checked all 384 paths in open PRs 23, 25, 26, 27 and 28. No overlap.
## Five-bit top-four routing
A · tree 3/4 vs circle 9/16, gain 3/16. Squared distortion 961/256 vs 24986/9.
B · circle 3/4 vs tree 21/32, gain 3/32. Squared distortion 256/65 vs 900.
Two matched nulls × 10,000 two-sided draws. Both solo gaps have Holm p = 36/10001 under each null.
C · equal mixture, h = 8 hits 1553181/2097152, gains 78621/2097152 over tree and 176925/2097152 over circle.
Holm over 36 tests. At h = 8 paired and assignment p vs tree are 36/10001 and 228/10001, vs circle both 36/10001.
The gate beats both numerically from h = 3. Only h = 7, 8 clear both nulls at 5%. Stale history loses to both.
## Four-cell elastic timing
All four cells fire throughout the first 100, 1000 and 4096 ticks. First missed issue at zero-based tick 4096 or 8192.
Critical M/D = 4100/4101 and 8196/8199 = 2732/2733. Minimum extra CD slots for peak are 1 and 3.
Reset deadlock 0/5 blocks four cells. One slot unlocks, five restore peak. Two deadlocks among 144 fills.
Peak is min M/D = 1 after repair for saturated ASAP firing. Min D/M is diagnostic only (5/6, 5/8, 1/2 before repair).
## Sampling
Per format 32/64 wider caps round to one, 32 positive residuals vanish. Each 8192-draw grid has 1024 false accepts and 992 false rejects.
Distinct native operands give 0 forced ones. Float32/bfloat16 inclusive false accepts 530/480, strict false rejects 382/432.
Exact guard 0/20480 boundary errors. Zero ULP means exact decisions and ticket counts, including Q15 and masked prefix/alias laws.
## Verification
Python 3.10, 3.11, 3.12 and 3.14, three isolated modes each. Both strict C11 builds byte-identical, nine mutations refused.
One core, 1,000,000 ratio solves and 8,388,608 token decisions. Final local run in checks per CPU second.
-O3 · 12,706,157 solves/s and 486,211,557 decisions/s. ASan/UBSan · 2,144,160 and 85,089,241 respectively.
Study peak child RSS 66,936 KiB. Existing CPU and three-mode receipt suites passed, peak 240,920 KiB. Live proof rebuild left to CI.
Synthetic traffic, preloaded FIFO timing and prebuilt finite tables only. No device, training, full generation or detector benchmark.
One CI snapshot · new replay passed. 12 passed, 10 in progress, 1 neutral, 0 failed. Overall result pending.
