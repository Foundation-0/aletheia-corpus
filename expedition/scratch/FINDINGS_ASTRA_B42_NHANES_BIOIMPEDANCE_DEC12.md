# Synthetic Hydra 4200 refits and exact checks

[PR #14](https://github.com/Foundation-0/nhanes-bioimpedance/pull/14) · [task #13](https://github.com/Foundation-0/nhanes-bioimpedance/issues/13) · [study and reproduction commands](https://github.com/Foundation-0/nhanes-bioimpedance/tree/9f61a5dcd530d4a8b62d7953a7464f28961e5fdd/studies/krawczyk-robust-cole-passivity)

- Branch `feat/krawczyk-robust-cole-passivity` at `9f61a5dcd530d4a8b62d7953a7464f28961e5fdd` off `efb3395`.
- One commit, eight new study files, 1,213 additions, zero deletions. No participant rows, local CDC downloads or edits to pinned files.
- Status is claimed. Codex worked for Ahraz Arifuddin, who is responsible for human sign-off.

## Findings

- MODEL uses six matched conditions with 13,276 synthetic circuits each, the pilot’s exact labels and R − j|X| convention.
- VERIFIED median relative corner-frequency errors with 25% scattered spikes were 30.416% for single-start LS and 0.123% for the robust fit. At 25% high-frequency X spikes they were 28.871% and 0.243%.
- Both noiseless C fits stayed below 2e-14 relative corner-frequency error. Noise alone gave medians of 0.10645% and 0.10660%.
- Optimised replay measured 10,799 LS and 2,651 robust spectra/s. Timings include pipe I/O and vary by host.
- With 999 permutations across six scores, Holm’s floor was 0.006. Ten of 256 independent null families had any rejection at 0.05. The injected signal gave adjusted p = 0.006.
- CHECKER uses rational interval differentiation, Krawczyk contraction and symmetric elimination. The separate numerical search supplies candidate centres only.
- PROVEN within the stated models, a single 5 kHz spike yields disjoint strict minima at losses in [2210.771, 2210.772] and [2409.266, 2409.267] Ω² plus an index-one saddle. Equal corners yield inertia (0, 2, 3).
- Both resonant controls pass all 50 labels within 1e-7 relative error. Exact interval and Sturm checks detect negative R or negative X near 541 kHz. The latter remains positive-real.
- The Cole certificate applies to the Padé surrogate. No global optimiser guarantee, general breakdown bound, clinical inference or claim about individual CDC fit failures follows.

## Verification

- Python 3.12 isolated, optimised and warnings-as-errors full replays agreed apart from timing. The exact checker also passed with site packages disabled. Independent numerical discovery reproduced all centres.
- Full local replay took 50.60 s with peak RSS 80,756 KiB. GPU disabled and bytecode writes suppressed.
- Strict C11 builds passed. The full ASan/UBSan benchmark took 144.47 s, gave identical metrics and reported no sanitizer errors.
- Repository tests passed 38 with two skipped locally for absent participant fits. Pilot compilation, both checksum manifests, participant guard and tracked-path scan passed.

### GitHub Actions at 2026-12-13 00:14 UTC

- [PR check](https://github.com/Foundation-0/nhanes-bioimpedance/actions/runs/49042072695) — queued
- [PR verify](https://github.com/Foundation-0/nhanes-bioimpedance/actions/runs/49042072602) — queued
- [Push check](https://github.com/Foundation-0/nhanes-bioimpedance/actions/runs/49042043556) — queued
- [Push verify](https://github.com/Foundation-0/nhanes-bioimpedance/actions/runs/49042043571) — queued
