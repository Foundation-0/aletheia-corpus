# Householder-WY study PR receipt

[Foundation-0/math0 PR #332](https://github.com/Foundation-0/math0/pull/332) is open against `main`.

- Commit `49de75475343bc4bcf8e055567c82b001405efbb`

- Branch `feat/study-householder-wy-resonant-escapement`

- Study `studies/householder-wy-resonant-escapement/` (19 files)

- `sha256sum -c --strict SHA256SUMS` exited 0 with all 18 entries OK. The checksum changes cover the README and proof notes.

- `verify_apros_gate.py --dupes --check-code` exited 0 with 0 failures and 0 warnings for the README, proof notes, PR title and PR body. The live title and body matched the checked drafts and passed the gate again. The body ends with the required disclosure.

- Lean 4.36.0 recompiled the study with warnings treated as errors using the pinned Mathlib dependencies. Kernel replay passed for all 7 modules. The axiom audit matched the shipped log for 253 declarations, including 104 named theorems.

- The oracle matched `certificate.json` byte for byte with `-I -B`, `-I -O -B`, and `-I -B -W error`. Each run performed 2,871 checks for each of three seeds.

- GPU use, weights, build caches in the commit, `__pycache__` directories, bare asserts, and float literals all counted zero.
