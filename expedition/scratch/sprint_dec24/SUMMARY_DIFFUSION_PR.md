# Diffusion Convergence PR Receipt

- PR: https://github.com/Moissanite-Labs/diffusion/pull/10
- Branch: `feat/schur-convergence-audit` off `origin/main`
- Commit SHA: `ee165780e4e41c1ee575c9ad817a282783ba6745`
- Staged path: `verifiers/schur_convergence/` (9 files, 768 insertions, 0 stray files, 0 weights, 0 `__pycache__`)
- Replay stdout SHA-256 (4/4 byte-identical modes): `6d952ea2f1c488d988905c48be0a82bfec76b1e840592a6852e00497df275fc5`
- Verifier SHA-256: `d33aa34045fa0dcf0a6e54e8309b8c088d912d5e65bddfc6871944171f4cb48b`
- Pinned schedule SHA-256: `bdd4c964c31f2890303d31dfb665468871e27a57690466a3745c5028e6ecc9ee`
- Replay: `4/4` isolated modes, empty stderr, `11/11` semantic faults caught, `3/3` guard mutants caught, `0` bare asserts, `0` bare BoolOp
- Transfer cross-check: byte-identical to the verified transfer log
- Leak scan: `0` hits for paths, internal IDs, vendor or model names, dashes, `@`-mentions
- `apros` gate `--dupes`: `PASS`, `0` failures, `0` warnings on `README.md`, staged PR body, and live PR body
- Gate note: configured plugin path absent; canonical `scripts/verify_apros_gate.py` used
- CI: no checks reported on branch; `pages.yml` triggers on Pages paths only
- Exact survivors preserved: `32761/20736`, `136/136`, `1/2`, `TV=1/2`, Layer-0 `0.0` drift
- Negative results preserved: deep-layer exact reuse and SNR-only late-step routing falsified
