# PR G Receipt: Ozaki/RNS Exact-Mantissa Attention Study (kernels)

- PR: https://github.com/Moissanite-Labs/kernels/pull/124 (OPEN)
- Branch: `feat/ozaki-rns-attention-sm86-study` (from `origin/main` 1fd7ac2, clean clone at /tmp/pr_g_kernels_ozaki_rns)
- Commit: `3ecaffd5d548eb302e113b0acc7dee0e03a6a074`
- Study dir: `studies/ozaki-rns-attention-sm86/` (7 files)
- Source artifacts verified 6/6 OK against source SHA256SUMS.txt before packaging.

## Committed file SHA-256 (from committed SHA256SUMS.txt, seal b6fed0d669ecaa71cc858d15afe4615b648d760c4157815f4c3f5b57635d27d5)

- FALSE_BEDROCK_AUDIT.md `be3ad892400a63b402b622fb7deb14ea41280d96fe8ff34032ada8cbd99cd76f` (sanitised rename of SOP27 why-peel)
- OZAKI_RNS_ATTENTION_REPORT.md `a138db6d5db620eace0c9e78f62645942ab911823272982707dc6d79ea0bb3f4` (sanitised)
- README.md `4bdec0da4bc8b2c9d4557724d2b265e14e910ccb86d5a582f0814a28065967c3` (new)
- RTX3080_OZAKI_RNS_ATTENTION_RECEIPT.json `3cb0cd0ea78ed8dfe71dc979efee0972c4001b3d2c9a42c6c23ee9c84b21a51e` (byte-identical to source)
- ozaki_rns_attention_sm86.py `cf017ab385346009824163ebe7a08923fd8caf9832ee7ea745081efeba89fa6b` (byte-identical)
- verify_ozaki_rns_attention.py `9bd0336de6b27596e287f5310bfa296ed7503c5c8b9c78f3cd78ae3dc071277e` (byte-identical)

## R4 3-mode verification (committed verifier, aletheia-gpu python 3.12.16, CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1)

- `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`: all rc=0, byte-identical stdout
- stdout SHA-256 (all 3 modes): `14a932231b4d2454159ca44b1e956bf01f73ca35ed47f8cd1e67e5065719d258`
- 0 bare asserts, 0 secrets, ALL_VERIFICATIONS_PASS

## apros gate (verify_apros_gate.py --dupes --strict)

- README.md, OZAKI_RNS_ATTENTION_REPORT.md, FALSE_BEDROCK_AUDIT.md: 0/0 each
- PR title + body (local): 0/0
- LIVE PR body read-back (gh pr view 124 --json body): 0/0, content byte-identical to local (GitHub trailing-newline normalisation only)
- Hygiene: 0 em/en dashes, 0 curly quotes, 0 internal IDs, 0 /home paths, 0 duplicate URLs
- code-scanning default-setup state: configured (workflows untouched)
