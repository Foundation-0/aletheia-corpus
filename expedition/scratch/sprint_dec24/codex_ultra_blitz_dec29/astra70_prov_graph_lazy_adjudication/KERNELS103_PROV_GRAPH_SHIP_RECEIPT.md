# KERNELS #103 PROV-GRAPH SHIP RECEIPT

- PR: https://github.com/Moissanite-Labs/kernels/pull/110
- Commit: 8a586bfc921bf7b95b43c33d54d4c97da2395731
- Branch: feat/prov-graph-lazy-adjudication
- Issue comment: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8239560468
- Study folder: studies/kernels103-prov-graph-lazy-adjudication/ (26 files)

## Verification (staged + fresh clone)

- sha256sum -c SHA256SUMS.txt: RC=0 (26/26 files)
- verify_study.py 3x R4 (-I -B, -I -O -B, -I -B -W error): PASS, byte-identical, RC=0
- mutate_study.py 3x R4: PASS 65/65 killed, 0 survivors, RC=0
- Fresh clone: sha256sum RC=0, verify PASS, mutate PASS

## Evidence

- 7,416 arm rows in QUERIES.csv recomputed into BY_SUITE/BY_HOP/BY_SEED/BY_CONDITION.csv
- SCALING_512K.csv recomputed from QUERIES.csv + HARDWARE.csv
- STAGE1_VERDICT.json gates K1/K2/K4 PASS, K3 FAIL, decision DO_NOT_PROMOTE
- MUTATIONS.json: 247/247 killed (original), 65/65 killed (shipped suite)
- WEIGHTS=0, zero .safetensors/.pt/.bin files

## Zero-leak gate (apros --dupes --strict)

- Staged README.md, REPORT.md, REPRODUCE.md, all .json: 0 failures
- Live PR body (#110): 0/0
- Live #103 comment: 0/0
- Zero em/en dashes, zero /home/ paths, zero @-mentions, zero internal IDs
- Zero agent model/vendor names (codex, claude, gpt-6, mistral, gemini)

## CI status at ship time

- Code-scanning default setup: configured (pre-existing, untouched)
- Multiple checks passing (holosphere, monarch2, sm120-nvfp4, smem-canary)
- Remaining checks pending at receipt time

## Cleanup

- $HOME/.cache/pr_stage/kernels_prov_graph_lazy/ deleted after verification
- /tmp/kernels_fresh_clone/ deleted after verification
