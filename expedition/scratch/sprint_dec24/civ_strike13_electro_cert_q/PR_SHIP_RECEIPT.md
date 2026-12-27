# PR Ship Receipt: ElectroCert-Q

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/31 (branch `feat/electro-cert-q` -> `main`)
- Commit: 46df994565b5bab865035915252483f982c4286c (12 files under `studies/electro-cert-q/`, repo convention per PRs #28/#29/#30; no workflow change needed)
- SHA256SUMS: 11/11 OK (re-verified inside `studies/electro-cert-q/` after staging; zero `__pycache__`, zero `/home/` paths)
- Verifier (`python3 -I -B -W error verify_electro_certs.py`): exit 0, `TOTAL checks=52373 pins=on`, digest `1340b89e5d76da85c48a57428b7180315eb87edf95da82128a37817e4a9881f9`
- Mutation tests (`python3 -I -B -W error mutation_tests.py`): exit 0, 690/690 mutants killed pinned and unpinned (53 from sabotaged engines), 31/31 controls
- CI (`hunt-verify` / verify job): pass (5s)
- apros gate `verify_apros_gate.py --dupes --strict`: 0 failures / 0 warnings pre-post AND 0/0 on the live PR body read-back
