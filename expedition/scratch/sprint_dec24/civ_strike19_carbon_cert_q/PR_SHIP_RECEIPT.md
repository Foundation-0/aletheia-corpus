# PR Ship Receipt: CarbonCert-Q

- **PR**: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/37
- **Number**: 37
- **Head SHA**: 20727ade3469c78aa581a98b32594c4c86488ed8
- **Branch**: study/carbon-cert-q
- **Base**: main

## CI Checks (all green)

- hunt-verify: pass (6s)
- carbon-cert-q matrix (push + pull_request triggers, 6 jobs each):
  - checksum (sha256sum -c SHA256SUMS): pass (5s)
  - verify (python3 -I -B verify_carbon_certs.py): pass (17s)
  - verify-optimized (python3 -I -O -B): pass (26s/32s)
  - verify-warnings-as-errors (python3 -I -B -W error): pass (29s/31s)
  - mutation-tests (python3 -I -B mutation_tests.py): pass (25s/33s)
  - run-all (python3 -I -B run_all.py): pass (58s/1m19s)

## Local Verification

- SHA256SUMS: 11/11 OK
- run_all.py: exit 0, 4/4 ACCEPT, 39,093 steps, 3,000 design boxes
- Mutation kills: 501/501 pinned, 501/501 unpinned, 0 survivors
- Verifier controls: 16/16, JSON controls: 5/5
- apros gate on README.md: 0/0 PASS
- apros gate on FINDINGS.md: 0/0 PASS
- apros gate on PR body (local): 0/0 PASS
- apros gate on live PR body: 0/0 PASS
