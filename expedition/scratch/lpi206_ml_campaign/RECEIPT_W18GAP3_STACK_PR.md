# W18-GAP3-STACK receipt

- PR: https://github.com/Moissanite-Labs/stack/pull/16
- Branch: research/lxe-inference-triage (base main)
- Commit: e53fe98fecdf3bf706b5742f5e2884079ba9ea44
- Files added: research/lxe-inference-triage-2026-12/{README.md,repro_q4x_cholesky.py} (+206)

## 3x R4 (PyTorch 2.15.0, CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1)
- -I -B: exit 0
- -I -O -B: exit 0
- -I -B -W error: exit 0
- Output: PASS: chained retry changed a temporary; direct update repaired the fixture (info before=2, after=0)

Hygiene: 0 issues (internal IDs 0, /home/ paths 0, secrets 0, weights 0, bare asserts 0)
