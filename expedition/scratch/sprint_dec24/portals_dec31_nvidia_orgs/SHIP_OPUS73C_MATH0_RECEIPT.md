# Ship receipt: spin3-chirality-f2-homology -> Foundation-0/math0
- PR: https://github.com/Foundation-0/math0/pull/535
- Branch: feat/spin3-chirality-f2-homology
- Commit: 024df7e34789adcd57710f0034fe4c9629bb0fc5
- Sealed bundle: 8/8 files byte-identical (staging cmp 8/8, fresh-clone cmp 8/8)
## CI checks (all GREEN)
| Check | Result | Duration |
|---|---|---|
| Analyze (actions) | pass | 39s |
| Analyze (python) | pass | 6m26s |
| CodeQL | pass | 2s |
## apros gate --dupes --strict (0 failures / 0 warnings each)
- README.md staged: 0/0
- PR body staged: 0/0
- PR body live (gh pr view 535 --json body): 0/0
## Fresh shallow clone (/tmp/verify_spin3_clone, --depth 1, branch head 024df7e)
- sha256sum -c SHA256SUMS.txt: 7/7 OK, exit 0
- CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2: exit 0, PYCACHE=0
  verifier: 41 checks, 52993 cases, 164 facts
  perturbations: 192 of exactly 192, REJECTED 192, SURVIVED 0
  fresh writes of false bundles refused: 15 of exactly 15
  receipt identical: True; checksums identical: True; R4 CHECK PASS
## External trust anchor
- SHA-256 of bundle/SHA256SUMS.txt: b916d81df05304ee149047c50ed80295da361bbdbc7a0ff6278aca614dd1b189
- Verbatim SHA256SUMS.txt and this digest are embedded in the live PR body
STAGING_OPUS73C_ABSENT_OK
