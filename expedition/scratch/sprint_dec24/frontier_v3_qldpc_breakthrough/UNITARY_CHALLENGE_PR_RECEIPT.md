# Unitary qLDPC Challenge PR Receipt (2026-12-27)

4 live PRs on unitaryfoundation/qldpc-challenge, author ahrazzle.

| PR | URL | (n, k, d, w) | Branch |
|----|-----|--------------|--------|
| #18384 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18384 | (168, 28, 9, 6) | submit-168-28-9 |
| #18385 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18385 | (204, 34, 10, 6) | submit-204-34-10 |
| #18386 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18386 | (160, 44, 10, 8) | submit-160-44-10 |
| #18389 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18389 | (288, 48, 11, 6) | submit-288-48-11 |

## Apros gate (verify_apros_gate.py --dupes --strict, live read-back)

- All 4 PRs: PASS, 0 failures (only paragraph-length warnings on machine-generated lists).
- All 4: automated-posting footer exactly once; zero /home/ paths, zero internal IDs,
  zero em-dashes. #18389 body fixed pre-post (3 em-dashes, 1 spaced double hyphen,
  footer added); no edits needed on #18384/#18385/#18386.

## CI status

- #18384, #18385, #18386: pr-checks, verify, detect, compat-summary,
  self-tests-summary all PASS; other jobs skipped by workflow design.
- #18389: pr-checks + verify runs held by GitHub in `action_required` (zero jobs):
  fork-PR workflow approval hold. Neither local gh account has more than pull
  access upstream; a unitaryfoundation maintainer must approve the runs.
  Not a code failure; branch pushed and ready.

## Cleanup

- /tmp/qldpc_submit and /tmp/unitary_qldpc_pr removed: all 4 PRs live, all
  branches pushed. P24 submit required --peer-audit (d-only gain over
  288-48-10/288-48-9; audit: claims held at matched depth, seeds 51/52).
