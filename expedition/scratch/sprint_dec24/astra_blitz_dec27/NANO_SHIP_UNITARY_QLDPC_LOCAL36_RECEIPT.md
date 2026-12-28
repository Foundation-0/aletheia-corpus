# Receipt: 5 CSS qLDPC codes submitted to unitaryfoundation/qldpc-challenge

Date: 2026-12-27. All 5 codes submitted, one PR each, branches on fork ahrazzle/qldpc-challenge.
Format matched PR #18470: codes/<slug>.json + notes/<slug>.md + certs/<slug>.json (trivial d >= 2 minted by research/certs/trivial_bound.py).
Adaptations: distance confidence set to upper_bound per SUBMIT.md (body matches file; exact local searches described in notes); provenance.authors = @ahrazzle, origin/date added; canonical board format via check_codes_format.py --fix; provenance.model omitted (not recorded).

| Code (n,k,d), w | kd^2/n | PR | URL |
|:--|--:|:--|:--|
| [[800,204,20]], w8 | 102 | #18478 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18478 |
| [[952,242,20]], w8 | 12100/119 = 101.68 | #18481 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18481 |
| [[792,88,19]], w6 | 361/9 = 40.11 | #18485 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18485 |
| [[810,162,17]], w7 | 289/5 = 57.8 | #18489 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18489 |
| [[768,64,13]], w5 | 169/12 = 14.08 | #18491 | https://github.com/unitaryfoundation/qldpc-challenge/pull/18491 |

Per-code status (all 5): local verify/qldpc_verify.py exit 0, all checks ok, k recomputed exactly; preflight exit 0; staged apros gate 0 failures 0 warnings; live PR body apros gate 0 failures 0 warnings, footer line once; commits authored by shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By.

Gate (./qldpc gate, timeout 180s):
- 768-64-13: PASS, exit 0 (orbit-fold + sisyphus battery: no logical lighter than 13).
- 800-204-20: timeout exit 124; tool estimated CI accelerated pass ~55 min at n=800; no --witness flag for gate. Recorded, continued.
- 952-242-20: timeout exit 124; estimate ~71 min at n=952. Recorded, continued.
- 792-88-19: timeout exit 124; estimate ~54 min at n=792. Recorded, continued.
- 810-162-17: timeout exit 124; estimate ~56 min at n=810. Recorded, continued.

Skipped codes: none. All 5 submitted. Upstream CI results not awaited (per protocol).
Teardown: workspace [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc_local36_b1 and /tmp/u36_* removed.
Source data untouched (read-only).
