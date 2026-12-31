# JL3657 Ship Receipt (resume/finish pass, 2026-12-31 UTC)

## Live GitHub state
- PR: https://github.com/Foundation-0/math0/pull/518 (OPEN)
  - Head commit: `b6de60278a401f6028828da6cef84da0b5bcc99e`
  - Branch: `feat/jung-lew-3657-multipartite-rigidity`; study dir `studies/jung-lew-3657/`
  - CI: CodeQL Analyze (python) SUCCESS, Analyze (actions) SUCCESS, CodeQL SUCCESS (3/3 green)
- Tracker comment on Foundation-0/math0#54:
  https://github.com/Foundation-0/math0/issues/54#issuecomment-8238942030 (id 8238942030)
- External comment on 1337isnot1337/solved-conjectures#3657:
  https://github.com/1337isnot1337/solved-conjectures/issues/3657#issuecomment-8238943167 (id 8238943167)
- Prior run had already opened PR #518; this pass posted only the two missing comments (no duplicates: verified zero prior Jung-Lew comments on both issues before posting).

## Fresh-clone verification (clone HEAD = PR head `b6de6027`)
- `sha256sum -c SHA256SUMS.txt`: 7/7 OK, RC=0 (README.md, REPORT.md, verify_jung_lew_3657.py, independent_recheck.py, verify_extensions.py, mutate_jung_lew_3657.py, R4_PARITY.json)
- 3x R4 parity on all 4 shipped scripts x 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): 12/12 runs exit 0, 0 stderr bytes, byte-identical stdout per script
- Mutation check: 30/30 killed, 0 survivors, 0 crashes (100% kill)
- `verify_jung_lew_3657.py --dmax 2`: exit 0, empty stderr (N8 fix confirmed)
- Verifier totals: 1348 checks 0 failures; independent recheck 3803 checks 0 problems (76 witnesses); verify_extensions 74 checks 0 failures

## Prose gate (verify_apros_gate.py --dupes --strict), all LIVE bodies fetched back via gh
- PR #518 body: PASS 0 failures / 0 warnings
- math0#54 comment (live): PASS 0/0
- solved-conjectures#3657 comment (live): PASS 0/0
- All three end with the exact line `Posted via an automated research workflow on behalf of ahrazzle.` (exactly once each)
- Leak sweep on posted bodies: 0 hits (no /home paths, usernames, internal IDs, vendor/CLI names, em/en dashes, @-mentions)

## Cleanup
- `$HOME/.cache/pr_stage/math0_jl3657` and `$HOME/.cache/pr_stage/math0_jl3657_verify` both deleted (rm -rf); confirmed absent post-deletion (glob matches nothing)

## Shipped file SHA-256 (from fresh-clone SHA256SUMS.txt)
- README.md `1e0143216c14c4050b3d03378b5af2f29c24783789145aab45d7587c4638da54`
- REPORT.md `24b25d93a85cbe630ebb6b05c28b709af0c31771de5b00e9a0f6fd7364149de8`
- verify_jung_lew_3657.py `e325b7a7ce22deef781e022fe68d1eb67419817bbbf254f085cbacca350d329c`
- independent_recheck.py `fa5ca696d3642cff2fa6a870f5067e2766ade22fd97765b688c4913eb6f033af`
- verify_extensions.py `0add241a00ab6016a2a7c7202ab79e463ce029916f3d10bc8e5452c2af449fde`
- mutate_jung_lew_3657.py `95f26bd914ab71c83d5193e8ce7f8732f89903d7e9d62c96e5a7b9ac99550422`
- R4_PARITY.json `73e7015782aa07e0a237bdd148f14db52614880f11332f6e41dc58d202f10739`
