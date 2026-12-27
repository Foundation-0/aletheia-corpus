# FINDINGS: quant#224 Audit + kernels#52 Update

## quant#224 Independent CPU Verification (PR head `014c72c`)
- SHA256SUMS: 14/14 OK
- 3x R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical JSON, SHA-256 `e2d12fee5eaf...`, 0 warnings, 0 bare asserts
- Fault-test: 63/63 caught, 0 failed (SHA-256 `236f96eb20a5...`)
- r4.sh stdout SHA-256 `199f54f58d58...` matches PR body
- All numerical claims verified against receipts (2/216 BOS crossings, 84.95% energy, 0/216 non-BOS, 2.35x LUT4, 2.19x H_512, Peel2 33.14 dB, 63/63 faults)
- Hygiene: 0 host paths, 0 secrets, 0 CRLF, 0 binaries
- Blocking defects: 0. Minor nits: 2 (PR body "verifier stdout" label; IH-4 gap layer ordering)

## Posted Comments (live, gate-verified 0/0)
- quant#224 review: https://github.com/Moissanite-Labs/quant/pull/224#issuecomment-8110204883
  - Live gate: 0 failures, 0 warnings (--dupes --strict)
- kernels#52 update: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8110218399
  - Live gate: 0 failures, 0 warnings (--dupes --strict)
  - Footer already present in thread (comments 0, 1, 14, 16); not duplicated
