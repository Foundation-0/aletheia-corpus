# NANO Ship Receipt — GPU Strike 2 (wd-csd-v5-1 banked-SRAM gather)

## PR
- URL: https://github.com/Moissanite-Labs/kernels/pull/65
- Number: 65
- State: OPEN
- Base: main
- Branch: feat/wd-csd-v5-1-banked-sram-gather
- Head commit SHA: 67558a76c46ce349585ee758893f582ab582d393
- Title: Add banked-SRAM sparse gather and attention study on sm_86
- Added path: studies/wd-csd-v5-1-banked-sram-gather/ (30 files; only this directory touched)

## Source integrity (read-only, source unmodified)
- `sha256sum -c SHA256SUMS` in source `deliverable/`: 29/29 OK (re-verified after push; source byte-unchanged).
- `sha256sum -c SHA256SUMS` in clone copy: 29/29 OK.
- Forbidden artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.out`, `.html`): 0 in source and in copy.
- Executable bits preserved on `bench/*.sh`.

## Apros gate (verify_apros_gate.py --dupes --strict)
- Pre-post on staged PR body: 0 failure(s), 0 warning(s).
- Live read-back of published PR body: 0 failure(s), 0 warning(s).
- Disclosure footer `> Automated posting by agentic team with human oversight.`: exactly 1 occurrence, final line.
- Manual ban sweep on PR body: 0 internal IDs (LPI-, SOP-, V19, V20, Track S, CS-, K-06, AUDIT-, GPU Strike), 0 `/home/` paths, 0 em dashes, 0 model/vendor/CLI names.
- Source docs gate: README.md, FINDINGS.md, REPORT.md each 0 failure(s), 0 warning(s).

## CI checks (25/25 pass, all green)
| Check | Status |
|---|---|
| Analyze (actions) | pass |
| Analyze (python) | pass |
| CodeQL | pass |
| cpu-build-and-hygiene | pass |
| verify-exact16-freivalds-secded (3.11) | pass |
| verify-exact16-freivalds-secded (3.12) | pass |
| verify-exact16-freivalds-secded (3.13) | pass |
| verify-had16-avx512-rht (3.11) | pass |
| verify-had16-avx512-rht (3.12) | pass |
| verify-had16-avx512-rht (3.13) | pass |
| verify-holosphere-receipts-and-abi (3.11) | pass |
| verify-holosphere-receipts-and-abi (3.12) | pass |
| verify-holosphere-receipts-and-abi (3.13) | pass |
| verify-monarch2-fwht-head (3.11) | pass |
| verify-monarch2-fwht-head (3.12) | pass |
| verify-monarch2-fwht-head (3.13) | pass |
| verify-sm120-nvfp4-fwht-sass (3.11) | pass |
| verify-sm120-nvfp4-fwht-sass (3.12) | pass |
| verify-sm120-nvfp4-fwht-sass (3.13) | pass |
| verify-smem-canary-folded-fwht (3.11) | pass |
| verify-smem-canary-folded-fwht (3.12) | pass |
| verify-smem-canary-folded-fwht (3.13) | pass |
| verify-v720-packet-lut (3.11) | pass |
| verify-v720-packet-lut (3.12) | pass |
| verify-v720-packet-lut (3.13) | pass |

## Cleanup
- Removed `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_gpu_strike2/` completely; absence confirmed.
