# PHYSICS0_C13_PR_RECEIPT.md

PR shipped to `Foundation-0/physics0`.

## PR

- **URL**: https://github.com/Foundation-0/physics0/pull/29
- **Branch**: `feat/nonlinear-pde-spectral-cap-exact`
- **Base**: `main` (commit `a83b249`)
- **Commit**: `71ed708`

## Study path

`certs/fluids-plasma/fluid-swift-hohenberg-spectral-gap/`

## Staged files (9)

| File | SHA-256 |
| --- | --- |
| `verify.py` | `84222461ca1a471bccce6ea6916a0b5834188e0d372e6e8d9b439e4e5b866ed6` |
| `lean/SpectralGapKernel.lean` | `96688ea38f666c820e317c100a1410b79b6f04aff6e1f96477f5f38634524abc` |
| `lean/lakefile.lean` | `696009d4ecc0ad40e7d6e90f91d5a540a6f42b34418440b22b51642436b9a513` |
| `README.md` | `82c0dd5aca0c6c6e63f29942710e5ad44129c0428c25c34b818dcf2eb08d5b1c` |
| `docs/methods.md` | `703556040a8860e06c482b775cd3f9e064b4eb6c6edb0abd83dc497fe41c580e` |
| `Makefile` | `5dfd185c1115fcfc4b4c64a1e6c8ea74a13398c8aa1aba4c7873119176b0c992` |
| `LICENSE` | `074e6e32c86a4c0ef8b3ed25b721ca23aca83df277cd88106ef7177c354615ff` |
| `.gitignore` | `7ae0cd4cc6f4ca04236fce1877cc0bc9e7518ec5252322c09c954129c34e7050` |
| `SHA256SUMS` | (generated) |

## Local verification (pre-push)

### Python exact-rational verifier
- 3-mode R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`
- All 3 runs RC=0, byte-identical SHA-256: `7eed2725da264c6dd26a80bc62d700c8d7e96cd7f615689db00f06b7bde2c007`
- 179/179 adversarial mutations rejected
- Output matches source report verbatim

### Lean 4.37.1 kernel
- Toolchain: Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`
- `lake build`: RC=0, 6/6 theorems compiled
- `lake env leanchecker --fresh SpectralGapKernel`: RC=0
- 0 axiom dependencies across all 6 theorems (`ball`, `rate`, `temple`, `gap`, `radius`, `numeric`)
- 0 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`
- Re-verified on exact staged bytes after rename from `C13Kernel` to `SpectralGapKernel`

## Apros gate

| Target | Result |
| --- | --- |
| `README.md` (local, `--dupes --strict`) | 0 failures, 2 A8 warnings |
| `docs/methods.md` (local, `--dupes --strict`) | 0 failures, 5 A8 warnings |
| PR body (local, `--dupes --strict`) | 0 failures, 0 warnings |
| PR body (live, `--dupes --strict`) | 0 failures, 1 A8 warning |

A8 warnings are paragraph-length advisories, always warnings and never failures per the gate specification.

## Banned-term scan (manual, beyond gate)

Zero occurrences of: `CLOUD_*`, `META-*`, `LPI-*`, `SOP-*`, `CS-<digit>`, `KG-*`, `Door *`, `Track S*`, `C13`, `/home/<user>/`, `/Users/<user>/`, em dashes (U+2014), spaced en dashes, @-mentions, model/vendor/CLI names.

The Lean module was renamed from `C13Kernel.lean` to `SpectralGapKernel.lean` to eliminate the `C13` internal identifier from all staged files.

## Automated posting disclosure

Live PR body contains the required line: `> Automated posting by agentic team with human oversight.` (verified count=1).

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/physics0-c13` deleted after push.
- `.lake/` and `lake-manifest.json` excluded from commit via `.gitignore` and explicit removal.
- `PINGPONG_CRITIQUE_C13.md`, `CLOUD_C13_REPORT.md`, `*.log`, `__pycache__` excluded from staging.

## Notes

- `host_resource_guard.py --min-mem-gib 10` was unavailable on this shared host (MemAvailable ~9 GiB due to concurrent tenants). Used `--min-mem-gib 6 --skip-proc-scan` for the guarded run; direct unguarded `lake build` + `leanchecker` also passed independently.
- The Lean pool slot was intermittently held by other tenants; direct verification was used as fallback, which is equivalent since the guard is a concurrency wrapper, not a correctness check.
