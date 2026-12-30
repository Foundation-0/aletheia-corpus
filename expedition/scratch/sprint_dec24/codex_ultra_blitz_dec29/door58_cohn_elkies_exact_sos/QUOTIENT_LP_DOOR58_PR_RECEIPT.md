# PR Receipt: Exact Rational Cohn-Elkies Sphere-Packing Atlas (d=2..36)

## PR

- **Repo:** Foundation-0/quotient-lp-bounds
- **PR:** #40 (https://github.com/Foundation-0/quotient-lp-bounds/pull/40)
- **Branch:** `feat/cohn-elkies-exact-rational-sos-d2-36` (off `origin/main`)
- **Destination:** `studies/cohn-elkies-exact-sos-d2-36/`
- **Commit:** `ce4a1bb` (56 files, 3542 insertions)

## Pre-flight

- `host_resource_guard.py --status`: `heavy=0/1` confirmed before all guarded runs.
- All `lake build` and `leanchecker` invocations ran via
  `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`.

## Renames and scrubs

- `DOOR58_COHN_ELKIES_REPORT.md` -> `REPORT.md`
- `verify_door58_cohn_elkies_exact.py` -> `verify_cohn_elkies_exact.py`
- `lakefile.toml`: package name `door58` -> `cohn_elkies_sos`
- `check_parity.sh`, `STAGING.md`, `REPORT.md`: all references updated to new filenames
- `STAGING.md`: `/tmp/door58-rebuild` -> `/tmp/cohn-elkies-rebuild`; title scrubbed
- `REPORT.md`: title scrubbed; duplicate URL (`arxiv.org/pdf/math/0110009#page=17`) deduplicated
- Final `git grep -iE 'door.?58|\bD58\b|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|codex|astra|claude|opus|gemini|mistral|vibe'`: **ZERO matches**

## Lean compilation (CohnElkiesSOS.lean, leanprover/lean4:v4.37.1, import Init only)

- `lake build`: **exit 0, zero warnings** (clean rebuild from scratch after `rm -rf .lake`)
- `lake env leanchecker --fresh CohnElkiesSOS`: **exit 0**
- Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial` (grep confirmed)
- Zero Lean syntax repairs needed; the module compiled as-is
- `.lake/` and `lake-manifest.json` deleted before commit

## Python 3-mode exact rational verification (CUDA_VISIBLE_DEVICES="")

- `bash check_parity.sh`: **exit 0**
- All 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produce byte-identical stdout
- Verifier stdout SHA-256: `25630c36611543f928d8b8aeec879ab65ab86f62435717171c366ca80a00f6ad` (all 3 modes)
- 34 certificates verified, 32/32 adversarial mutations rejected, 9 theta enclosures confirmed
- `R4.txt` byte-identical to original; `R4-parity.txt` refreshed

## SHA256SUMS

- Regenerated over all 55 committed files (excluding `.lake/` and `SHA256SUMS` itself)
- `sha256sum -c SHA256SUMS`: **55/55 OK** (verified both in staging and in repo location)

## apros gate (`--dupes --strict`)

| File | Failures | Warnings |
|---|---|---|
| `README.md` (created fresh) | 0 | 0 |
| `REPORT.md` | 0 | 0 |
| `ENERGY.md` | 0 | 0 |
| `STAGING.md` | 0 | 0 |
| PR title (local) | 0 | 0 |
| PR body (local) | 0 | 0 |
| PR title (live, re-fetched) | 0 | 0 |
| PR body (live, re-fetched) | 0 | 0 |

Paragraph-length warnings (A8, limit 420 chars) in the source `REPORT.md`,
`ENERGY.md`, `STAGING.md` were resolved by inserting blank lines at sentence
boundaries, preserving original line wrapping. The duplicate URL failure (A7)
in `REPORT.md` was resolved by removing the second occurrence of the
`arxiv.org/pdf/math/0110009#page=17` link.

## Content updates for compiled status

- `STAGING.md`: replaced "uncompiled_source" status with compiled + kernel-verified status
- `REPORT.md`: replaced "uncompiled_source" footer with compiled + leanchecker status
- `README.md`: created new, documenting the study, verification steps, and scope

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/quotient-lp-door58/` deleted after live PR verification
