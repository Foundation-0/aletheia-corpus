# MATH0 PR Receipt — weighing-maxdet-legendre-labs

Date: 2026-12-29

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/474
- State: OPEN (verified via `gh pr view 474 --repo Foundation-0/math0 --json url,headRefOid,state,title`)
- Branch: `feat/weighing-184-maxdet-legendre-labs`
- Commit SHA: `3c1b2b32db8695df977e5f41370e013ce86ffbfc` (local HEAD matches live headRefOid)
- Title: "Add exact order-184 weighing matrices, maximal determinants, Legendre pairs and LABS study with compiled pure-Init Lean 4.37.1 kernel"
- Location: `studies/weighing-maxdet-legendre-labs/` (271 files, ~3.2 MB), matching the `studies/<slug>/` layout of PRs #467/#468/#469, with `lean/OrthogonalDesigns.lean`, `lean/lean-toolchain` (`leanprover/lean4:v4.37.1`) and standalone `lean/lakefile.toml`

## Lean build and kernel check

Run under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900` (status before run: heavy=0/1):

- `lake build` (Lean 4.37.1): RC=0, on the exact committed bytes (re-run after the final header-comment edit)
- `lake env leanchecker --fresh OrthogonalDesigns`: RC=0
- Audit: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`; 38 theorems
- One elaboration fix for 4.37.1: `shifted` zero case (line 158) changed from `simp [shift]` (no progress under 4.37.1) to `unfold shift; simp`. No theorem statement changed. Remaining output is deprecation/linter warnings only (`if_pos`/`if_neg`, unused simp args).
- `.lake/` and `lake-manifest.json` deleted before commit

## R4 replay and checksums

- `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I -B run_r4.py`: RC=0
- All three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical for the standard verifier, the `--full` pass, and `designs/pair10.py`; 200 witnesses, 615 mutations rejected, 0 bare asserts; transcript regenerated in `R4.txt`
- `verify_door66_exact.py` renamed to `verify_orthogonal_designs_exact.py`; references updated in `run_r4.py`, `index_results.py`, `designs/NOTES.md`, `labs/NOTES.md`, `REPORT.md`; zero `door66` references remain
- `SHA256SUMS` regenerated over all 270 tracked files (excludes itself); `sha256sum -c SHA256SUMS`: RC=0

## Hygiene and apros gate

- No `.log`, `.zip`, ELF binaries, `__pycache__` or `.pyc` committed; no secrets found
- Scrubbed from all committed files: `Door 66` title/IDs, `astra_ultra_door66.log` reference, all em dashes (U+2014), middle-dot separators, `/home/` paths (none present), internal ID patterns (none present), model/CLI/vendor names (none present), `@`-mentions (none present)
- `verify_apros_gate.py --dupes --strict`: 0 failures on `README.md`, `maxdet/BLOCKS.md`, PR title file, PR body file, and the live fetched PR body (RC=0 each; only non-blocking paragraph-length warnings)
- Live PR body matches the gated local file (diff: trailing newline only)

## Cleanup

- `$HOME/.cache/pr_stage/math0-door66` deleted completely after live verification
- Source package directory left unmodified except for this receipt

## Notes

- Kept `.sh` replay scripts and `.seed` data files (clean text; `.seed` files are required inputs of `designs/bh.py`), since the allowed-extension list in the brief targets logs/binaries/pycache exclusion
- The commit trailer credits the shipping agent per standing commit policy; no vendor names appear in any committed file, the PR title, or the PR body
