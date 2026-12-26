# Brief: Ship `Paired-RoPE Hermitian Lift` + `Quad-Ridge` XOR Why-Peel as PR to `Moissanite-Labs/weft`

Working directory: `$HOME/Projects/expedition`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing ANY README/doc/PR prose (`0` em dashes, `0` internal IDs like `LPI-*`/`SOP-*`/`Track S*`/`EXP-*`, `0` `/home/` paths, `0` model/CLI/vendor names, `WEIGHTS=0`, `verify_apros_gate.py --dupes` `exit 0`).

## Verified Source Artifacts to Package
1. `scratch/sprint_dec24/paired_rope_hermitian_probe/verify_paired_rope_hermitian.py` (pure stdlib Python, `419` checks: `337` exact `fractions.Fraction` proofs + `82` factorial/counterfactual/fault checks, `6/6` planted faults, 3-mode R4 byte-identical stdout, **`hermitian_group8_64_rope = 100.00%` live on `2x2, 4x4, 8x8` at `t=4095` & `t=1,000,000` WITH RoPE ON, max drift `2.22e-16`**, `+83.59 pp` over `naive_roll_rope`, exact non-XOR Latin squares and `2x2` intercalate swaps).
2. `scratch/sprint_dec24/paired_rope_hermitian_probe/SUMMARY_PAIRED_ROPE_HERMITIAN.md`.
3. `scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md` (distill the verified mathematical finding cleanly in `apros` prose: why naive RoPE-before-lift causes `theta_i +/- theta_j` beating `100% -> 14.44%`, why frequency-tied 8D Hermitian `(u.v, u x v)` lift eliminates the beat while keeping full standard RoPE on linear attention, and honest limits including exponential decay underflow `0.96^{1e6} = 0` at `t=1e6` with decay on and why CPython LM L4 spend was declined).

## Repo Integration & Branch Strategy
1. Check `gh pr view 528 --repo Moissanite-Labs/weft --json state,headRefName,baseRefName`.
   - Clone/use a clean checkout of `Moissanite-Labs/weft` (e.g. `$HOME/Projects/expedition/scratch/sprint_dec24/weft_paired_rope_pr`).
   - If `#528` is already merged, branch from `origin/main` as `feat/paired-rope-hermitian-lift`. If `#528` is still `OPEN`, branch from `origin/main` cleanly under `memory/paired_rope_hermitian/` (so it has zero merge conflict with `#528` AND can merge independently in either order!).
2. Package cleanly under `memory/paired_rope_hermitian/`:
   - `verify_paired_rope_hermitian.py` (NOTE: check runtime — in full sweep it took ~3.5m per run due to pure-Python `jacobi_eigh`! Add a `--fast` flag for CI smoke OR optimize `jacobi_eigh` / verify exact runtime so GitHub Actions CI completes in `< 60 s` while `--full` reproduces the exact 419-check byte-identical verification! Document both clearly and verify exact agreement between fast and full modes on all `6/6` faults and `100.00%` XOR!).
   - `README.md` (`apros`-clean, plain-English first, exact measured table, honest limits, reproducible commands, `verify_apros_gate.py --dupes` `exit 0`).
   - `SHA256SUMS` + minimal `.github/workflows/` CI check (or hook into existing workflow cleanly without colliding with `#528`).
3. Verify locally in all 3 R4 modes (`CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, `WEIGHTS=0`, byte-identical stdout, `sha256sum -c SHA256SUMS`).
4. Push branch, write PR body to a file, pass `verify_apros_gate.py --dupes` `exit 0` (include `> Automated posting by agentic team with human oversight.` at bottom, zero `@`-mentions), open PR with `gh pr create --repo Moissanite-Labs/weft --body-file ...`, verify GitHub Actions CI passes (`gh pr checks`), and verify live PR body passes `verify_apros_gate.py`.
5. Write a `<= 15L` receipt with PR URL, commit SHA, and CI run ID to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_WEFT_PAIRED_ROPE_PR.md`.
