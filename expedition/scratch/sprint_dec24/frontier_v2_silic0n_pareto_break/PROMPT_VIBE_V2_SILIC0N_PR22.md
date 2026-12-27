# Ship Frontier V2 (Clockless Prover-NRZ + DI-Verifier Synthesis, SAT, & Obstruction Study) PR to `Foundation-0/silic0n`

You are a PR packager shipping an already-verified, Yosys-SAT-proved, Lean-checked, `apros 0/0` deliverable to `Foundation-0/silic0n`. Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT mention any model/vendor/CLI names or internal IDs anywhere in committed files, workflow files, or PR text.

## Source Deliverable (already verified `RELEASE PASS`, 42/42 SHA256SUMS, 40/40 Yosys SAT, Lean 4 + leanchecker --fresh PASS)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/deliverable/`

## Mandatory Steps
1. Verify locally in the source directory (do NOT modify logic; only exclude any compiled ELF/binary artifacts if present):
   - `sha256sum -c SHA256SUMS` (must be 42/42 OK)
   - `python3 -I -B run_all.py` (must exit 0; ~33s)
   - `python3 -I -O -B run_all.py` and `python3 -I -B -W error -m py_compile *.py`
   - Confirm zero bare `assert`s in shipped `.py` files, zero `__pycache__`, zero `/home/` paths, zero compiled ELF binaries (keep `sim.cpp` source, `.sv`, `.lean`, `.py`, `.json`, `.md`, `SHA256SUMS`).
   - Confirm `README.md` and `FINDINGS.md` pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
2. Clone `Foundation-0/silic0n` cleanly into `/tmp/silic0n_v2_pr` (`gh repo clone Foundation-0/silic0n /tmp/silic0n_v2_pr -- --depth 1`). Inspect `studies/` and `.github/workflows/` (including PR #21 `studies/interconnect-double-phase/` context) to match repo layout and CI style cleanly.
3. Create branch `study/clockless-prover-di-verifier` from `main` and copy the deliverable files cleanly into `studies/clockless-prover-di-verifier/` (refresh `SHA256SUMS` only if any compiled binary had to be excluded; verify `sha256sum -c SHA256SUMS` 100% OK!).
4. Add a matching GitHub Actions workflow `.github/workflows/clockless-prover-di-verifier.yml` running on `push`/`pull_request` for `studies/clockless-prover-di-verifier/**` (`sha256sum -c SHA256SUMS`, `python3 -I -B` / `-I -O -B` / `-I -B -W error`, checking whether `yosys` or `g++` is needed and installing `g++`/`yosys` if required on `ubuntu-latest` so CI passes cleanly!). Do NOT add duplicate `codeql.yml`.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
6. Draft PR body in `/tmp/silic0n_v2_pr_body.md` in honest, crisp Raz voice:
   - Lead with the exact verified result AND the honest obstruction: 9 Yosys 0.72 synthesized designs (`1.556x` clocked cell area), `40/40` Yosys SAT proofs + `10/10` mutations refuted, `3,109/3,109` exact checking under grouped local forks (vs `216/400` silent clocked and `218/400` silent bundled-data failures at `100x` pin delay), Lean 4 + `leanchecker --fresh` PASS — AND honestly report why the combined timing-plus-switching target failed (`7.38x`–`15.53x` clocked switching at 25% load for exact 800-product checking vs `0.9415x` projected for 4096×4096 probabilistic batching with `1/31465` error bound; `10/230` false accepts when local isochronic forks are split into independent pins; Sperner 34-wire / 32-edge bound).
   - Cross-link `Foundation-0/silic0n#21` (`studies/interconnect-double-phase/`) cleanly as complementary interconnect/DI boundary work!
   - Include `> Automated posting by agentic team with human oversight.` at the bottom; zero em-dashes, zero internal IDs, zero model names, zero `/home/` paths.
7. Gate `/tmp/silic0n_v2_pr_body.md` with `verify_apros_gate.py --dupes --strict` (`0/0` PASS) BEFORE pushing/opening PR!
8. Push branch `study/clockless-prover-di-verifier` and open PR on `Foundation-0/silic0n`. Immediately fetch the live PR body via `gh pr view` and re-gate with `verify_apros_gate.py --dupes --strict` (`0/0` PASS). Wait up to 180s for CI checks (`gh pr checks`) to turn green. Clean up `/tmp/silic0n_v2_pr`.

## Receipt (`<= 26` lines)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/PR_SHIP_RECEIPT.md`:
PR URL, PR number, head SHA, branch, CI checks summary, `SHA256SUMS` count, local verification summary, and `apros 0/0` local + live results.
