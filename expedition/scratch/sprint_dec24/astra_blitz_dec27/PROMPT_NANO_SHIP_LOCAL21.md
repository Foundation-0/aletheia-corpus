# Ship PR #71 to `Foundation-0/math0` — Bare-Wire Binary Pulse Timing Codes & Burst-Interleaved Framing with Lean 4.37.1 Proofs

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 34/34 Lean theorems verified). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local21_eim1_raw_binary_timing/deliverable` (`13/13` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/binary-pulse-timing-codes`
- Target path in repo: `studies/binary-pulse-timing-codes/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr71_math0_pulse_timing/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`13/13 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr71_math0_pulse_timing/`, create branch `study/binary-pulse-timing-codes`.
3. Copy the entire `deliverable/` tree into `studies/binary-pulse-timing-codes/`. Verify `sha256sum -c SHA256SUMS` (`13/13 OK`) inside the target directory.
4. Stage with `git add -f studies/binary-pulse-timing-codes/`. Verify `git status --short` lists exact `14` files (`13` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/binary-pulse-timing-codes` to `/tmp/pr71_tree_check` and run `sha256sum -c SHA256SUMS` (`13/13 OK`!). Delete `/tmp/pr71_tree_check`.
7. Push `study/binary-pulse-timing-codes` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr71_pulse_body.md` summarizing the bare-wire binary pulse timing code study: sharp 1-bit/slot converse, 65-bit/80-slot weight-29 run-5 code beating unbiased binary when `7p > 30s`, bounded-gap 33-bit/144-slot weight-16 code (`g_24 = 144`) under 1-slot jitter, protected 27-bit/1,305-slot `d = 32` interleaved frame gaining `+220` correctable burst slots (`+320` detectable) over standard cube order, 34 Lean 4.37.1 (`Init`-only) theorems replayed under `leanchecker --fresh -v Pulse`, 3-mode Python oracles + 14 tamper rejections, honest scope (no physical link measured).
   - Zero `/home/` paths, zero internal IDs (`LOCAL21`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr71_pulse_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/binary-pulse-timing-codes --title "Add binary pulse timing codes and interleaved burst framing with Lean proofs" --body-file /tmp/pr71_pulse_body.md`.
10. Read back the live PR body into `/tmp/pr71_pulse_live.md` and run `verify_apros_gate.py /tmp/pr71_pulse_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr71_math0_pulse_timing/` (`chmod -R u+w` first) and `/tmp/pr71_*`. Re-verify source `sha256sum -c SHA256SUMS` (`13/13 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local21_eim1_raw_binary_timing/NANO_SHIP_LOCAL21_RECEIPT.md`.
