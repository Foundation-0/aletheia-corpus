# Independent Cross-Family Audit & PR Ship — Cyclic CSS qLDPC Frontier Study (`Foundation-0/math0`)

You are an independent cross-family verifier and PR packager. Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT mention any model names, vendor names, or internal run IDs anywhere in committed files or PR text.

## Source Deliverable
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/deliverable/`

## Mandatory Independent Verification (BEFORE opening PR)
1. Inspect all files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/deliverable/`.
2. Write and run a short independent zero-shared-code verifier in `/tmp/check_v3_qldpc.py` that directly reads the exported matrices/certificates for **`P14` (`[[168, 28, 9]]`)**, **`P17` (`[[204, 34, 10]]`)**, **`P24` (`[[288, 48, 11]]`)**, and **`Q20` (`[[160, 44, 10]]`)** (plus IBM Gross `[[144, 12, 12]]` if exported) and verifies:
   - Exact CSS orthogonality: $H_X H_Z^\top \equiv 0 \pmod 2$.
   - Exact row weights ($w=6$ for P14/P17/P24, $w=8$ for Q20) and exact GF(2) ranks giving $k = n - \operatorname{rank}(H_X) - \operatorname{rank}(H_Z)$.
   - If minimum-weight logical operator witnesses are in `certificates/`, verify each witness has exact stated weight $d$, commutes with $H_X$ or $H_Z$ (zero syndrome), and is NOT in the rowspace of the dual stabilizer matrix (exact GF(2) Gaussian elimination).
   - Check that every `.py` script in `deliverable/` has zero bare `assert`s, zero `/home/` paths, zero internal IDs (`SOP-*`, `Track S*`, `LPI-*`, `EXP-*`, `CS-*`, `R4`, `V3`, `Wave-*`, `Round-*`), zero `__pycache__`, and passes `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on syntax/reproduction checks (bounded timeout <= 120s for fast verification; do not re-run multi-hour searches if precomputed certificates/CSVs exist, just run the repo's verification mode or exact verifier!).
   - Verify `sha256sum -c SHA256SUMS` if present (or generate a clean `SHA256SUMS` covering every shipped file in the study folder).

## Target Repo & Packaging (`Foundation-0/math0`)
1. Clone `Foundation-0/math0` cleanly into `/tmp/math0_qldpc_pr` (`gh repo clone Foundation-0/math0 /tmp/math0_qldpc_pr -- --depth 1` or update existing clean checkout). Check `studies/` naming conventions and `.github/workflows/` to match repo style cleanly.
2. Create branch `study/cyclic-css-qldpc-frontier` from `main` and place the cleaned study under:
   `studies/cyclic-css-qldpc-frontier/`
   (Ensure zero compiled binaries like `exact`/`minsum` ELF executables are committed — commit only source `.cpp`/`.py`/`.json`/`.csv`/`.svg`/`.md`/`SHA256SUMS`, zero `__pycache__`, zero `/home/` paths, zero weights!).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
4. Ensure `studies/cyclic-css-qldpc-frontier/README.md` and `studies/cyclic-css-qldpc-frontier/FINDINGS.md` are crisp, honest, Raz-voiced prose (honest `N0` worldwide novelty scope outside the `qldpc-challenge` snapshot `0ca43ef0`, honest noisy circuit-level ancilla tradeoff reported prominently, zero em-dashes, zero internal IDs, zero model names, zero `/home/` paths) and pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
5. Refresh `studies/cyclic-css-qldpc-frontier/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` 100% OK.
6. Draft PR body in `/tmp/math0_qldpc_pr_body.md` (include `> Automated posting by agentic team with human oversight.` at the bottom), pass `verify_apros_gate.py /tmp/math0_qldpc_pr_body.md --dupes --strict` (`0/0` PASS), push branch, and open PR on `Foundation-0/math0`.
7. Immediately fetch the live PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0` PASS). Check CI status (`gh pr checks`). Clean up `/tmp/math0_qldpc_pr` when finished.

## Receipt (`<= 28` lines)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/PR_SHIP_RECEIPT.md`:
PR URL, PR number, head SHA, independent zero-shared-code verification summary (exact $n, k, d, w$, CSS orthogonality, non-trivial logical witness checks), `SHA256SUMS` count, CI check status, and `apros 0/0` local + live results.
