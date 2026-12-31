# Fast-Ship Sealed Witt-Carry (`14 <= L_3* <= 32`, `L_p* <= (5+o(1)) log p / log log p`) & FMM Rank-Obstruction Bundle to `Foundation-0/math0` PR

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Source sealed archive (9 files, SHA-256 `b891871e7b46af22430d26585681c5df1674ec026acb410a85f546bbc8111c4b`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_witt_fmm_rank/SWARM_ULTRA_WITT_FMM.zip`

## Exact Fast-Ship Steps
1. Clone `Foundation-0/math0` shallowly into `/tmp/ship_math0_swarm10` (`gh repo clone Foundation-0/math0 /tmp/ship_math0_swarm10 -- --depth 1`) and create branch `feat/witt-carry-ternary-lb14-general-prime-asymptotics-and-fmm-obstructions`.
2. Target folder: `studies/witt-carry-ternary-lb14-general-prime-asymptotics-and-fmm-obstructions/`.
   - Extract the 6 exact Python scripts from `SWARM_ULTRA_WITT_FMM.zip` (`verify_ultra_witt_fmm.py`, `prime_family.py`, `projective_chain.py`, `fmm_family.py`, `ternary_flats.py`, `ternary_attachments.py`) into the target folder (fix file permissions `chmod 644 *.py`).
   - Rename `SWARM_ULTRA_WITT_FMM_REPORT.md` -> `MANUSCRIPT.md` and write a crisp `README.md` summarizing exact results, scope, reproduction commands, and SHA-256 verification.
   - Clean `MANUSCRIPT.md`, `README.md`, and any comment/string in `*.py` of ANY internal IDs (`LPI-`, `SOP-`, `AUDIT_`, `SWARM`, `LOCAL[0-9]`, `CLOUD[0-9]`), model/CLI/vendor names (`ASTRA`, `CODEX`, `VIBE`, `MISTRAL`, `OPUS`, `CLAUDE`, `GEMINI`, `QWEN`), or `/home/` paths! (Do NOT change any math/code logic or verified numbers!)
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` and iterate until `0 failure(s), 0 warning(s)` (British spelling, zero em/en dashes, natural raz-prose).
4. Verify in the cloned target folder:
   - `python3 -I -B verify_ultra_witt_fmm.py` -> rc=0, 0 B stderr (record stdout SHA-256; expected `cff043d5...` if unmodified).
   - `python3 -I -B prime_family.py`, `python3 -I -B projective_chain.py`, `python3 -I -B fmm_family.py` -> rc=0, 0 B stderr.
   - `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l` == 0), `LEAKS=0`.
   - Generate `SHA256SUMS.txt` covering all shipped files (excluding `SHA256SUMS.txt` itself) and verify `sha256sum -c SHA256SUMS.txt` -> all `OK`.
5. Write PR body to `/tmp/pr_body_swarm10.md` (clean `apros`, `0/0` verified via `verify_apros_gate.py --dupes --strict`, citing exact theorems: `14 <= L_3* <= 32` via 653,310 rank-checked systems across 4 streams, remaining length-14 shapes `(3,5,5;9)/(4,4,4;10)/(4,5,5;9)`, general-prime asymptotic law `L_p* <= (5+o(1)) log p / log log p` with constant `4` for `p == 1 (mod 3)`, diagonalizable minima `28/32/36/30` at `p=2,3,5,7`, and FMM `<3,3,3>` binary length 43 / `<3,3,4>` ternary 56 with 524/970 obstructed two-term replacements; reference related `Foundation-0/math0#572` & `#568`).
6. Commit, push branch, open PR via `gh pr create --repo Foundation-0/math0 ...`, and verify the LIVE PR body passes `apros --dupes --strict` (`0/0`).
7. Write <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM10_WITT_LB14_PR_RECEIPT.md` with PR URL, commit SHA, target path, `sha256sum -c` count, `verify_ultra_witt_fmm.py` stdout SHA-256, `apros 0/0` live, and `LEAKS=0`. Clean up `/tmp/ship_math0_swarm10` and `/tmp/pr_body_swarm10.md`.
