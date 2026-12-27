# Codex Ultrafast Build-in-Public PR Packager (`gpt-6.2-sol --service-tier ultrafast`, CPU-Only): Ship `Arch-Genesis v4 (CDQI)` to `Moissanite-Labs/holosphere`

Package our newly sealed post-Transformer breakthrough **`CDQI`** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_carbon/` as a live, gated build-in-public pull request on **`Moissanite-Labs/holosphere`** (`SOP-11b`, `SOP-24`).

## Strict Constraints (FAIL-CLOSED)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)**, **ZERO GPU**, **ZERO `lake build`**, **ZERO weight downloads (`WEIGHTS=0`)**, **ZERO `H4` (Claude)**.
- Clone `Moissanite-Labs/holosphere` into a clean isolated directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/holosphere_cdqi_pr/` (check existing `studies/` layout and CI workflows first so we follow repo conventions cleanly!).
- **MANDATORY WRITING GATE (`apros` / SOP-24):**
  Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` FIRST!
  - Every external file (`README.md`, PR body, issue comment, any docs copied into the PR) MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings)!
  - **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Portal 8xx`, `#87xx`, `Peer-E1`, `H4=0`, `Carbon`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** em-dashes (`—`), **ZERO** secrets, **ZERO** bare `assert`s in Python code!
  - Include `> Automated posting by agentic team with human oversight.` as the final line of the PR body (and check `Moissanite-Labs/kernels#52` comments BEFORE posting a pointer so we do NOT duplicate the automated footer if #52 already has one!).

## Mission Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_carbon/` (`V4_CARBON_FINDINGS.md`, `ARCH_GENESIS_V4_SPEC.md`, `SOP27_WHY_PEEL_ARCH_V4.md`, `verify_arch_genesis_v4.py`, `SHA256SUMS`).
2. Clone `Moissanite-Labs/holosphere` into `scratch/sprint_dec24/holosphere_cdqi_pr/`, create branch `feat/cdqi-post-transformer-v4`, and add `studies/cdqi-post-transformer-v4/` containing:
   - `README.md` (clean Raz-voice prose, `apros --dupes --strict 0/0`, plain-language opener explaining what `CDQI` is and proves, exact equations, full `1x->16x` OOD + `WD-CSD v6` + `W4-H64` + `Q15.16` `1,128x` headroom tables, honest Law-4 scope boundary noting CPU/small-scale `45,958`-param verification and upcoming `1M`-param GPU scaling!)
   - `SPEC.md` and `WHY_PEEL.md` (cleaned copies with zero internal IDs/host paths/em-dashes, verified by `verify_apros_gate.py --dupes --strict 0/0`!)
   - `verify_cdqi_v4.py` (clean copy of `verify_arch_genesis_v4.py` with zero internal IDs/host paths, verified bit-exact under **`3x R4`**: `-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`!)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK).
3. Run `$HOME/.local/bin/aletheia audit-check` on `studies/cdqi-post-transformer-v4/` and verify `PASS` (`0/0/0`), plus grep hygiene sweep (`0` internal IDs, `0` `/home/`, `0` em-dashes, `0` bare asserts).
4. Commit cleanly (check repo `.github/workflows` to see if Lean CI would trigger unnecessarily; keep CI happy!), push `feat/cdqi-post-transformer-v4` to `origin`, and open the PR via `gh pr create -R Moissanite-Labs/holosphere` with an `apros 0/0`-verified PR body!
5. Read back the live PR body via `gh pr view` and verify `verify_apros_gate.py --dupes --strict 0/0`!
6. Post a concise `apros 0/0` pointer comment on `Moissanite-Labs/kernels#52` letting `orda-aska` know the `CDQI` study PR is live on `Moissanite-Labs/holosphere` for native Apple Silicon M1 Max Metal/ANE verification (checking existing footer count first + live read-back `apros 0/0`!).
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/holosphere_cdqi_pr/SHIP_RECEIPT.md` (`<= 25` lines) with PR URL, commit SHA, `3x R4` hashes, `SHA256SUMS` digest, `apros` + `aletheia` PASS receipts, and `kernels#52` comment URL. End with a `<= 8` line summary!
