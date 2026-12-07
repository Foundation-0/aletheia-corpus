# Brief: `siliv-pub-fix` — Close All `5 P1` (+ Easy `P2`s) on `Moissanite-Labs/sili-vertical` `release/public-clean` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` AND load mandatory **`apros`** (`$HOME/.agents/skills/apros/SKILL.md`) before touching `README.md` or `SILI_VERTICAL_PUBLIC_ISSUE1.md`! Keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, **DO NOT flip public or push remote yet** (`isPrivate: true` held until R2 audit PASS).

## Audit Report to Close
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_PUB_DEC05.md` (`sha256:3798556ac4d8a8a9e03a2ca1fd69aa29a62ea82e079dee6657dc845e7e4963e3`) in `<=120L` slices.
- Close EVERY blocking `P1` cleanly on `$HOME/Projects/expedition/repos/sili-vertical` (rebuilding the clean 1-commit orphan branch **`release/public-clean`** — confirm `git log release/public-clean --oneline` = 1 commit, `0` parents, leaving `main` & `feat/track2b-v5-adapters` untouched!):
  1. **`P1-1` (`LICENSE`):** Replace the 17-line notice with the **full standard Apache License 2.0 text** (canonical verbatim Apache-2.0, 201 lines).
  2. **`P1-2` (`v5_hf_packer.py:615-626`):** Remove ALL `PRE-AUDIT` / `TEAM-OPEN` / internal audit-tag/evasion strings & comments cleanly.
  3. **`P1-3` (`README.md:145` vs `v5_hf_packer.py:4321-4333`):** Align `README.md` honestly with what `v5_hf_packer.py` actually emits (explicit upstream license identifier, attribution notice, and canonical license URL — never claim "verbatim" unless verbatim text is embedded!).
  4. **`P1-4` (`scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md`):** Strip ALL drafting scaffolding lines (`:3,36,61-62`), reconcile exact `k_fwht64` memory figures (`17.18 GiB` vs `8.00 GiB`/`8.59 GB` — check the exact source numbers in the repo and report cleanly in Raz's `apros` voice!), and verify zero internal IDs.
  5. **`P1-5` (`slqw4_native_runtime.py`):** Guard `argmax` and `softmax` fail-closed against empty arrays / `NaN` / `Inf` (with deterministic unit tests verifying rejection!).
  6. **Quick Safe `P2` Closures:** Clean `22`-vs-`30` docstring, `8`-vs-`9` family wording, `nvfp4_pack_py` `n_vecs==0` guard, internal `manifest_r5_*`/`_r6_*` test/helper names, Lean SPDX headers, without breaking any existing test!
- Re-verify ALL gates on the rebuilt 1-commit `release/public-clean`:
  - `git log release/public-clean -p`: **`0`** internal IDs/audit tags/host paths/secrets/private `ahrazzle/*-v2` repos, `ELF=0 WEIGHTS=0 PYCACHE=0 CRLF=0`.
  - `audit-check --safety-scan --include-host-hygiene` **`PASS`** (clean `git archive` + `SILI_VERTICAL_PUBLIC_ISSUE1.md` + receipt).
  - Lean `4.36.0` `17/17 []` + `leanchecker --fresh RC=0`, C11 `ASan+UBSan PASS` (`0 B` stderr), `sm_86` `26/26` `10..48` regs `LDL=0/STL=0`, `3x -I` bit-exact (venv + bare) + `--dry-run-all --namespace M-Labs 11/11 PASS`.
- Update `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUB_PREP_RECEIPT.md` with R1 Closure Table + new `release/public-clean` SHA.
- **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
