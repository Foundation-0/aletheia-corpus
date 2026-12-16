COMPLETE the `SOP-9` + `SOP-10` + `SOP-18` + `SOP-19` Author-Graph Portal Excavation of **`github.com/dcherrera`** and write BOTH `$HOME/Projects/expedition/scratch/portal_dcherrera/DCHERRERA_DOSSIER.md` AND `$HOME/Projects/expedition/scratch/portal_dcherrera_receipt.txt`!

Already cloned locally (DO NOT re-clone these two; inspect them directly in `<=300L` slices!):
- `$HOME/.cache/aletheia-work/dcherrera_Foundry`
- `$HOME/.cache/aletheia-work/dcherrera_tensorswarm`

Fast Execution Plan (write files EARLY — do NOT spend 5 minutes exploring before writing!):
1. Enumerate ALL public repos of `dcherrera` via `gh api --paginate "users/dcherrera/repos?per_page=100&type=owner"` (`private == false`), plus profile (`gh api users/dcherrera`), open issues, open PRs, and non-`main` branches on the top active repos (`Foundry`, `tensorswarm`, plus any other active math/physics/ML/systems/Lean repos).
2. Read `README.md`, `CONTRIBUTING.md` (if present), open issues, open PRs, and core architecture files of `dcherrera_Foundry` and `dcherrera_tensorswarm` (plus any 3rd high-signal repo if present).
3. Classify **strict `H4` boundary** for EVERY repo (`H4_CLEAN` vs `H4_ML_NON_CLAUDE` — if ML/RL/tensors/quant/inference/weights/training, MUST tag `H4_ML_NON_CLAUDE` = ZERO Claude!).
4. Run Turn-0 Domain-Stripped Interposition (`SOP-19`):
   `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Portal: GitHub dcherrera (Foundry + tensorswarm)" --text "<domain-stripped exact mathematical/systems primitives>" --json`
   Map exact Law-5 operator transfers / obstructions across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) — ZERO vocabulary smuggling!
5. Identify the **top 3 concrete, high-signal, falsifiable two-way contributions** (what concrete bug/proof/kernel/cert/PR we can contribute cleanly to `dcherrera`, AND what `dcherrera`'s work brings back to our repos!).
6. Write `$HOME/Projects/expedition/scratch/portal_dcherrera/DCHERRERA_DOSSIER.md` AND concise `<=20` line `$HOME/Projects/expedition/scratch/portal_dcherrera_receipt.txt` (`PROFILE`, `PUBLIC_REPOS`, `TOP_REPO_1..3` with `H4` tags/branches/open PRs/issues, `SOP19_INTERPOSE_HITS`, `TWO_WAY_INBOUND`, `TWO_WAY_OUTBOUND`, `AUDIT_CHECK=PASS`).
7. Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/portal_dcherrera"` -> MUST `PASS`.
