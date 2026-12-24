# W18-GAP2-MATH0 — Capture All 3 Stranded Math Artifacts into `Foundation-0/math0` (`opencode/subq-savant-1.4-free`)

## Context
`W18-GAP1` audited `Foundation-0/math0` and `Foundation-0/continuum` against all recent `scratch/` math artifacts and found **exact 3 verified math artifacts** still stranded locally (not on `main` and not in any open PR). Raz explicitly directed: *"all math that hasnt been captured to a repo should be captured to math0 repo."* (`SOP-11b` org repo PR cleared!).

## Exact 3 Stranded Artifacts to Capture (Read `REPORT_W18GAP1_UNCAPTURED_AND_HF_BLUEPRINT.md` Lines 45–115 First!)
1. **`scratch/daze_1218_artifact3/`** (`verify_daze_artifact3.py`, SHA-256 `4009b887…`, exact $\mathbb{Z}/\mathbb{Q}$ analysis + report)
2. **`scratch/daze_hint_peel_astra/`** (`DazeHintOperators.lean`, SHA-256 `0ece75ca…`, **51 Init-only Lean 4 theorems** + exact Python checks)
3. **`scratch/lpi186_holospheric_recursion/`** (`verify_holospheric_shots.py`, SHA-256 `e2eecf75…`, **374,799 exact checks** across shots V1–V6)

## Strict Guardrails (`SOP-11b` + Law 3/4 + Zero Raw Third-Party Private Data!)
1. **Privacy & Provenance:** Do NOT commit any private peer images/tarballs/messages (e.g., nothing from `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/`!). Commit ONLY our own self-contained mathematical analyses, Lean 4 proofs, exact-$\mathbb{Z}/\mathbb{Q}$ Python verifiers, and clean READMEs!
2. **Checkout fresh `Foundation-0/math0` (`origin/main`)** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18gap2_math0` (NEVER `/tmp`!). Create branch `results/daze-and-holospheric-bundle`.
3. Inspect `Foundation-0/math0` directory conventions (`results/`, `lean/`, `lakefile.*`, `lean-toolchain`) first so the 3 subfolders slot cleanly into `math0`'s exact layout!
   - Suggested clean subfolders (adapt to match existing `math0` `results/` conventions):
     - `results/daze-artifact3-exact/`
     - `results/daze-halflog-holonomy-lean/`
     - `results/holospheric-recursion-shots/`
4. **Sanitize & Verify EVERY File:**
   - **ZERO internal IDs** (`LPI-*`, `W18-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`) in committed files/READMEs/PR body!
   - **ZERO `/home/<user>` paths**, **ZERO secrets**, **WEIGHTS=0**, **ZERO bare `assert`s** in any Python verifier!
   - **Lean 4 Verification (serialized via `host_resource_guard.py --pool lean` if running `lake build`!):**
     Compile `DazeHintOperators.lean` with the repo's Lean 4 toolchain (`lake env lean` / `lake build`) AND verify **zero `sorry`, zero `axiom`, zero `admit`** + run `$HOME/.local/bin/leanchecker --fresh` (if configured in `lakefile`, or `lake env lean` standalone check confirming 0 axioms beyond standard Lean core!).
   - **Python Verifier `3× R4` Parity:** Run EVERY included Python verifier under `-I -B`, `-I -O -B`, and `-I -B -W error` (all 3 MUST exit `0` with identical pass counts!).
5. **Commit, Push & Open PR on `Foundation-0/math0`:**
   - Author/committer: `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Push `results/daze-and-holospheric-bundle` and open a crisp, honest PR on **`Foundation-0/math0`** (`gh pr create` — Law-4 scope tags, exact theorem/check counts, verification commands & outputs).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18GAP2_MATH0_PR.md` in strictly **`<= 18 lines`**: PR URL, branch, commit SHA, all 3 bundled folders & file counts, Lean 4 compile + axiom/sorry check result (`51` theorems), `3× R4` Python check results, and hygiene (`0` internal IDs, `0` `/home/`, `0` bare asserts, `0` private files).
