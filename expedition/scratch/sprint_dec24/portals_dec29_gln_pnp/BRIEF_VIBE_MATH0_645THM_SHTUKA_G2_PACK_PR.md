# Ship 645-Theorem Pure-`Init` Lean 4.33.1 Pack to `Foundation-0/math0` (SOP-11b Build-in-Public)

**Role:** Non-frontier packaging & PR shipping (`vibe mistral-5-0-flash`, Lean Pool 1/2).
**GPU is IDLE** (`nvidia-smi = 2 MiB`). You are authorized to run `lake build` and `leanchecker --fresh` in a lightweight `git worktree` (NEVER `git clone` — `/home` has 23G free!).

## Verified Source Files (ALL ALREADY PROVED ZERO-SORRY, ZERO-CUSTOM-AXIOM PURE-`Init` LEAN 4.33.1!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8_tariff_and_saturation/SharpTariffAndSaturation.lean` (`49` thms — sharp `72 -> 36 -> 63/2` arithmetic tensor complexity tariff & saturation)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/LogDetG2ConeUnification.lean` (`154` thms — SPD LogDet `H*=A^{-1}`, Lorentzian unbounded obstruction, compact Fano `G_2 <= SO(7)`, 3 exact counterexamples)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/ShtukaClassificationAndExtBlindness.lean` (`125` thms — complete `ShtukaCondition` classification over densely ordered Archimedean `Qpos` + block-parabolic `Ext`-blindness)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door13_sharp_abc_hall_cone/SharpEffectiveABCHallAndCone.lean` (`82` thms — sharp ABC `E_*(4)=95`, globally optimal `E=59`, two-sided Hall incl. noncoprime, height `10->3` tower collapse, 1-digit cone counterexample)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door14_split_g2_shtuka_tomography/SplitG2TorusShtukaTomography.lean` (`235` thms — Split-`G_2` rank-2 `Z^2` torus Shtukas, `D_6` Weyl group, `240` metric-identical 3-forms, exact minimum `15` cubic queries)

## Exact Step-by-Step Procedure (Zero Shortcuts!)
1. **Locate canonical local `Foundation-0/math0` checkout** (check `[REDACTED_SECRET:unix_home_path]/Projects/math0`, `[REDACTED_SECRET:unix_home_path]/Projects/Foundation-0/math0`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, etc. — NEVER clone a fresh copy!). Check `git remote -v` and `gh pr list -R Foundation-0/math0 --state open --limit 30` so we choose a clean, conflict-free subfolder & branch name (zero overlap with open PRs `#199`, `#301`, `#378`, `#447`, `#448`, etc.).
2. **Fetch `origin/main` and create a lightweight `git worktree`:**
   - Worktree path: `/tmp/wt_math0_shtuka_g2_645` (or `$HOME/.cache/wt_math0_shtuka_g2_645` if `/tmp` is small — check `df -h /tmp` first!).
   - Branch: `feat/shtuka-g2-tariff-abc-pure-init` off `origin/main`.
3. **Inspect `math0`'s existing layout, `lean-toolchain`, `lakefile.lean`/`lakefile.toml`, and recent merged PRs (e.g., `#447`/`#448` or `Math0/` directory layout)** to follow the repo's exact conventions (namespace hygiene, module registration, `README.md`, CI workflows).
4. **Place all 5 pure-`Init` Lean files cleanly** under an appropriate new module folder (e.g., `Math0/ShtukaGeometry/` or matching `math0`'s convention, plus a clean root importer module if `math0` uses one).
   - Check EVERY file for:
     - ZERO internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `Track S*`, `AUDIT-*`) in comments/docstrings/README!
     - ZERO `/home/<user>` host paths, ZERO secrets, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`!
     - If any source comment contains an internal ID (like `Door 7`, `Door 8A`, `Door 13`, `Door 14`, `Smith #5`, `LPI-*`), rewrite ONLY the comment text cleanly in plain mathematical language WITHOUT altering a single theorem statement or proof term!
5. **Compile & Kernel-Verify EVERY Module on `math0`'s Toolchain:**
   - Run `lake build` (with `-DwarningAsError=true` or `--wfail` if supported by `math0`'s Lean version) on all 5 new modules AND confirm `RC=0` with ZERO warnings and ZERO `sorry`!
   - Run `$HOME/.local/bin/leanchecker --fresh` (via `lake env $HOME/.local/bin/leanchecker --fresh <ModuleName>`) on all 5 new modules and record exact exit codes (`RC=0`)!
   - Verify exact `theorem` + `lemma` count and `#print axioms` cleanliness (only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` — ZERO custom axioms, ZERO `sorryAx`).
   - Run `aletheia` audit check if applicable (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ...` or standard safety grep checking zero host paths / zero internal IDs / zero secrets).
6. **Apply `apros` Skill Gate (SOP-24 MANDATORY!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the module `README.md` and the GitHub PR body!
   - Zero em dashes (`—`), zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`), zero `/home/<user>` paths, Raz's voice, concise factual prose.
   - Run `verify_apros_gate.py --dupes --strict` (locate via `$HOME/.agents/skills/apros` or `$HOME/.gemini/config/plugins/aletheia-research/scripts/`) on BOTH the new `README.md` and the drafted PR body file until **0/0 violations**!
7. **Push Branch & Open Public PR on `Foundation-0/math0` (`SOP-11b`):**
   - Stage ONLY the new module files + module README + lakefile registration (touch ZERO unrelated files!).
   - Commit cleanly, `git push -u origin feat/shtuka-g2-tariff-abc-pure-init`, and open PR with `gh pr create -R Foundation-0/math0 --base main ...`.
   - Record exact PR URL, commit SHA, branch name, module paths, exact compiled theorem counts, `leanchecker --fresh` exit codes, and `apros` `0/0` receipt!
8. **CLEAN TEARDOWN:**
   - Remove the temporary `git worktree` (`git worktree remove --force ...`) and verify zero leftover temp directories or `pycache`!
9. **Write Receipt:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/MATH0_645THM_PR_SHIPPED_RECEIPT.md`
