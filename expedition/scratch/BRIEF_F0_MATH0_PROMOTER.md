# Worker Brief: `f0-math0-promoter` (`SOP-14`/`SOP-15`/`SOP-24` Promotion of 776 Already Blinded-PASS Pure-`Init` Math Theorems to `Foundation-0/math0`)

**Mission:** Surface **`776` ALREADY UNANIMOUSLY `BLINDED_PASS (P0: 0 | P1: 0)` Pure-`Init` Lean `4.36.0` pure-math theorems** (zero ML!) to the team via **`Foundation-0/math0`** (`$HOME/Projects/math0`) on a clean PR branch + Breakthrough Tracker issue!

**Source Artifacts (ALL ALREADY `BLINDED_PASS 0|0` — Read-Only; DO NOT mutate `studies/`!):**
1. **`dec05-sum-or-gap-lean`** (`$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/`, `331/331` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `verification/reports/AUDIT_ASTRA_SUM_OR_GAP_DEC05.md`):
   - `SumOrGap.lean` (`204` thms, genuine **`N1` tightening `|P|=89, |Q|=65, |P|+|Q| = 154 < 157`** on Find et al. Q1 `arXiv:1304.0513` for all prime `q >= 154`) + `UlasStern18.lean` (`127` thms, `forall n >= 4` + sharp `n=3`).
2. **`OpenMathLifts.lean`** (`$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/`, `277/277 []` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `verification/reports/AUDIT_ASTRA_LEAN_SPRINT_DEC05.md`).
3. **`W5` `F4OctonionCert.lean`** (`$HOME/Projects/expedition/studies/astra-ws-wave2/w5_f4_octonion/`, `168/168 []` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `verification/reports/AUDIT_ASTRA_WS_WAVE2_DEC05.md`).

**Read Profiles & Mandatory `apros` Skill First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (**MANDATORY `SOP-24` for ALL repo-facing prose, READMEs, PR description, and Breakthrough Tracker issue!**)

## Strict Hygiene, `SOP-14`, `SOP-15`, `SOP-24` Gates
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`.
- Check `gh repo view Foundation-0/math0 --json isPrivate,defaultBranchRef` AND `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (`SOP-14`).
- Check `git -C "$HOME/Projects/math0" status` & open PRs/issues (`gh pr list -R Foundation-0/math0`, `gh issue list -R Foundation-0/math0`) BEFORE editing!
- **ZERO internal IDs anywhere in `Foundation-0/math0`:** NO `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `/home/<user>`, vendor/model/CLI names, or draft notes!
- Match `Foundation-0/math0`'s exact existing package layout (`packages/`, `VerifyAxioms`, `lakefile.toml`/`.lean`, CI scripts).
- Create a clean branch `feat/dec05-pure-init-breakthroughs` off up-to-date `main` (NEVER force-push `main`).
- Port the 3 packages cleanly into `Foundation-0/math0` (along with their exact-$\mathbb{Q}$ Python verifiers/tests if appropriate for `math0`'s layout, stripping any internal paths/IDs cleanly!).
- Verify IN FULL inside `$HOME/Projects/math0`:
  1. `lake build` (`RC=0`, `0` warnings) -> verify ALL `776` ported + `127` existing public declarations pass `VerifyAxioms` (0 disallowed axioms, 0 `sorry`/`admit`) AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!
  2. Clean `.lake/` and `__pycache__/` (`0 .lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`).
  3. Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/math0" --safety-scan --include-host-hygiene` (`PASS`, `0` findings!).
- **Publish (`SOP-11b` / `SOP-14` / `SOP-15`):**
  - Because ALL `776` theorems ALREADY hold unanimous `BLINDED_PASS (0|0)` + your fresh `apros` pass + `leanchecker --fresh RC=0` + `audit-check PASS`, push branch `feat/dec05-pure-init-breakthroughs` to `Foundation-0/math0` and open a crisp, `apros`-crafted PR targeting `main`! (Tag `[BLINDED PASS]` if `isPrivate==false`, or `[BLINDED PASS]` on private too!)
  - Post a concise, `apros`-crafted update to `Foundation-0/math0`'s open Breakthrough Tracker issue (or open one if none exists, `SOP-15`), linking the PR and stating exact Law-4 scope & `N1` (`|P|+|Q|=154 < 157`) provenance honestly!
- Save receipt to `$HOME/Projects/expedition/scratch/F0_MATH0_PROMO_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, `Foundation-0/math0` visibility, PR URL + Breakthrough Tracker issue URL, total Lean theorem count + `leanchecker --fresh RC=0`, `audit-check` status, commit SHA, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
