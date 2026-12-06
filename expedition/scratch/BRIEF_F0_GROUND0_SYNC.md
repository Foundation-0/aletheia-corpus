# Worker Brief: `f0-ground0-sync` (Sync ALL Blinded-PASS Dec 5-6 Pure-`Init` Lean `4.36.0` Theorems -> `Foundation-0/ground0` + Check `math0#79/#80` Status)

**Mission:** PI reminder: **"all new lean theorems we write go into `foundation-0/ground0` remember! also waiting on that n1 math result to go on github so i can announce it, lmk!"**
1. Inspect **`Foundation-0/ground0`** on GitHub (`gh repo view Foundation-0/ground0 --json isPrivate,defaultBranchRef,url,description`, open PRs/issues, CodeQL default-setup `gh api repos/Foundation-0/ground0/code-scanning/default-setup --jq .state 2>/dev/null`). Clone/update `$HOME/Projects/ground0` if not present.
2. Also check live CI & mergeability of **`Foundation-0/math0#79`** and **`Foundation-0/math0#80`** (`N1` Find et al. Q1 **`|P|+|Q| = 148 < 154 < 157`**, `q = 149`) via `gh pr view 79 -R Foundation-0/math0 --json state,mergeable,statusCheckRollup` and `gh pr view 80 -R Foundation-0/math0 --json state,mergeable,statusCheckRollup` (DO NOT merge without checking branch rules / exact status; report live state clearly!).
3. Port ALL already **`BLINDED_PASS (0|0)`** Dec 5–6 Pure-`Init` Lean `4.36.0` theorem libraries we wrote (ZERO `HOLD_PRIVATE_TOS` Meta raw API files! ZERO un-audited `pc-wsc-v1`/`pc-wsc-seq` files yet until `council-pcwsc-final` clears!) cleanly into **`Foundation-0/ground0`** matching its exact existing layout, Lean toolchain (`4.36.0`), `lakefile`, and `VerifyAxioms` conventions!

**Blinded-PASS Source Modules to Mirror into `Foundation-0/ground0` (Read-Only from `studies/` — DO NOT mutate `studies/`!):**
Check which of these are NOT already in `Foundation-0/ground0` and port every missing one cleanly (avoid duplicating anything already on `ground0` `main`!):
1. **`SumOrGap154Tighten` (`306/306 []`, `N1` `|P|+|Q|=148 < 154`, `q=149`)** — `studies/f0-pure-math-frontier/`
2. **`SumOrGap` (`204`) + `UlasStern18` (`127`)** — `studies/dec05-sum-or-gap-lean/`
3. **`AlKashiIterativeCert` (`295/295 []`)** — `studies/f0-pure-math-frontier/`
4. **`IncentreCWCBridge` (`243/243 []`)** — `studies/f0-pure-math-frontier/`
5. **`OpenMathLifts` (`277/277 []`) + `ProbFormerShift` (`259/259 []`) + `WeightSpaceHolonomy` (`167/167 []`)** — `studies/astra_lean_sprint_dec05/`
6. **`WSCompilerCert` (`119/119 []`)** — `studies/astra-ws-sprint/w1_ws_compiler/`
7. **`CWCSiliQuantCert` (`162/162 []`) + `F4OctonionCert` (`168/168 []`) + `SSMLambda0Cert` (`101/101 []`)** — `studies/astra-ws-wave2/`
8. **`BF16BitPack` (`47`)** — `studies/uzu-feistel-had163-braid/`
9. **`ChantlessFeistelCert` (`142`) + `OrthGateWhiteCert` (`148`)** — `studies/astra-braid-wave3/`
10. **`MLASpecObstructionCert` (`190`) + `PRCollapseWhiteningCert` (`264`)** — `studies/astra-ws-wave4/`
11. **`DAGGuardCert` (`118/118 []`) + `SWAYaRNQKNormCert` (`180`)** — `studies/astra-dag-aion/`
*(Total = up to `3,317` blinded-PASS Pure-`Init` Lean `4.36.0` theorems! If `ground0` has size/CI per-PR limits or modular package structure, shard cleanly or group cleanly into a well-structured package tree that builds fast with `0` warnings and `leanchecker --fresh RC=0`!)*

**Read Profiles & Mandatory `apros` Skill First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (**MANDATORY `SOP-24` on ALL repo docs, PR description, and Breakthrough Tracker issue!**)

## Strict Hygiene, Verification & Publishing Gates
- **NEVER run unbounded `grep -R`**.
- **ZERO `HOLD_PRIVATE_TOS` Meta API outputs!** ONLY our own Devin/human-authored blinded-PASS Lean `4.36.0` theorems listed above!
- **ZERO internal IDs anywhere in `Foundation-0/ground0`:** NO `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`, `/home/<user>`, vendor/model/CLI names!
- Create clean branch `feat/dec05-06-pure-init-wave` off up-to-date `main` (NEVER force-push `main`).
- Verify EVERY newly added module inside `$HOME/Projects/ground0`:
  1. `lake build` (`RC=0`, `0` warnings!)
  2. Live `#print axioms` / `VerifyAxioms` confirming Pure-`Init` (`0` disallowed axioms, `0` `sorry`/`admit`)
  3. `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on EVERY compiled `.olean`!
  4. Remove `.lake/` & `__pycache__/` (`0 .lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`).
  5. `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/ground0" --safety-scan --include-host-hygiene` (or on all newly added paths if `ground0` is huge -> `PASS`, `0` leaks!).
- Push branch & open crisp **`apros`-crafted PR (`[BLINDED PASS]`)** on **`Foundation-0/ground0`** + update/open **`Foundation-0/ground0` Breakthrough Tracker issue (`SOP-15`)** highlighting the **`N1` `|P|+|Q| = 148 < 154 < 157` (`q = 149`)** record prominently!
- Save receipt to `$HOME/Projects/expedition/scratch/F0_GROUND0_SYNC_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, `Foundation-0/ground0` visibility + PR URL + tracker URL, total Lean theorems added & `leanchecker --fresh RC=0` count, `math0#79/#80` live CI/mergeable status, `audit-check PASS`, commit SHA, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
