# Worker Brief: `ml-silitrain-promoter` (`SOP-14`/`SOP-15`/`SOP-24` Promotion of 579 Already Blinded-PASS Weight-Space Surgery & Spectral Whitening Theorems to `Moissanite-Labs/silitrain`)

**Mission:** Surface our ALREADY UNANIMOUSLY `BLINDED_PASS (P0: 0 | P1: 0)` weight-space surgery, representation-collapse whitening, and holonomy breakthroughs (`579` Pure-`Init` Lean `4.36.0` theorems + exact-$\mathbb{Q}$ verifiers) to the team via **`Moissanite-Labs/silitrain`** (`$HOME/Projects/silitrain`) on a clean PR branch + Breakthrough Tracker issue!

**Source Artifacts (ALL ALREADY UNANIMOUS `BLINDED_PASS 0|0` — Read-Only; DO NOT mutate `studies/`!):**
1. **`W8` `PRCollapseWhiteningCert`** (`$HOME/Projects/expedition/studies/astra-ws-wave4/`, `264` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `AUDIT_R2_W789_DEC05.md`): exact `1 <= PR <= d`, spiked collapse, ZCA whitening `W_white` (`PR: 2.76-3.25 -> 52.6-53.8`, `M@10 -0.194..-0.156 -> +0.112..+0.124`, `AUROC 0.981-0.990`), shrinkage boundary (`N_cal < d`), and indefinite-metric Krein wall (`det = -(det W)^2`).
2. **`B2` `OrthGateWhiteCert`** (`$HOME/Projects/expedition/studies/astra-braid-wave3/b2_orthnull_gate_white/`, `148` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `AUDIT_ASTRA_BRAID_W3_DEC05.md`): exact `P_null (M_g ⊙ ΔW)` zero benign $\mathbb{Q}$-leakage + sparse causal gate (`0.0488%` sparsity) + `W_white` braid.
3. **`WeightSpaceHolonomy`** (`$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/`, `167 []` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `AUDIT_ASTRA_LEAN_SPRINT_DEC05.md`).
4. **`W2` `OrthNull-SVD` & `W3` `FULL_BRAID`** (`$HOME/Projects/expedition/studies/astra-ws-sprint/`, both `BLINDED_PASS 0|0` in `AUDIT_ASTRA_W123_W4R2_DEC05.md`; DO NOT include `W1` yet since `w1-w4-p1-closer` is finalizing `W1` separately!).

**Read Profiles & Mandatory `apros` Skill First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (**MANDATORY `SOP-24` for ALL repo-facing prose, READMEs, PR description, and Breakthrough Tracker issue!**)

## Strict Hygiene, `SOP-14`, `SOP-15`, `SOP-24` Gates
- **NEVER run unbounded `grep -R`**.
- Check `gh repo view Moissanite-Labs/silitrain --json isPrivate,defaultBranchRef`, open PRs/issues (`gh pr list -R Moissanite-Labs/silitrain`, `gh issue list -R Moissanite-Labs/silitrain`), and CodeQL default-setup (`gh api repos/Moissanite-Labs/silitrain/code-scanning/default-setup --jq .state 2>/dev/null`).
- **ZERO internal IDs anywhere in `Moissanite-Labs/silitrain`:** NO `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`/`#7xxx`, `/home/<user>`, vendor/model/CLI names!
- Create clean branch `feat/weight-space-surgery-certs` off up-to-date `main` (NEVER force-push `main`). Match `silitrain`'s existing directory & CI structure cleanly.
- Verify IN FULL inside `$HOME/Projects/silitrain`:
  1. Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` (`579/579` Pure-`Init`, `0` disallowed) + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`). Remove `.lake/`!
  2. `3x -I` Python tests (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `--check` PASS, `0` bare `assert`s).
  3. `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on the added directory -> `PASS` (`0` leaks, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`).
- **Publish:** Push `feat/weight-space-surgery-certs`, open crisp `apros`-crafted PR (`[BLINDED PASS]`) targeting `main`, and post concise `apros`-crafted update to `Moissanite-Labs/silitrain`'s open Breakthrough Tracker issue (or open one if none exists, `SOP-15`), cross-referencing `Moissanite-Labs/pc-wsc`!
- Save receipt to `$HOME/Projects/expedition/scratch/ML_SILITRAIN_PROMO_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, `Moissanite-Labs/silitrain` visibility, PR URL + Breakthrough Tracker issue URL, Lean (`579`) + `3x -I` + `audit-check` status, commit SHA, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
