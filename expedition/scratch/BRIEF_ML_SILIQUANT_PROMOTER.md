# Worker Brief: `ml-siliquant-promoter` (`SOP-14`/`SOP-15`/`SOP-24` Promotion of Blinded-PASS `D1_no_diag` Feistel-Had16.3 + `B1` $\rho^*$ Crossover to `Moissanite-Labs/siliquant`)

**Mission:** Surface our ALREADY UNANIMOUSLY `BLINDED_PASS (P0: 0 | P1: 0)` quantization breakthroughs (`uzu-feistel-had163-braid` + `B1` `ChantlessFeistelCert`) to the team via **`Moissanite-Labs/siliquant`** (`$HOME/Projects/siliquant`) on a clean PR branch + Breakthrough Tracker issue!

**Source Artifacts (ALL ALREADY `BLINDED_PASS 0|0` — Read-Only; DO NOT mutate `studies/`!):**
1. **`uzu-feistel-had163-braid`** (`$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/`, unanimous `BLINDED_PASS 0|0` in `verification/reports/AUDIT_UZU_FEISTEL_BRAID_R2_DEC05.md`):
   - `BF16BitPack.lean` (`47/47` Pure-`Init` Lean `4.36.0`: tight `biased_weights <= 109`, BF16 `|0x4300` exact iff `x <= 128`, FP16 `|0x6400` iff `x <= 1023`).
   - Zero-extra-bit `D1_no_diag` (`Had.16.3 + ActGram-EF + Feistel`, `effective_bpw == B`): `+7.15/+4.70/+1.76 dB` HT vs baseline, `25.34/30.15/33.06 dB` `EKA-1`, `1.0121x` C11 `-O2` (ASan/UBSan `-pedantic-errors RC=0`).
2. **`B1` `ChantlessFeistelCert`** (`$HOME/Projects/expedition/studies/astra-braid-wave3/b1_chantless_feistel/`, `142` Pure-`Init` Lean `4.36.0`, unanimous `BLINDED_PASS 0|0` in `verification/reports/AUDIT_ASTRA_BRAID_W3_DEC05.md`):
   - Exact analytic MoE prune-vs-Feistel crossover $\rho^* = (a_{\text{lo}} - a_{\text{hi}})/(1 - a_{\text{lo}})$, rescuing `91/91` switch experts from `0 dB` to `+5.435 dB`!

**Read Profiles & Mandatory `apros` Skill First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (**MANDATORY `SOP-24` for ALL repo-facing prose, READMEs, PR description, and Breakthrough Tracker issue!**)

## Strict Hygiene, `SOP-14`, `SOP-15`, `SOP-24` Gates
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`.
- Check `gh repo view Moissanite-Labs/siliquant --json isPrivate,defaultBranchRef`, open PRs/issues (`gh pr list -R Moissanite-Labs/siliquant`, `gh issue list -R Moissanite-Labs/siliquant`), and CodeQL default-setup (`gh api repos/Moissanite-Labs/siliquant/code-scanning/default-setup --jq .state 2>/dev/null`).
- **ZERO internal IDs anywhere in `Moissanite-Labs/siliquant`:** NO `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `/home/<user>`, vendor/model/CLI names! Also respect clean-room attribution (`trymirai/uzu` MIT & `DeusExperiments/chantless` Apache-2.0 — cite cleanly without copying unlicensed code!).
- Create a clean branch `feat/feistel-had163-rho-star` off up-to-date `main` (NEVER force-push `main`).
- Port cleanly into `Moissanite-Labs/siliquant`'s existing structure (e.g., `studies/feistel-had163-rho-star/` or matching existing `siliquant` layout — inspect `ls -1 "$HOME/Projects/siliquant"` first!).
- Verify IN FULL inside `$HOME/Projects/siliquant`:
  1. C11 kernel compiles cleanly (`-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors`) AND passes ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `stderr == ""`, delete ELF binaries before commit!).
  2. `3x -I` Python tests (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `--check` PASS).
  3. Isolated `lake build` (`0` warnings) + live `#print axioms` + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on both `BF16BitPack.lean` (`47/47`) and `ChantlessFeistelCert.lean` (`142/142`) = **`189` Pure-`Init` Lean `4.36.0` theorems**! Remove `.lake/` and `__pycache__/`!
  4. `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on the added directory -> `PASS` (`0` leaks, `ELF=0`, `PYCACHE=0`, `0 .lake/`, `WEIGHTS=0`).
- **Publish (`SOP-11b` / `SOP-14` / `SOP-15`):**
  - Push branch `feat/feistel-had163-rho-star` and open a crisp, `apros`-crafted PR targeting `main` (both modules ALREADY hold unanimous `BLINDED_PASS 0|0`!).
  - Post a concise, `apros`-crafted update to `Moissanite-Labs/siliquant`'s open Breakthrough Tracker issue (or open one if none exists, `SOP-15`), cross-referencing `Moissanite-Labs/pc-wsc` as the downstream proof-carrying weight compiler!
- Save receipt to `$HOME/Projects/expedition/scratch/ML_SILIQUANT_PROMO_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, `Moissanite-Labs/siliquant` visibility, PR URL + Breakthrough Tracker issue URL, Lean (`189`) + C11 ASan/UBSan + `3x -I` + `audit-check` status, commit SHA, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
