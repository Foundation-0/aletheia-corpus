# Blinded Pre-Submit Audit R2 (`SOP-11` / `SOP-23` / `SOP-24`): `79jke/radius-three-parity` Fork PR (`Alternating` + 4th Rule `R3 = J^{21}`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `ship-radius3-pr` (`#6636`, closing R1 `P1-1` from `AUDIT_RADIUS3_PR_R1_DEC05.md` [`sha256:385ece13e1923737c4096f91636c6d03a095a308d9c2fe744171980a5932dbe9`], `apros` external writing pass, blinded 2-architecture Tier-P1 R2 delta confirmation on `ahrazzle/radius-three-parity @ 8c2661929b5494a979aa2356872c4c956c1ad80b`, pure Lean 4 / math non-RL domain, isolated RO snapshot `$HOME/.cache/aletheia-snaps/radius3_pr_r2_audit/` deleted post-verdict `SNAP_GONE=1`).
- **Final Pre-Submit Verdict:** **`PASS`** — **`P0: 0 | P1: 0 | P2: 2`** (minor non-blocking wording nits only; **0** blockers, **0** internal leaks, ready for `gh pr create` on `79jke/radius-three-parity`).
- **Audited Targets (Lean Commit `8c266192` Untouched):**
  1. **Fork Branch (Unchanged from R1):** `ahrazzle/radius-three-parity @ fix/kernel-alternating-and-fourth-rule` (`8c2661929b5494a979aa2356872c4c956c1ad80b`) vs `79jke/radius-three-parity @ main` (`5cca0557a2e932dde80534dd6ba2b028c193719d`) — `4` files changed (`+905/-3`): `RadiusThreeParity/Alternating.lean`, `RadiusThreeParity/FourRuleSwitching.lean`, `RadiusThreeParity/Theorem.lean`, `lakefile.toml`; `lean-toolchain` (`leanprover/lean4:v4.19.0`), `README.md`, and `paper/*` untouched.
  2. **Final PR Draft (`apros`):** `$HOME/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (`sha256:1cc9cf3c3f941ab8546ceeeff565ad08ce2a0cf82aea9eac9d7b9d2c96bb71a0`).
  3. **Final PR Body (`gh pr create --body-file`):** `$HOME/Projects/expedition/scratch/PR_BODY_RADIUS3_FINAL.md` (`sha256:4abbd14cfd22955b1ffdd016f164d6057e83ae5d259f45a8feb491a36aa907eb`, `6,685 B`, `42 L` — byte-identical to `PR_DRAFT_RADIUS3_PARITY.md` after `# PR Body\n\n`).
  4. **Verbatim Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_RADIUS3_PR_R2_CRITIQUES.md` (`sha256:f86b9e879c6229cddc058cfd273256912da3b62faeed8a59c376106cb8bde826`).

---

## 1. R1 `P1-1` & Prose `P2` Closure Summary

1. **R1 `P1-1` (CLOSED):**
   - Removed the unattached `L <= 25` (`33,554,432` states) / external simulation claim completely from `## Verification`, leaving only claims directly proved in the PR's Lean files and verified by `lake build`, `lake env lean -DwarningAsError=true`, and `#print axioms`.
   - Corrected the four-rule alternating-word vanishing bound to the exact proved piecewise statement (`alternatingWords_vanish`, `alt6_not_short_odd`, `combAnchor_not_odd`): **`0` steps for odd $L \le 5$**, and **at most $(L - 3)/2$ steps for odd $L \ge 7$** (`L <= max 5 (2 * t + 3)`), tightening `max 0 (L - 5)` (`ParityRule.agrees_after`, untouched) for every odd $L \ge 9$.
2. **R1 Prose `P2`s & Follow-Up Polish (CLOSED):**
   - Disclosed all 4 changed files accurately (`lakefile.toml` `roots` registration, `Theorem.lean` import and `run_cmd` axiom-check extension, zero signature/theorem-statement edits).
   - Clarified `ParityRule.inequivalent` already used `decide` (`[propext]`) and separated `Theorem.lean`'s `5`-target `run_cmd` subset guard from `#print axioms` across all `15` public `ParityRule`/`ParityRule4` switching theorems and `4` exported `Theorem.lean` theorems.
   - Mapped `R0`–`R3` (`original`, `erase42`, `eraseBoth`, `erase21`), framed `erase21_nonExpanding_witness` without a universal-negative overclaim (`53` at bit offset `4` / MSB position `3`, `43` at bit offset `1` / MSB position `6`), defined `seedPos = 1` vs `2` (`seedPos + 2`), stated `CombAnchor` parameter `k = t - 1`, and dropped local wall-clock seconds from `## Verification`.

---

## 2. External Cross-Family Tier-P1 R2 Panel (`select_pareto_model.py --task delta_audit --domain lean_c`)

| Stage | CLI / Model | Flags & Isolation | Telemetry | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **R2 (Initial)** | `hermes` `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --scope pure-lean --timeout 420` (`chmod -R a-w ro/`, `PYTHONDONTWRITEBYTECODE=1`) | `rc=0`, `213.3s` | **`PASS` (`0\|0\|2`)** |
| **R2 (Initial)** | `claude` `claude-sonnet-5-5` | `ext_worker_run.py --cli claude --read-only --thinking low --model claude-sonnet-5-5 --scope pure-lean --timeout 420` (`--tools Read,Grep,Glob --max-turns 24 --no-session-persistence`) | `rc=0`, `84.1s` | **`PASS` (`0\|0\|4`)** |
| **R2b (Polished Body)** | `hermes` `deepseek/deepseek-v4.1-flash-1017` | Same RO snapshot (`MANIFEST.sha256` `8/8 OK`, `PROMPT_R2B.md` `BLINDNESS_SCAN=CLEAN`), `--timeout 300` | `rc=0`, `92.0s` | **`PASS` (`0\|0\|0`)** |
| **R2b (Polished Body)** | `claude` `claude-sonnet-5-5` | Same RO snapshot (`MANIFEST.sha256` `8/8 OK`, `PROMPT_R2B.md` `BLINDNESS_SCAN=CLEAN`), `--timeout 300` | `rc=0`, `53.7s` | **`PASS` (`0\|0\|2`)** |

Non-blocking R2b `claude-sonnet-5-5` `P2` notes (neither affects soundness or truthfulness): (1) "`lake build` ... `0` warnings" relies on `RC=0` across `-DwarningAsError=true` runs on the three modified/added Lean modules plus `Build completed successfully`; (2) phrasing "`radiusThreeSolvesParity` ... depend on `Lean.ofReduceBool` and `Classical.choice` through the upstream `radiusThreeSolvesParity` theorem" is slightly self-referential for `radiusThreeSolvesParity` itself.

---

## 3. Host Verification & Hygiene Matrix (`2026-12-05`)

- **Lean `v4.19.0` Re-Check (`/tmp/work_radius3_parity @ 8c266192`, `git status` clean):**
  - `lake build`: `Build completed successfully`, `RC=0`.
  - `lake env lean -DwarningAsError=true RadiusThreeParity/Alternating.lean`: `RC=0`, `0` warnings (`2.261s` real).
  - `lake env lean -DwarningAsError=true RadiusThreeParity/FourRuleSwitching.lean`: `RC=0`, `0` warnings (`5.096s` real).
  - `lake env lean -DwarningAsError=true RadiusThreeParity/Theorem.lean`: `RC=0`, `0` warnings (`2.872s` real).
  - `19`-decl `#print axioms`: all `4` `[propext]` (`ParityRule.inequivalent`, `ParityRule4.ofParityRule_update`, `ParityRule4.inequivalent`, `ParityRule4.erase21_nonExpanding_witness`), `11` `[propext, Quot.sound]`, `4` `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.
- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `PR_DRAFT_RADIUS3_PARITY.md`: **`PASS`** (`0` findings, `0` leaks, `0` path findings).
  - `PR_BODY_RADIUS3_FINAL.md`: **`PASS`** (`0` findings, `0` leaks, `0` path findings).
  - `BLIND_AUDIT_RADIUS3_PR_R2_CRITIQUES.md`: **`PASS`** (`0` findings, `0` leaks, `0` path findings).
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/radius3_pr_r2_audit/` deleted (`SNAP_GONE=1`).
