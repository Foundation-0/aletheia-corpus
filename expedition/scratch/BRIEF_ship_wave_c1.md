# Brief: `@ship-wave-c1` — Ship Sealed `S262` (`152` Decls) + `S261 Arm 4` (`315` Decls) to `continuum`, `ground0` Wave C1 (`3,693 -> 4,160`), & `Moissanite-Labs/transverse-interp`

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `AGENTS.md` Rules 4, 11, 14, 15, 20).

## Sealed Sources (DO NOT MUTATE `expedition/` TRACK FILES!)
1. **`S261 Arm 4` (`GLGaugeTheory`, `315` Pure-`Init` Lean 4.36.0 decls — `qwen4-max` R3 PASS `0 P0 | 0 P1 | 4 P2`):**
   - Source: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4_gl_gauge_theory/`
   - **Per `R3-P2-04`:** Strip `PREREG_Q129_ARM4_GL.md` and verify ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`) in the exported public copy; verify `python3 -I -B verify_gl_gauge.py --standalone --check --test` passes cleanly (`RC=0`) on the exported standalone copy!
2. **`S262` (`sm86-workqueue-verifier`, `152` Pure-`Init` Lean 4.36.0 decls + `sm_86` SASS auditor — `mistral-large-4-0` R2 PASS `0 P0 | 0 P1 | 1 P2`):**
   - Source: `$HOME/Projects/expedition/track-s262-sass-everystate-verifier/`
   - Strip any internal prereg/expedition IDs from public README/prose while keeping all Lean proofs, verifier, tests, and honest scope intact; verify `3x -I --check --test` passes cleanly on the exported public copy!

## Step 1: Full-Text `N0 -> N1` Prior-Art Verification (`Law 4`)
- Search/verify full-text prior art (Mathlib4, Lean 4 Formalized ML/Gauge/Hankel/Walsh/GPU Work-Queue repos, `tobi/dgx-station-autoresearch`, `arXiv:2602.15029v3`, `simplex-safety/character-counts`) confirming neither the Pure-`Init` Lean 4.36.0 zero-Mathlib `GLGaugeTheory` (`315` decls) nor `S262WorkQueue` (`152` decls + `sm_86` SASS auditor) exists in Lean 4 / Mathlib4 prior art.
- Save full receipt to `$HOME/Projects/expedition/scratch/N1_PRIOR_ART_WAVE_C1.md` (following exact pattern of `scratch/N1_PRIOR_ART_WAVE_B2.md`).

## Step 2: Public Repo Hygiene & Pre-Flight (`BypassSandbox: true`, STANDALONE `gh`/`git` commands ONLY — ZERO `&&`/`;`/`||`/`$(...)`!)
- Verify `isPrivate == false` and check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state` on:
  - `Foundation-0/continuum`
  - `Foundation-0/ground0`
  - `Moissanite-Labs/transverse-interp`
  (Omit duplicate `codeql.yml` whenever `default-setup == "configured"`!)
- Inspect existing PRs (`continuum#33/#34/#35`, `ground0#4/#5/#6`) and `scratch/PR_WAVE_B2_RECEIPT.md` so naming, directory structure, `ground0` 24-key schema, `SHA256SUMS`, and branch stacking are 100% consistent!

## Step 3: Ship 3 Clean Public Updates
1. **`Foundation-0/continuum` (new PR, clean branch off `main` or stacked cleanly — match `continuum#34/#35` convention):**
   - Add `gl-gauge-theory/` (`315` decls) and `sm86-workqueue-verifier/` (`152` decls) with Lean 4.36.0 CI / standalone verifiers green, `0` `.lake`/`__pycache__`/ELF/secrets/internal IDs.
   - Verify `audit-check --safety-scan --include-host-hygiene` PASS on every added directory before push!
2. **`Foundation-0/ground0` (new PR stacked cleanly on `ground0#6` branch — check local `$HOME/Projects/expedition/publish/ground0`!):**
   - Register BOTH new entries (`N1` tier, `315 + 152 = +467` decls -> **`88` entries, `4,160` Pure-`Init` Lean 4.36.0 decls**!), linking to the exact public `Foundation-0/continuum` PR/commit URLs & SHAs.
   - Run `ground0`'s full verification suite + regenerate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`) -> `100%` PASS!
3. **`Moissanite-Labs/transverse-interp`:**
   - Add `gl-gauge-theory/` (`315` Pure-`Init` Lean 4.36.0 decls — check MIT vs Apache-2.0 compatibility cleanly in `gl-gauge-theory/LICENSE` and root `README.md`, zero internal IDs, standalone verifier green, CI green!).
   - Push to `main` (or open & check CI on a clean PR if protected — verify CI passes!), and post a concise verified breakthrough update comment on `Moissanite-Labs/transverse-interp#1` (zero internal IDs/host paths/secrets!).

## Step 4: Receipts & Close (`SOP-17`)
- Save full receipt (all PR URLs, commit SHAs, CI statuses, `ground0` entry/decl totals, `audit-check` PASS) to `$HOME/Projects/expedition/scratch/PR_WAVE_C1_RECEIPT.md`.
- Append a concise 1-entry receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Close cleanly: `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with all URLs/SHAs/CI/totals + receipt paths & SHA-256) + `swarm_wait` in the same final turn.
