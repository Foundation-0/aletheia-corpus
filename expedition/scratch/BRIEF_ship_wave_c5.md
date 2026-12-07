# Brief: `@ship-wave-c5` — Ship Sealed `ISPPureInit` (`542` Decls, `0 P0 | 0 P1`) to `continuum#40` & `ground0#11` (**`5,501 -> 6,043` Decls — Breaking `6,000`!**)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `AGENTS.md` Rules 4, 11, 14, 15, 20).

## Sealed Source (DO NOT MUTATE `expedition/` TRACK FILES!)
- Source directory: `$HOME/Projects/expedition/track-s265-isp-pure-init/`
- Blinded R2 Audit (`muse / muse-wonder-full-1.0`): **`0 P0 | 0 P1 | 1 cosmetic P2`** (`7/7` R1 closed, `542/542` Pure-`Init` Lean 4.36.0 public decls / `376` thms, `906/906` full-env `collectAxioms`, `31/31` live kernel pins, `31/31` R5).
- **Clean Export Guard (on staged copy ONLY — NEVER edit `expedition/`!):**
  - Fix the single tiny cosmetic R2 `P2-1` prose count in the staged copy of `verify_isp_pure_init.py` (`26 negative = 30 total` at `:2644,2673` -> `27 negative = 31 total`) so `STAGE1_REPORT.md` matches the exact `31/31` R5 count!
  - Strip any internal IDs; run `--standalone --generate` + `3x -I --standalone --check --test` (`RC=0`, `0` internal IDs, `audit-check --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import ISPPureInit` PASS `0` findings!) on the staged public copy before pushing!

## Step 1: Full-Text `N0 -> N1` Prior-Art Verification (`Law 4`)
- Verify full-text prior art (Mathlib4, `anthropics/formal-math/isp-hilbert-spaces` [Lean `v4.34.1` + Mathlib + `Classical.choice`], Lean 4 invariant-subspace/Krylov/Jordan/Beurling-shift repos) confirming no zero-Mathlib, zero-`Classical.choice` Pure-`Init` Lean 4.36.0 package covering these 542 constructive finite-dim & `c_00(Q)` invariant-subspace/shift declarations exists in prior art.
- Save full receipt to `$HOME/Projects/expedition/scratch/N1_PRIOR_ART_WAVE_C5.md`.

## Step 2: Public Repo Pre-Flight (`BypassSandbox: true`, STANDALONE `gh`/`git` commands ONLY — ZERO `&&`/`;`/`||`/`$(...)`!)
- Verify `isPrivate == false` and `code-scanning/default-setup` on `Foundation-0/continuum` and `Foundation-0/ground0`.
- Inspect `scratch/PR_WAVE_C4_RECEIPT.md` (`<=120L` slice) to match `continuum#39` and `ground0#10` exact conventions, Layer 2/3 tags, 24-key schema, `SHA256SUMS`, and branch stacking!

## Step 3: Ship 2 Clean Public PRs
1. **`Foundation-0/continuum` (PR `#40`, matching `continuum#36..39` convention):**
   - Add `packages/isp-pure-init/` (`542` Pure-`Init` Lean 4.36.0 decls / `376` thms, `0` `.lake`/`__pycache__`/ELF/secrets/internal IDs). Verify CI passes green!
2. **`Foundation-0/ground0` (PR `#11`, stacked cleanly on `ground0#10` branch `a0516f15...`!):**
   - Register `isp-pure-init` (`N1` tier, `+542` decls -> **`92` entries, `6,043` Pure-`Init` Lean 4.36.0 declarations!!**), linking to exact public `Foundation-0/continuum#40` commit SHA/URL.
   - Run `verify_ground0.py` `3x -I` (`100%` PASS, `0` findings) + regenerate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`), push, open PR `#11` against `ground0#10`'s branch, verify CI passes green!

## Step 4: Receipts & Close (`SOP-17`)
- Confirm sealed `expedition/track-s265-isp-pure-init/` SHAs are UNCHANGED.
- Save full receipt to `$HOME/Projects/expedition/scratch/PR_WAVE_C5_RECEIPT.md` (`audit-check --safety-scan` PASS).
- Append a concise 1-entry receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Close cleanly: `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with `continuum#40`, `ground0#11` [`92` entries / `6,043` decls!], CI statuses, receipt path + SHA-256) + `swarm_wait` in the same final turn.
