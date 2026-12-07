# Brief: `@ship-wave-c3` — Ship Sealed `PolymerLean` (`400` Decls, `0 P0 | 0 P1`) to `continuum#38`, `ground0#9` (**`4,666 -> 5,066` Decls!**), & `Moissanite-Labs/transverse-interp`

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `AGENTS.md` Rules 4, 11, 14, 15, 20).

## Sealed Source (DO NOT MUTATE `expedition/` TRACK FILES!)
- Source directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/`
- Blinded R2 Audit (`opencode / opencode-go/glm-5.3`): **`0 P0 | 0 P1 | 2 cosmetic P2`** (`9/9` R1 closed, `400/400` Pure-`Init` Lean 4.36.0 decls / `266` thms, `640/640` full-env `collectAxioms`, `18/18` live kernel pins, `4/4` sci + `28/28` neg R5).
- **Mandatory Clean-Export Strip on Staged Public Copy ONLY (NEVER edit `expedition/`!):**
  - Strip `PREREG_Q129_ARM4B_POLYMER.md`.
  - Clean the 2 tiny R2 P2 comment/label residuals in the staged copy of `verify_polymer_lean.py` (`"(S263 R2 pattern)"` comment at ~L1840 and `"Arm 4B"` labels at ~L2825,2834 -> neutral public wording, zero internal IDs!).
  - Re-run `python3 -I -B verify_polymer_lean.py --standalone --generate` + `3x -I --standalone --check --test` (`0` internal IDs, `audit-check --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import PolymerLean` PASS `0` findings!) on the staged public copy before pushing!

## Step 1: Full-Text `N0 -> N1` Prior-Art Verification (`Law 4`)
- Verify full-text prior art (Mathlib4, Lean 4 formalizations of belief-simplex variance regrouping, affine-bias ReLU/TopK dead-zone collapse, autoregressive multi-token prefix-KV bypass vs full-prefix patch equivalence, discrete `Z_8/Z_4/Z_2` periodic harmonic quantization warp) confirming no zero-Mathlib Pure-`Init` Lean 4.36.0 package covering these 400 declarations exists in prior art.
- Save full receipt to `$HOME/Projects/expedition/scratch/N1_PRIOR_ART_WAVE_C3.md` (matching `scratch/N1_PRIOR_ART_WAVE_C2.md`).

## Step 2: Public Repo Pre-Flight (`BypassSandbox: true`, STANDALONE `gh`/`git` commands ONLY — ZERO `&&`/`;`/`||`/`$(...)`!)
- Verify `isPrivate == false` and `code-scanning/default-setup` on `Foundation-0/continuum`, `Foundation-0/ground0`, and `Moissanite-Labs/transverse-interp`.
- Inspect `scratch/PR_WAVE_C1_RECEIPT.md` & `scratch/PR_WAVE_C2_RECEIPT.md` (`<=120L` slices) to match exact branch stacking, Layer 2/3 tags, 24-key schema, and `SHA256SUMS`!

## Step 3: Ship 3 Clean Public Updates
1. **`Foundation-0/continuum` (PR `#38`, matching `continuum#36/#37` convention):**
   - Add `packages/polymer-lean/` (`400` Pure-`Init` Lean 4.36.0 decls / `266` thms, `0` `.lake`/`__pycache__`/ELF/secrets/internal IDs). Verify CI passes green!
2. **`Foundation-0/ground0` (PR `#9`, stacked cleanly on `ground0#8` branch `06cf140f...`!):**
   - Register `polymer-lean` (`N1` tier, `+400` decls -> **`90` entries, `5,066` Pure-`Init` Lean 4.36.0 declarations!!**), linking to exact public `Foundation-0/continuum#38` commit SHA/URL.
   - Run `verify_ground0.py` `3x -I` (`100%` PASS, `0` findings) + regenerate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`), push, open PR `#9` against `ground0#8`'s branch, verify CI green!
3. **`Moissanite-Labs/transverse-interp`:**
   - Add `polymer-lean/` (`400` Pure-`Init` Lean 4.36.0 decls -> **`906`** Lean decls in repo!), update root `README.md` cleanly, verify CI passes green, and post a concise verified breakthrough update comment on `Moissanite-Labs/transverse-interp#1` (zero internal IDs/host paths/secrets!).

## Step 4: Receipts & Close (`SOP-17`)
- Confirm sealed `expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/` & parent `PREREG_Q129.md`/`PRIOR_ART` SHAs are UNCHANGED.
- Save full receipt to `$HOME/Projects/expedition/scratch/PR_WAVE_C3_RECEIPT.md` (`audit-check --safety-scan` PASS).
- Append a concise 1-entry receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Close cleanly: `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with `continuum#38`, `ground0#9` [`90` entries / `5,066` decls!], `transverse-interp` commit + CI statuses, receipt path + SHA-256) + `swarm_wait` in the same final turn.
