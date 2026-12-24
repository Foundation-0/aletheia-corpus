# Brief: `wave6-pr-publisher` — Rolling Continuous GitHub PR Wave 6 (`funi-floors`, `siliquant` Wave 3T, `ground0` Wave 3 `+810 []` Lean, & `1337isnot1337/solved-conjectures` Contributing PR)

Load `$HOME/.gemini/config/skills/apros/SKILL.md` (and `references/source-examples.md`) FIRST. Every PR title, PR body, commit message, and public doc MUST be written in Raz's voice (`apros`, direct technical cadence, honest negative results & scope, ZERO stock intros, ZERO internal IDs like `Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`/`Wave 3*`/`#7xxx`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names, ZERO secrets, ZERO model weights).

Check `gh auth status` first (push via active `orda-aska` account; NEVER push to `main` on our org repos, ALWAYS branch-protected PRs, NEVER create new org repos here — we will publish new repos in a dedicated step). Run `git push` and `gh` commands standalone (no chained `&&`/`;`). Do NOT run `lake build` or `leanchecker` here (`0` Lean builds — all Lean packages are already verified!). Keep context `<300K`.

## 4 Deliverables (Execute in Order)

1. **Open PR on `aska-physical/funi-floors` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3u-funi-floors` @ `6e40943913d8`, branch `feat/checkerboard-seismic-cert` → `main`):**
   - Advances open issues `#1`, `#2`, and `#7`. Confirm `gh pr list -R aska-physical/funi-floors` has `0` overlap.
   - Verify clean hygiene (`0` host paths, `0` internal IDs, `0` secrets, `0` bare asserts), run `aletheia audit-check` on changed files + confirm `SHA256SUMS` `34/34` & quick test check, push branch `feat/checkerboard-seismic-cert`, open clean `apros` PR targeting `main` (honestly noting joints, anchors, panels, fire spray, and moulds `#3–#6` remain physically untested).

2. **Open PR on `Moissanite-Labs/siliquant` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3t-e8-2bpw-wall` @ `07f8fbd8e45e` — `SmolLM2-135M` 2.05–2.50 bpw Shifted-`E8` Group-64/32 Distilled Quantizer + C11 AVX-512 VNNI Engine):**
   - Clone `Moissanite-Labs/siliquant` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_siliquant_w3t` (`rm -rf` first). Check `gh pr list -R Moissanite-Labs/siliquant` (`#143..#147` open — place cleanly in an orthogonal directory `studies/smollm2_e8_2bpw/` so ZERO conflict with ANY open PR!).
   - Verify `WEIGHTS=0` (ZERO `.safetensors`/`.bin`/`.gguf` files!), scrub any internal labels (`Wave 3T`, `Wave 3I`, `SOP-*`, `[REDACTED_SECRET:unix_home_path]`) in copied prose/headers to clean neutral titles, run `aletheia audit-check` + quick C11/Python smoke test, push branch `feat/smollm2-e8-2bpw-distilled-vnni`, open clean `apros` PR targeting `main` (honestly citing BOTH the wins — `87.67 PPL` at `2.25 bpw` / `82.12 PPL` at `2.50 bpw`, `103×`/`110×` better than `Q2_K`, `552.9 tok/s` `4T` linear, `0-ULP`, `28/28` mutants — AND the honest limits: still `2.17×` FP32 above `55 PPL`, `down_proj` alone adds `0.445` nats, and `INT2 WS` still leads `8T` full tok/s).

3. **Open `Foundation-0/ground0` Theorem Accrual Wave 3 PR (`feat/theorem-accrual-wave3-bedrock-600cell` → `main`):**
   - Check `gh pr view 30 -R Foundation-0/ground0 --json state,statusCheckRollup` and note `#30`'s CI status in your receipt.
   - Clone `Foundation-0/ground0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_ground0_wave3` (`rm -rf` first), branch `feat/theorem-accrual-wave3-bedrock-600cell` off `main` (ZERO file-path collisions with `#29` or `#30` except standard `SHA256SUMS`!).
   - Accrue TWO MORE verified Pure-`Init` Lean `4.36.0` packages (**`+810 []`-axiom theorems!** NO `lake build` needed — copy verified `.lean` + `lakefile.*` + `lean-toolchain` + `ground0` manifests cleanly and scrub any internal IDs/host paths!):
     a. **`BedrockTheorems`** (`694/694 []` compiled / `543` public Pure-`Init` Lean `4.36.0` theorems, `0/575` unused Prop binders, `leanchecker --fresh RC=0`, from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3s-why-bedrock-lean4` @ `57a59055c510`),
     b. **`SphereCoveringS3` / `HoneCore`** (`116/116 []` Pure-`Init` Lean `4.36.0` theorems, `leanchecker --fresh RC=0`, from `Moissanite-Labs/hone#7` @ `4f0c49a068d0` — fetch from GitHub or inspect `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/` read-only!),
     plus clean `theorems/` dossiers for `SmolLM2-135M` Voronoi/`down_proj` obstruction (`07f8fbd8e45e`) and `funi-floors` exact checkerboard/drift switches (`6e40943913d8`)!
   - Run `python3 -I -B scripts/verify_ground0.py`, `python3 -I -B scripts/verify_lean_packages.py`, and `aletheia audit-check` on all added/modified files — confirm `PASS`, `0` leaks, `0` internal IDs, `0` host paths! Push branch and open clean `apros` PR targeting `main`.

4. **Open Contributing PR to `1337isnot1337/solved-conjectures` (`brown-mol` Exact Sharp Threshold $r \ge 41$, PI pre-approved!):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/repo` (branch `feat/brown-mol-exact-threshold @ 77968a0bbd3c`) and `verification/brown-mol.patch` (read-only first!).
   - Check upstream `CONTRIBUTING.md` (if any) and verify ZERO internal IDs (`Wave 3O`, `SOP-*`, `Track S*`, `CS-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names, ZERO bare asserts, `aletheia audit-check PASS`, and local `brown-mol` tests pass!
   - Fork `1337isnot1337/solved-conjectures` under active account `orda-aska` (`gh repo fork 1337isnot1337/solved-conjectures --clone=false` if not already forked), push clean branch `feat/brown-mol-exact-threshold` to fork, and open a crisp, respectful, collegial `apros`-vetted PR targeting `1337isnot1337/solved-conjectures:main` (explicitly crediting the existing 206-vertex witness, reporting the sharp $r \ge 41$ proof, `266` cell checks, `400` hull comparisons, `36/36` mutants killed, and `1,357`-page site check!).

## Final Deliverable (SOP-17)
- Write a compact `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE6_PR_PUBLISH_DEC11.md` with all 4 live PR URLs, commit SHAs, verification counts, `ground0#30` CI status, and receipt SHA-256.
- Post a single `<=8`-line (`<=1,500 B`) `@coordinator [done]` message on the board and call `swarm_wait` in the same final turn.
