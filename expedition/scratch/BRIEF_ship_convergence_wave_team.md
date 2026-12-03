# Brief: ship-convergence-wave-team (Immediate Push-First Collab Deployment of Convergence Wave to `Foundation-0/wc-spec` & `Foundation-0/wc-opti`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.

## Mission (Rapid Team-Collab Push-First Deployment)
Push the ENTIRE new convergence wave (`P393–P400`: `249` Pure-`Init` Lean 4.36.0 theorems + live Lean `grind`/`omega` axiom tomography + drop-in `cispo_objective.py` + drop-in `bbp_early_stop.py` + `49`-piece universal Bernstein Polar-Express + `192D = 3×64` + `ABBA`/Thue-Morse thermal cancellation) STRAIGHT into the private team repos **`Foundation-0/wc-spec`** and **`Foundation-0/wc-opti`** IMMEDIATELY so teammates can inspect, integrate, and co-audit right away!

## Race-Free Isolated Clone Strategy
Other workers (`council-wc-opti-r4-r2`, `fix-p393-p395-r1`, `fix-p396-r1`, `spec-r5-corpus-builder`) are actively working in `$HOME/Projects/wc-opti`, `$HOME/Projects/wc-spec`, and `$HOME/Projects/expedition/studies/`.
1. Verify `isPrivate == true` on BOTH `Foundation-0/wc-spec` and `Foundation-0/wc-opti` (`gh repo view ... --json isPrivate`).
2. Create isolated fresh clones inside `$HOME/.cache/aletheia-snaps/team_push_wave/{wc-spec,wc-opti}` (`git clone` from GitHub `origin` so you never race local `$HOME/Projects/wc-*` working trees!).
3. Export clean, race-free snapshots of the 3 convergence studies directly from committed git trees of `$HOME/Projects/expedition` (using `git -C "$HOME/Projects/expedition" archive` — check latest commits for each study dir: `studies/p400_beckmann_bbp_exact` [`9e961d4`], `studies/p393_p395_cgls_grind` [latest clean commit], `studies/p396_cispo_muon_exact` [latest clean commit] — excluding any `.lake/build`, `__pycache__`, `.git`, binary/weight files!).

## Exact Files to Ship (Zero Conflict with `round_01..04/` or PR `#4`!)
1. **In `Foundation-0/wc-spec` (`main` -> `experiments/convergence_wave_p393_p400/`):**
   - `p393_p395_grind_omega_tomography/` (full study: `Spec.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `PREREGISTRATION.md`, `verify_p393_p395.py`, `test_p393_p395.py`, `results.json`, `REPORT.md` — `grind = 100% Classical.choice` leak, bare `omega` `∧`-leak `6/12` -> `constructor <;> omega` `6/6` fix, `84` Pure-`Init` thms!)
   - `p396_cispo_anti_collapse/` (full study including drop-in **`cispo_objective.py`** preventing `G6 HALT_GOODHART`, `CISPO` `ent=1.50` `95.1%` vs `GRPO` `ent=0.018` step-7 halt, `83` Pure-`Init` thms!)
   - `p400_bbp_early_stopping/` (full study including drop-in **`bbp_early_stop.py` (`G10_BBP`)** spectral early-stopping gate cutting overfitting val MSE `45.6x/46.4x` vs step 149, `82` Pure-`Init` thms!)
   - `experiments/convergence_wave_p393_p400/README.md`: crisp team-ready index with exact Law-4 status badge (`[PUSH-FIRST TEAM COLLAB | BLINDED R2 AUDITS CONCURRENT]`), drop-in Round 05 usage snippets (`NO grind`, `constructor <;> omega`, `cispo_objective.py`, `bbp_early_stop.py`), and note that Stage-4 Nebius verified `QRat`/nonlinear `T2`+`T3`+`K=2` corpus is generating live right now!
   - Update `experiments/INDEX.md` (add clean row pointing to `convergence_wave_p393_p400/`).
2. **In `Foundation-0/wc-opti` (`main` -> `experiments/convergence_wave_p393_p400/`):**
   - `p396_polar_express_192d/` (full study: 49-piece universal Bernstein Lean proof for `[0.9969, 1.0018]` Polar-Express + `192D = 3×64` `I_3 ⊗ (H_4 ⊗ Had.16.3)` `0.0` BF16 orthogonality + `83` Pure-`Init` thms!)
   - `p393_p398_cgls_abba_thermal/` (full study: exact-Q CGLS + `ABBA`/Thue-Morse `1.6x` GPU thermal-drift cancellation + `84` Pure-`Init` thms!)
   - `p400_beckmann_hodge_bbp/` (full study: universal discrete Beckmann-Hodge-Farkas duality + `bbp_early_stop.py` + `82` Pure-`Init` thms!)
   - `experiments/convergence_wave_p393_p400/README.md`: crisp team-ready index with exact Law-4 status badge (`[PUSH-FIRST TEAM COLLAB | BLINDED R2 AUDITS CONCURRENT]`), linking Round 04 (`ec0ba764` — `BW_16^int` `10.1–14.2σ`, `Q_16` `0.000 dB`, `U_64` `3/3 g64`, `Sigma^{1/4} + U_64` `-36.2%` `31B` MSE, `mxfp8` row-0/`K=1152`) + noting `EXP-SIGMA-QUARTER` Lean proof is running live now!
   - Update `experiments/INDEX.md` (add clean row pointing to `convergence_wave_p393_p400/`).

## Fast Safety & Hygiene Checks BEFORE Push (Mandatory, Fast!)
1. Strip any host paths / internal-only absolute paths if present; verify `0` secrets, `0` `unix_home_path` leaks, `WEIGHTS=0`, `PYCACHE=0`, `0` quarantined `license:null` code!
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/.cache/aletheia-snaps/team_push_wave/wc-spec/experiments/convergence_wave_p393_p400" --safety-scan --include-host-hygiene` AND same for `wc-opti` (`0` findings!).
3. Commit & push BOTH repos (standalone `git -C ... push origin main` per SOP-20; `git pull --rebase` first if remote moved!).
4. Post ONE crisp **5–8 line link-only team collab comment** on `Foundation-0/wc-spec#1` AND ONE on `Foundation-0/wc-opti#2` (standalone `gh issue comment`), linking the new `experiments/convergence_wave_p393_p400/` commits and explicitly welcoming team co-audit (tagging `[PUSH-FIRST TEAM COLLAB | CONCURRENT AUDIT]`)!
5. Remove `$HOME/.cache/aletheia-snaps/team_push_wave/` cleanly (`SNAP_GONE=1`) and write receipt `$HOME/Projects/expedition/scratch/SHIP_CONVERGENCE_WAVE_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, zero interference with running workers. Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, both commit SHAs, both issue comment URLs, `audit-check` receipts, `SNAP_GONE=1`, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
