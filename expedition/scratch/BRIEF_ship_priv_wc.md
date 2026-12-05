# Brief: Wave A (`isPrivate==true`) Immediate `SOP-11b` Repo Promotion — `wc-opti` & `wc-spec` + `/tmp` Rescue

## Mission
Execute **Wave A** from `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md` for private team repos (`Foundation-0/wc-opti` and `Foundation-0/wc-spec`), PLUS immediately rescue any Dec-04 Lean/code artifacts sitting in `/tmp` to permanent repo/study storage so zero work can ever be lost.

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `engineer.md` if needed).
- **LIVE `isPrivate` CHECK BEFORE EVERY PUSH:** Run `gh repo view <owner>/<repo> --json isPrivate --jq .isPrivate` — ONLY push if it returns literal `true`! NEVER push any `isPrivate==false` repo, and NEVER touch `wc-showcase#1`!
- **Stand-alone push / `gh` commands** (`git -C <dir> push ...` standalone, zero `&&`/`;`/`$(...)` on unsandboxed commands per `SOP-20`).
- **STRICT `WEIGHTS=0`, CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO `license:null` quarantined code (`MoLT`/`leanncd`/`OBLITERATUS`), ZERO bare `assert`s.**

## Exact Steps
1. **Read `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`** (in `<=120L` slices) to confirm exact file paths, `wc-opti` / `wc-spec` structures, conventions, and Breakthrough Tracker issue numbers (`SOP-15`).
2. **Immediate `/tmp` Rescue:**
   - Locate `QuasimetricHolonomy.lean` in `/tmp` (and any other Dec-04 Lean files noted in the manifest, plus `UniversalJerkConservation.lean` L206-286) and copy them into permanent locations under `$HOME/Projects/expedition/studies/` (and into the target repos below). Verify `leanchecker --fresh` / `lake build` (`RC=0`, literal `[]` axioms, `0` `sorry`/`axiom`/`native_decide`).
3. **Promote to `Foundation-0/wc-opti` (`isPrivate==true`, `[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`):**
   - Follow existing `wc-opti` directory layout & commit style.
   - Package & scrub (0 host paths, 0 secrets, `3x -I` parity `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s):
     - **`DetReduce-Core` Fix A (`2`-pass `pow2` seq-`amax` + `Q_safe` `int64` `O(log|G|)` Gate-0 oracle + tests)** + `Qwen4-35B-A3B` `sm_120` BW16/PLE plan.
     - **Grand Convergence `S5` Fusion (`0.388×` blind GMean) + 4-Kingdom Bio-Evo + Jerk/Anisotropic/Plant-Ca²⁺/Weaver/Beehive-E8+H64/Myco/Cataglyphis + Boundary `PostTrain-KN`** clean verified study module & runner.
     - **HALO Dec-13 RLVR Stability Cure (`J_q-CISPO` Commitment-Tuning + `AdamW-JerkBrake` + `Plant 2-Count+Ca²⁺` + `gVisor Oracle-Lock`) + Apollo `DetReduce-TSD` zero-drift bridge (`scratch/verify_apollo_rl_dynamics.py` & `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` findings: `117–157×` TSD bias cut, `10/10→0/10` GARL collapse kill, `-99.3%` steady hack cut)**.
   - Run `audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths) and `3x -I` tests on all added Python modules.
   - Commit cleanly tagged `[PRE-AUDIT / TEAM-OPEN]` and push to `Foundation-0/wc-opti` (verify `isPrivate==true` first!).
   - Post a concise 5–8L `[PRE-AUDIT / TEAM-OPEN]` signpost on `wc-opti`'s open Breakthrough Tracker issue (`SOP-15`, create one if none exists).
4. **Promote to `Foundation-0/wc-spec` (`isPrivate==true`, `[PRE-AUDIT / TEAM-OPEN]` per `SOP-11b`):**
   - Follow existing `wc-spec` layout & Lean `4.36.0` build conventions.
   - Land formal specs & Pure-`Init` Lean `4.36.0` proofs (`QuasimetricHolonomy.lean` `19` thms, `UniversalJerkConservation.lean` `8` thms, `DetReduce-Core` Fix A + `DetReduce-TSD` + HALO `J_q-CISPO + JerkBrake + Plant Ca²⁺ + Zone-B PDF Airlock` specification docs).
   - Verify Pure-`Init` Lean builds cleanly (`leanchecker --fresh RC=0`, `0` sorry/axiom/native_decide, literal `[]` axioms) + `audit-check PASS`.
   - Commit cleanly tagged `[PRE-AUDIT / TEAM-OPEN]` and push to `Foundation-0/wc-spec` (verify `isPrivate==true` first!) + post 5–8L Breakthrough Tracker signpost (`SOP-15`).
5. **Deliverable & Handoff:**
   - Write receipt to `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_SHIP_RECEIPT.md` with exact pushed commit SHAs, file lists, `3x -I` / Lean / `audit-check` receipts, and issue comment URLs.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, and pushed SHAs, then call `swarm_wait`.
