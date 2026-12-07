# Brief: Dec-04 Breakthroughs → Standalone Repo Promotion Manifest (`SOP-14` / `SOP-11b` / `SOP-15`)

## Mission
The PI explicitly asked to ensure EVERY Dec-04 pre-compaction breakthrough gets promoted into its appropriate standalone repository (zero stranded engineering in `expedition/scratch/` or `studies/`!).
Your job is to produce the exact, verified, zero-guess **Promotion Manifest** (`$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`) in one fast pass so parallel shipping & external-audit workers can immediately execute.

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` if present (check `$HOME/.gemini/config/plugins/aletheia-research/profiles/`).
- **READ-ONLY on remotes (`0` pushes, `0` PRs, `0` issue posts yet — mapping & staging check only!).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets printed.**
- **Keep context `<350K`:** use `rg -n`, `jq -c`, bounded slices (`<=120L`).

## Exact Inventory Required
1. **Enumerate ALL org repos & local checkouts (`isPrivate` + `HEAD` + open PRs + Breakthrough Tracker issue `#`):**
   - Query `gh repo list` for orgs: `Foundation-0`, `Moissanite-Labs`, `siliconcordat`, `aska-physical`, `Proven-Commons` (and user `ahrazzle` if relevant) with `--json nameWithOwner,isPrivate,defaultBranchRef,url,description,pushedAt` (`--limit 100`).
   - Map each existing local checkout under `$HOME/Projects/` and `$HOME/Projects/expedition/publish/` to its remote (`git remote -v`, current branch, clean/dirty status, `HEAD` SHA).
   - For each target repo likely to receive Dec-04 breakthroughs, check open PRs (`gh pr list`) and open Breakthrough Tracker issues (`gh issue list --state open`) + CodeQL default-setup state (`gh api repos/<o>/<r>/code-scanning/default-setup --jq .state 2>/dev/null || echo none`).
2. **Locate EVERY Dec-04 Breakthrough Artifact on Disk (Exact Paths + Line Counts + SHA-256 + License Purity):**
   Read `$HOME/Projects/expedition/scratch/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` (in bounded slices) and locate exact paths of all scripts, proofs, modules, and reports for:
   - **Track B1 — `DetReduce-Core` Fix A (`2`-pass `pow2` seq-`amax` + `Q_safe` `int64` `O(log|G|)` Day-1 Gate 0 `GO sm_120a`)** + `Qwen4-35B-A3B` `sm_120` plan.
   - **Track B2 — Grand Convergence `S5` Fusion + 4-Kingdom Bio-Evo + Universal Min-Jerk (`JSAF-Opt`, `Coupled_BioEnsemble`, `Depth-Jerk Δ³h`, `AdamW-JerkBrake`, Dad's `Weaver Skip` & `C²Vent+Jerk` Anthill, Flora `Myco Dual-Currency MoE` & `Plant 2-Count+Ca²⁺`, `Cataglyphis S¹/T^k` `O(1)` Ring, `8/8` Pure-`Init` Universal Jerk Lean thms, `Kempf–Ness` Boundary `PostTrain-KN`)**.
   - **Track B3 — Lattice & Quantization Chain (`cave#38` Bamana `RM(1,4)` → Dad's `Beehive E₈+H64` → `BW16 = Λ_A(RM(1,4))`, `Boundary PostTrain-KN`, `bent_4` NVFP4/INT4)**.
   - **Track B4 — Inverse Psychophysics (`Hodge-Curl + Snowflake β=0.55` + `19` Pure-`Init` Lean `4.36.0` thms + NN Attention Pilot)**.
   - **Track B5 — HALO Dec-13 RLVR Cure (`Commitment-Tuning J_q-CISPO` + `AdamW-JerkBrake` + `Plant 2-Count+Ca²⁺` + Pure-`Init` `gVisor` `Oracle-Lock` + Zone-B PDF Airlock)**.
   - **Track B6 — Aletheia Self-Governance (`CS-33` `Sop12ZeroDrop.lean` `11/11` + `sop12_guard.py`, `CS-34` `Law2bTransformRescue.lean` `11/11` + `law2b_rescue_guard.py`, `aletheia cite-audit` spec/code)**.
   - **Track B7 — Pending open PRs / local branches already ready (`holoemit#3`, `bayt-al-hikma#26`, `incentre-lattices#113`, `transverse-interp` `feat/exp-ti-scale-01@e8dc896e`, `aletheia-s168-velocity-engine` git status/remote)**.
3. **Produce Actionable Execution Waves in `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`:**
   - Separate strictly into:
     - **WAVE A (`isPrivate == true` Team Repos — Eligible for Immediate `SOP-11b` `[PRE-AUDIT / TEAM-OPEN]` Push + `SOP-15` Issue Signpost + Concurrent Blinded External Audit!)**
     - **WAVE B (`isPrivate == false` Public Repos — Stage Clean Branches + Run Blinded External `PASS` Audit First; Hold Push/PR for PI Sign-Off!)**
     - **WAVE C (Existing Open PRs / Ready Branches Needing PI Merge/Push Sign-Off)**
   - Explicitly flag any `license:null` quarantine boundary so zero quarantined code ever enters any repo!
4. **Hygiene Gate & Handoff:**
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks, `0` host paths).
   - Print `sha256sum` of manifest.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with manifest path, SHA-256, and compact Wave A (`isPrivate==true`) vs Wave B (`isPrivate==false`) repo count + targets, then call `swarm_wait`.
