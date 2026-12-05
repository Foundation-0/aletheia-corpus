# Brief: Wave B P0 — Public Core Science Repos (`silikernels`, `siliquant`, `math0`, `silitrain`) Local Branch Staging (ZERO PUSH!)

## Mission
Stage clean, scrubbed, verified, blinded-audit-ready local feature branches across the **4 P0 public core repos** identified in `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md` so EVERY Dec-04 science breakthrough is cleanly promoted out of `expedition/scratch/` — **ZERO REMOTE PUSHES** (`isPrivate==false`, holds for blinded external `PASS` + PI sign-off!).

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `shipper.md`).
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs / ZERO PUBLIC ISSUE POSTS** (`isPrivate==false`!).
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO bare `assert`s, ZERO `license:null` quarantined code (`MoLT`/`leanncd`/`OBLITERATUS`), omit duplicate `codeql.yml` when `cql=configured`!**

## Exact Steps
1. **Read `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`** (bounded slices) to get exact local checkout paths, branch bases, file conventions, and source paths for every P0 repo (`silikernels`, `siliquant`, `math0`, and `silitrain` / bio-convergence target).
2. **Stage 4 Clean Local Feature Branches (all scrubbed, `0` host paths, `0` internal IDs like `Track S*`/`EXP-Q*`/`CS-*`/`#6xxx` where public-facing, `3x -I` parity, `0` bare `assert`s):**
   - **Repo 1 — `Moissanite-Labs/silikernels` (`feat/detreduce-core-fix-a`):**
     - `DetReduce-Core` Fix A (`2`-pass `pow2` sequence-`amax` + `Q_safe` `int64` `O(log|G|)` deterministic reduction oracle + `NVFP4`/`MUFU.EX2` parity verification suite + `DetReduce-TSD` zero-drift RL rollout-trainer parity test from `scratch/verify_apollo_rl_dynamics.py`).
     - Clean standalone tests passing `-I -B`, `-I -O -B`, `-I -B -W error` + `audit-check PASS`.
   - **Repo 2 — `Moissanite-Labs/siliquant` (`feat/beehive-e8-bw16-posttrain-kn`):**
     - Beehive `E₈ + H64` lattice quantizer + `RM(1,4) → E₈ → BW16` exact lattice parity/packing verifier (`int`/`Fraction`) + `Boundary PostTrain-KN` (`Kempf–Ness` harmonic gauge post-training balancer) + `bent_4` NVFP4/INT4 benchmark.
     - Clean standalone tests passing `3x -I` + `audit-check PASS`.
   - **Repo 3 — `Foundation-0/math0` (`feat/quasimetric-holonomy-universal-jerk`):**
     - Pure-`Init` Lean `4.36.0` proofs: **`QuasimetricHolonomy.lean` (`19` thms — rescued cleanly from `/tmp` or permanent study copy!)** + **`UniversalJerkConservation.lean` (`8` thms)** + exact Python/Fraction verification companion (`Hodge-Curl + Snowflake β=0.55`, `0` Choice, `leanchecker --fresh RC=0`, literal `[]` axioms, `0` sorry/axiom/native_decide).
     - Clean `audit-check PASS`.
   - **Repo 4 — `Moissanite-Labs/silitrain` (or exact bio/convergence repo specified in manifest; `feat/grand-convergence-bio-jerk-s5`):**
     - 4-Kingdom Bio-Evolutionary Operators + PI's Universal Min-Jerk & `JSAF-Opt` / `Coupled_BioEnsemble` / `Depth-Jerk Δ³h` / `AdamW-JerkBrake` + Dad's `Weaver Skip` & `C²Vent+Jerk` Anthill + Flora `Myco Dual-Currency MoE` & `Plant 2-Count+Ca²⁺` + `Cataglyphis S¹/T^k` `O(1)` Ring + `S5` Grand Convergence (`0.388×` blind GMean) scrubbed clean module + deterministic multi-seed CPU test suite (`3x -I`, `0` host paths, `0` bare `assert`s).
3. **Full Verification & Hygiene Gate Across All 4 Staged Branches:**
   - Verify `git status` clean on each branch, zero untracked temp files, `PYCACHE=0`.
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on every new Python test suite and `leanchecker --fresh` (`RC=0`) on every Lean file.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <path> --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths) on all new files!
4. **Deliverable & Handoff:**
   - Write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_CORE_STAGE_RECEIPT.md` listing all 4 repos, local paths, branch names, commit SHAs, file stats, `3x -I` / Lean / `audit-check` pass logs, and exact ready-for-blinded-audit bundle paths.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, and all 4 branch+SHA lines, then call `swarm_wait`.
