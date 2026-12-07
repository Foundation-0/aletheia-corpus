# Brief: Blinded Multi-Architecture External Audit (`SOP-11`) — Wave B P0 Core Repos (`silikernels`, `siliquant`, `math0`, `silitrain`)

## Mission
Run a strict **blinded multi-architecture external audit (`SOP-11`)** across the 4 newly staged local public-repo branches documented in `$HOME/Projects/expedition/scratch/WAVE_B_CORE_STAGE_RECEIPT.md`, BEFORE any push or PR:
1. `silikernels`: `feat/detreduce-core-fix-a @ 9ce31a26ef9e23c345f77f5ec069b504962714b2`
2. `siliquant`: `feat/beehive-e8-bw16-posttrain-kn @ 4236e00278cd5a496d1c00e767b2040a346b7293`
3. `math0`: `feat/quasimetric-holonomy-universal-jerk @ 3b3490f984bdb8f15a39f054842ca766ea1ab7e2`
4. `silitrain`: `feat/grand-convergence-bio-jerk-s5 @ 205fc1992313c1f8b84445c138bfc3b504621305`

## Hard Guardrails (`SOP-11` + `H4` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON ALL 4 REPOS (`0` edits, `0` pushes, `0` PRs).**
- **HARD `H4` NO-CLAUDE RULE:** ZERO Claude (`claude`, Anthropic, hosted, or aggregators) — these repos cover quantization, inference/deterministic kernels, and ML training!
- **External CLI Routing (2+ independent non-Gemini architectures, flat-rate `$0`, fail-closed `rc=2` `scripts/ext_worker_run.py`, avoid depleted `commandcode`/`opencode-go`):**
  1. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`)
  2. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  3. Optional 3rd reviewer (`hermes` CLI `tencent/hy4` or `grok` CLI `grok-4.7`) if any disagreement or split verdict.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_core_audit/` organized into `silikernels/`, `siliquant/`, `math0/`, `silitrain/` containing the exact newly added/changed files from `origin/main..HEAD` (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!** (Record auditor provenance ONLY in `verification/reports/AUDIT_WAVE_B_CORE_DEC04.md`.)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, keep `@council-router` context `<300K`.**

## Adversarial Audit Scope
1. **`silikernels` (`DetReduce-Core` Fix A + `MUFU.EX2` + `DetReduce-TSD`):**
   - Check `2`-pass `pow2` sequence-`amax` + `Q_safe` `int64` overflow/wrap bounds, edge cases (zeros, subnormals, `NaN`/`Inf`, negative scales, odd batch/split sizes), tautological tests, honest scope wording (CPU reference oracle vs hardware `sm_120` PTX).
2. **`siliquant` (`E₈+H64` + `RM(1,4)/BW16` + `PostTrain-KN` + `bent_4`):**
   - Check exact integer/Fraction lattice packing claims (`E₈`, `RM(1,4)`, `BW16` `4320` minimal vectors / `128×`), numerical stability of `PostTrain-KN`, zero bare `assert`s, zero `license:null` contamination.
3. **`math0` (`QuasimetricHolonomy` `25` thms + `UniversalJerkConservation` `8` thms + `Fraction` companion):**
   - Check Lean `4.36.0` proofs for vacuous hypotheses, tautologies, hidden axioms (`[]` literal), statement fidelity vs mathematical claims, `leanchecker --fresh RC=0`, zero Choice.
4. **`silitrain` (4-Kingdom Bio-Evo + Min-Jerk + `S5` Fusion):**
   - Check multi-seed fairness, zero data leakage, parameter parity claims, `O(d)` equivariance check validity, honest scope wording (micro-scale CPU verification vs large-scale LLM claims), zero host paths / internal IDs (`Track S*`/`EXP-Q*`/`CS-*`/`#6xxx`).
5. **Deliverable & Handoff:**
   - Write full blinded multi-arch audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_DEC04.md` with per-repo exact verdict (`PASS` / `CONDITIONAL_PASS` / `FAIL`), per-auditor findings (`P0`/`P1`/`P2`), commit SHAs, and snapshot cleanup receipt.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_DEC04.md --safety-scan --include-host-hygiene` (`PASS`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and per-repo verdicts (`silikernels`/`siliquant`/`math0`/`silitrain`), then call `swarm_wait`.
