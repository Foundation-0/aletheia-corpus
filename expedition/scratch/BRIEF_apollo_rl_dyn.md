# Brief: Portal Family P431 — Apollo Research RL Dynamics Full Excavation + Independent Verification

## Scope & Target Portals (ALL public; zero CAPTCHA bypass; zero weight downloads `WEIGHTS=0`)
1. `https://www.apolloresearch.ai/science/rl-dynamics-trait-selection-decomposition`
2. `https://www.apolloresearch.ai/science/toward-a-science-of-rl-dynamics`
3. `https://arxiv.org/html/2612.04323v1`
4. `https://github.com/ApolloResearch/rl-dynamics`

## Hard Guardrails
- Load worker profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `engineer.md` if needed; check `profiles/`).
- **STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for local scripts), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`.**
- **NEVER print, echo, or commit any secret** (if using `$HOME/Projects/expedition/tools/tavily_client.py`, never log or display `chabi/tavily.txt`).
- **License Check First:** Inspect `ApolloResearch/rl-dynamics` license immediately. If `license:null` or restrictive, quarantine strictly (zero code copying; clean-room math/analysis only).
- **Keep context `<350K`:** use `rg -n`, `<=120L` slices, scratch parsers; never dump whole huge HTML/JSON blobs into stdout.
- **No bare `assert`s** in verification scripts; run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Required Protocol Steps
1. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `Law 5`):**
   - Strip domain vocabulary to raw mathematical/dynamical primitives (replicator / covariance / Price-equation / Fisher-information / projection-selection decompositions, trait-space dynamics, reward-shaping drift, RL rollout-policy coupling).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Apollo RL Dynamics Trait Selection Decomposition 2612.04323" --text "<stripped primitives>" --json` and record all 7-pillar interposition hits (including `bayt-al-hikma` / `aletheia-corpus` `SOP-16`).
2. **Full Portal, Branch, Open-PR, Author-Graph & Nested-Link Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Extract full technical content of both Apollo blog posts and `arXiv:2612.04323v1` (via `tools/tavily_client.py` / `curl` — save raw extracts in `$HOME/Projects/expedition/scratch/apollo_rl_raw/` if needed, keep report clean).
   - Clone or inspect `ApolloResearch/rl-dynamics` via `gh api` / shallow clone in `/tmp/apollo_rl_dyn` (clean up `/tmp` after or keep clean): enumerate ALL non-`main` branches, ALL open PRs vs `main`, CI status, commits, issues (`SOP-9`).
   - Enumerate `ApolloResearch` public GitHub org repos (`isPrivate==false`) + public Hugging Face org/models/datasets if any (`WEIGHTS=0`) + paper authors' public repos (`SOP-10`, `SOP-18`).
   - Trace outbound nested links (`depth 1 -> 2`, cycle-safe, public-only) and record the link DAG in the report.
3. **Exact-Operator Extraction, Prior-Art (`N0`/`N1`/`N2`), Bug/Gap Audit (`Laws 2, 2b, 3, 4, 5`):**
   - Extract EVERY core theorem, identity, decomposition equation (e.g., Price equation / covariance-gradient decomposition / trait-selection terms / residual terms), statistical estimator, and experimental protocol from `2612.04323v1` + blogs + repo code.
   - Check exact mathematical validity: hidden assumptions (on-policy vs off-policy, importance sampling / clipping mismatch, finite-sample bias, non-commuting / asymmetric trait updates, numerical precision/rollout-trainer drift, vacuous estimators, code-vs-paper mismatches).
   - Tag every finding honestly (`N0`/`N1`/`N2`, oracle type, scope) and list any concrete `SOP-23` upstream PR/issue candidates.
4. **Independent `$0` CPU Verification & Cross-Pollination Probe (`Law 3` + `SOP-22`):**
   - Write an independent zero-shared-code pure-Python/NumPy verification script under `$HOME/Projects/expedition/scratch/verify_apollo_rl_dynamics.py` (pass `-I -B`, `-I -O -B`, `-I -B -W error`, exact `fractions.Fraction` check on algebraic identities + multi-seed empirical probe).
   - Explicitly test concrete exact-operator bridges with our existing verified results (`scratch/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md`, `scratch/GRAND_CONVERGENCE_FUSION.md`, `scratch/PORTAL_COMMIT_TINKLING_EXCAVATION.md`):
     (a) **HALO Dec-13 (`Gemma-4` Commitment Tuning `J_q-CISPO` + `AdamW-JerkBrake` + `Plant 2-Count+Ca²⁺` + `gVisor Oracle-Lock`)**: Does Apollo's trait-selection decomposition predict/diagnose the GARL spike / deceptive trait selection collapse, and does our `JerkBrake + Plant 2-Count+Ca²⁺` provably suppress the unwanted selection covariance term?
     (b) **`DetReduce-Core` Fix A (`0`-ULP RL rollout-trainer parity)**: Does rollout-trainer bit-drift inject a systematic bias/spurious trait-selection term into Apollo's decomposition? Quantify exact residual!
     (c) **Quasimetric Hodge-Curl (`INVERSE_PSYCHOPHYSICS_EXPEDITION.md`) & Kempf-Ness Gauge (`HARMONIC_GAUGE_PROBE.md`) & `transverse-interp`**: Is trait selection curl-free or does it have a nonzero Hodge-curl / cyclic-selection component (`z`-score testable)?
     (d) **`SOP-22` Forward-Unlock (`U-1..U-5`)**: Name the sharpest concrete next experiment/theorem unlocked.
5. **Deliverable & Hygiene Gate:**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md --safety-scan --include-host-hygiene` and verify `PASS` (`0` leaks, `0` host paths, `PYCACHE=0`).
   - Print `sha256sum` of report & script.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) + `swarm_wait(since=<latest_seq>)` in the same response.
