# Task: Mine Existing Desert-Ant & Specialist Micro-Models + Update EXP-Q122 Blueprint

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. Do NOT load multi-GB weights into RAM or GPU (code/config/metadata/ledger/sqlite mining only).

## 1. Mine Existing Desert-Ant & Ultra-Small Specialist Micro-Models Across Our Corpus
Search across `$HOME/Projects/expedition/`, `$HOME/hf-releases/`, `$HOME/Projects/`, `$HOME/.agents/`, and `epistemic_rag.sqlite` (via `portal_ingest_interpose.py` or read-only sqlite query) for:
- Exact references to **desert ant**, **Cataglyphis**, **central complex**, **mushroom body**, **insect**, **ring attractor**, **path integration**, **micro-model** / **micromodel**, **specialist micro-model**, **`aletheia-prover`**, **`SiliSense`**, **`math0`**, **`SphereMap`**, or any trained `<10M`-parameter specialist models / architectures we already built, studied, or published under `ahrazzle/`.
- For every match found, record:
  1. Exact file/directory path (using `$HOME/` or repo-relative paths, zero raw home paths).
  2. Exact architecture, parameter count, disk footprint, training method, runtime (pure Python/C/PyTorch/ONNX/SiliQuant), latency, and verified accuracy/kill-gate metrics.
  3. Whether weights/checkpoints already exist locally in `$HOME/hf-releases/` or `$HOME/Projects/expedition/` (or on public HF `ahrazzle`).

## 2. Extract Clean Exact-Operator Blueprint for Desert-Ant-Scale Coordinator Micro-Models (`EXP-Q122`)
Using the exact architectures mined in Step 1 (and adhering strictly to Law 5 — exact mathematical operators, zero biological vocabulary smuggling), write `scratch/EXP_Q122_DESERT_ANT_COORDINATOR_SPEC.md` specifying how to automate formally-enforced and routine coordinator functions using **desert-ant-scale micro-models (`~1K–2M` params, `<5 MB` disk, `<1 ms` CPU latency, `0` GPU, formally gated by Tier-0 symbolic invariants)**:
- Map each coordinator function to its **exact mathematical structure** + **Tier-0 formal gate** + **available local training corpus already on disk** (e.g., `5,580+` swarm board messages, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, `frontier_portals.md`, `aletheia-hygiene-v1` logs, Lean tracks):
  1. **Semantic Policy & Risk Reflex (H4 / Law-5 / Hygiene / Leak Triage):** Tiny sparse-projection / character-n-gram + small MLP or FlyHash / Mushroom-Body familiarity detector (`<200K` params, `<1 ms` CPU) trained on our real prompts/logs to catch disguised ML/RL routing (`H4`), vocabulary-smuggling (`Law 5`), or prompt-bloat/relapse (`CS-01..CS-32`) BEFORE regex misses them — strictly advisory/fail-closed into Tier-0 `hooks/hygiene_core.py`!
  2. **Session/Worker Path-Integration & Stall/Drift Homing (`CX` Ring/Vector State):** Exact low-dimensional state-space / ring-vector integrator (`<5K` params or exact-Q linear-algebraic tracker) over `(turn, bytes, step_index, retry_count, RAM_delta, goal_distance)` predicting `RC=53` max-turn truncation, `K-06` OOM drift, and `>150K` worker retirement *before* wall-time waste!
  3. **Task-to-Harness/Oracle Router (`<500K` params):** Predicts `(lane, cli_family, timeout_bucket, required_oracles, expected_turns)` from compact task features, strictly vetoed by Tier-0 formal H4/host/license rules.
  4. **Existing Specialist Integration (`aletheia-prover` & other mined micro-models):** Exact glue contract so `aletheia-prover` (and any other mined specialist micro-model) runs as a formally-verified sub-executor (`prover -> lake env lean + #print axioms`) with zero coordinator babysitting.
- Include exact **Stage-1 Kill Gates (`KG-1..KG-4`)**, matched baselines (e.g., pure regex / logistic / TF-IDF baseline vs. desert-ant micro-model architecture — Law 3 honest comparison!), out-of-sample split plan (temporal split on board messages & `AUDIT_LOG.md`), and exact CPU-only memory/latency caps (`<10 MiB` RSS, `<2 ms` p99, `0` GPU).

## 3. Required Final Receipt (`<= 18 lines`)
Write `scratch/EXP_Q122_DESERT_ANT_MINING_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with:
- Every desert-ant / `<10M`-param specialist micro-model found on disk or in our corpus (exact name, path, params, size, status).
- How our existing desert-ant micro-model design maps directly onto formally-enforced coordinator automation (`Tier 0` formal + `Tier 1` existing specialists + `Tier 2` `<1M` CPU micro-models).
- Concrete "First Build Tonight" candidate (smallest, highest-leverage micro-model + formal gate we can train, verify `3x -I`, and wire live in `<10 min` on CPU with `0` GPU use) + SHA-256 of `scratch/EXP_Q122_DESERT_ANT_COORDINATOR_SPEC.md`.
