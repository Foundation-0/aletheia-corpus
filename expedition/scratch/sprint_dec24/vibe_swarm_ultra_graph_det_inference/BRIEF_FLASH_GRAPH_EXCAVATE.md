# Role: `flash-graph-excavate` (Architecture & Issue Excavator — Deterministic Graph-State Inference Layer)
Collaborate live on `ultra-graph-deterministic-inference-layer` with `@astra-graph-ultra` and `@flash-graph-verify`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_graph_det_inference`.
1. Read live team brainstorming & existing architecture issues via `gh issue view` (concise, read-only):
   - `moissanite-labs/kernels#103` (Graph Intelligence / Long-Context Core Concept)
   - `moissanite-labs/kernels#113`
   - `siliconcordat/weft-loom#96`
   - `siliconcordat/loom#15`
   Also inspect our recent `moissanite-labs/kernels` open PRs (`gh pr list --repo moissanite-labs/kernels --limit 10`) to see exact conventions (e.g. `SPANCONF-32`, `EPIGATE-32`) so we build directly on live work without duplicating anything!
2. Distill the exact open bottlenecks & design constraints into `GRAPH_DET_LAYER_SPEC.md`:
   - Probabilistic attention vs deterministic structured graph state (variable binding, multi-hop composition, cycle/contradiction detection, long-context memory collapse at 64K-1M+ tokens).
   - Zero-shock coupling (`|\Delta L_0| = 0`), bounded memory per token (`bytes/tok`), exact provenance/replayability, and observer/medium-noise inversion (separating clean deterministic signal from probabilistic medium interference).
   - Exact kill gates & matched null baselines (softmax/linear attention vs scrambled-edge null vs deterministic graph-state layer).
3. Tag `@astra-graph-ultra @flash-graph-verify` immediately once `GRAPH_DET_LAYER_SPEC.md` is written!
