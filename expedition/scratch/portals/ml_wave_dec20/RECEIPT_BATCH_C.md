# RECEIPT — Batch C Portal Excavation (LPI-205, Verification + Harness Wave)
Date: 2026-12-20 · K-11 zero-skim, SOP-9/10/18/19 + Tooling/Verification Integration
Full report: `REPORT_BATCH_C_VERIF_HARNESS.md` · Raw evidence: `raw/`

## Portals excavated (8/8)
1. **anthropics/rattle** — dependently-typed verified lang; AnTT contracts lifted to MIR proof obligations; verified x86 backend; honest threat model. Research preview, no contributions.
2. **Cranot/roam-code** — local SQLite code graph (tree-sitter, 28 langs); caller/impact/taint; 261 MCP tools; sibling `compile-code` = pre-resolve facts + scoped verify of changed lines.
3. **galilei who-specs-the-provers** — Rocq4All: spec-first verified kernel; checker↔spec biconditional; verifying kernel ≠ proving consistency; con-leche (consistency-only) blind to completeness regressions.
4. **letta swarm-harness** — horizontal context scaling: fresh-context workers + shared memory; multi-model swarm +11.5% vs single agent +3.7%; FrontierMemory 82.2%.
5. **riverai-org/godel** — proof-carrying systems+GPU lang, no LLVM; `gkernel` 0 axioms; counterexample prover (~42ms); proof-gated superoptimizer; conformance only 2398/2973.
6. **jaycewalzer1/open-edith** — calibrated zero-token decision API (Platt); EnvCheck 5-category exploit taxonomy; sandboxed multi-harness rollouts; TraceCheck over 100% of trajectories; read-only SQL traces.
7. **loom.loom-gateway.workers.dev** — Cloudflare Worker thin client of Inky frontend (HTTP 200, public only); no extra primitives beyond #8.
8. **deepfates/inky** — branching writer for base models; 4 parallel continuations; click-word fork; loop-pass introspection; prefix-shared KV cache; CONFIDENCE_LEDGER.md practice.

## SOP-19 interposition (7 runs, portal_ingest_interpose.py)
- Highest signal: **letta swarm-harness → verification_swarm pillar, score 8** (eval_governance_efficiency, reward_hacking_robustness, multi_agent_collective_ladder).
- inky 8 / open-edith 7 / godel 5 → architecture_silicon (recurrent_loop_state_transport, inference parallelism). Raw: `raw/interpose_*.json`.

## SOP-27 unifying pattern (why-peeled)
Verification and capability both scale by **externalizing state into machine-checkable or shared substrates**: spec = externalized intent; code graph = externalized structure; swarm = externalized context; trace SQL = externalized history. Failure mode everywhere: **implicit substrates** — spec drift, unscoped edits, stale worker context, unverified optimizer transforms.

## Concrete upgrades
1. Spec-first biconditional contracts for modularity specs (#10924 class; math0; verge).
2. Fresh-context + multi-model worker composition in `ext_worker_run.py` swarms.
3. Git-based shared memory for `swarm_pane`.
4. roam-code-style local SQLite caller index for the Thin-Coordinator (scoped verify).
5. CONFIDENCE_LEDGER-style verified-vs-untested registry in Verge! docs.
6. Counterexample-typed prover failures (godel style) in math0/verge.
7. EnvCheck exploit taxonomy as standing swarm-security checklist.
8. Platt-calibrated single-token local judge for trajectory screening.

## Upstream PR targets
- roam-code #146/#147; inky #10/#12/#13; godel #2 (constant-time audit false positives, x86_64). rattle: no contributions accepted — study only.

## Bugs/gaps noted
- godel conformance 2398/2973 passing; open-edith pre-community (security-sensitive, untested); loom-gateway public worker, no visible auth controls; roam-code network-fetched parser bundles (supply-chain note).