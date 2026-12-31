import json

path = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl'

rows = [
    {
        "id": "LPI-428",
        "kind": "pi_thread",
        "ts_utc": "2026-12-30T16:00:00Z",
        "text": "SOP-25 pre-argmax continuous span-confidence and exact-rational 3-point spherical codes / higher-distance QEC parent thread for ASTRA-41 (spherical-code SDP/SOS certs), ASTRA-42-GPU (continuous span confidence through 256K) and CLAUDE-OPUS-43 (d=3,4 binary + q=3 qutrit QEC bounds); sub-tasks shipped (quotient-lp-bounds#52, kernels#100, kernels#101), thread stays open until the OPUS-43 line and the HF publication land.",
        "status": "ALIVE",
        "active_operators": ["spherical_codes_3pt_bachoc_vallentin_sdp", "putinar_schmuedgen_sos_certificates", "preargmax_span_confidence_256k", "qec_higher_distance_sdp"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5660", "cartography/EXPERIMENTATION_QUEUE.md rows 162/163/164", "Foundation-0/quotient-lp-bounds#52", "Moissanite-Labs/kernels#100", "Moissanite-Labs/kernels#101"],
    },
    {
        "id": "LPI-429",
        "kind": "research_insight",
        "ts_utc": "2026-12-30T17:00:00Z",
        "text": "SOP-25 causal inversion: from epistemic-polarity falsification (kernels#101 ASTRA-44-GPU) to a pretrained-Transformer O(1)-state 3-way ASSERT/NON_ASSERT/RETRACT epistemic graph co-processor acting at write time (SmolLM2-360M @ 256K, zero 256K KV cache), with orthogonal pure-math/physics frontier wave (3D frustrated spin magnets LTI, hypergraph Turan and Flag Algebras, higher-distance QEC SDP).",
        "status": "ALIVE",
        "active_operators": ["epistemic_polarity_assert_nonassert_retract", "pretrained_graph_epigate_256k", "zero_kv_cache_coprocessor"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5672", "Moissanite-Labs/kernels#101", "Moissanite-Labs/kernels#102", "cartography/EXPERIMENTATION_QUEUE.md row 164"],
    },
    {
        "id": "LPI-430",
        "kind": "research_insight",
        "ts_utc": "2026-12-30T17:25:00Z",
        "text": "CLAUDE-OPUS-50 orthogonal pure-math / quantum-foundations pillar: exact-rational zero-trust-surface noncommutative SOS certificates for Bell inequalities (I3322, CGLMP-3/4, I4422, Mermin-3, Peres-Mermin, KCBS, Hardy, BC) plus sharp Pythagorean DIQRNG min-entropy bounds; OPUS-50 SEALED (24/24 certs, 1,140/1,140 mutants, 8 sharp), queue row 165 closed DONE / SEALED; B04-B07 downgraded to N0 per the shipped physics0#45 receipt (arXiv:2112.10803).",
        "status": "ALIVE",
        "active_operators": ["nc_sos_bareiss_ldlt", "npa_level_certificates", "diqrng_min_entropy_bounds"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5678", "cartography/PI_IDEAS_LEDGER.md:5694", "scratch/sprint_dec24/pure_math_physics/opus50_noncommutative_sos_bell_npa/", "cartography/EXPERIMENTATION_QUEUE.md row 165"],
    },
    {
        "id": "LPI-433",
        "kind": "research_insight",
        "ts_utc": "2026-12-31T02:01:00Z",
        "text": "Graph-Theoretic Lossless Decode Acceleration: Online Suffix Automaton (DAWG) Multi-Branch Tree Speculative Decoding plus batched K-Token tree_lut4_gemm.cu braided onto Dory-2.0-4B-SphereMap-v4-LUT4-Deconv; SHIPPED LIVE as Moissanite-Labs/kernels#111 @ b2d8b618f73b (54 files, 53/53 SHA, 3x R4, apros 0/0) plus kernels#103 comment; honest PARTIAL_DOMAIN_WIN (0/70,590 bit-exact diffs).",
        "status": "SHIPPED",
        "active_operators": ["dawg_tree_speculative_decoding", "tree_lut4_gemm_cuda"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5728", "Moissanite-Labs/kernels#111", "cartography/EXPERIMENTATION_QUEUE.md row 667"],
    },
    {
        "id": "LPI-434",
        "kind": "sop26_systemic_fix",
        "ts_utc": "2026-12-31T00:12:00Z",
        "text": "Permanent routing hierarchy and hard ban on claude-opus-5-5 / claude-sonnet-5-5: Claude reserved strictly for claude-opus-5-6 (primary frontier non-RL) and occasionally claude-sonnet-5-6; gpt-6.3-astra for frontier tasks where Claude is H4-restricted; mistral-5-0-flash for non-edge-frontier work and mistral-5-0-nano for light tasks; enforced fail-closed (rc=2) in scripts/ext_worker_run.py.",
        "status": "VERIFIED",
        "active_operators": ["model_routing_hierarchy", "claude_opus_5_6_only", "fail_closed_rc2_enforcement"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5732", "scripts/ext_worker_run.py", "data/model_pareto_db.json", "cartography/KAIZEN_CHANGELOG.md"],
    },
    {
        "id": "LPI-442",
        "kind": "research_insight",
        "ts_utc": "2026-12-31T09:32:00Z",
        "text": "SOP-22 GPU Architecture and Kernel Unlock from weft-loom#99: O(1)-parallel-depth edge-colored sparse matching-Cayley transport; triple-audited (AUDIT-DELTA2-ASTRA83C 35661a7d07f0) and SHIPPED LIVE as Moissanite-Labs/weft-loom#100 @ dff19b15c35e (8/8 CI PASS, fresh clone 15/15 SHA OK, 183,728 checks, 56/56 muts, 4/4 GPU custody byte-identical; honest K1/K2/K3 FAIL plus exact S5/A6 representation obstruction).",
        "status": "SHIPPED",
        "active_operators": ["sparse_matching_cayley_transport", "edge_colored_lie_closure", "o1_depth_state_transport"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5757", "Moissanite-Labs/weft-loom#100", "cartography/EXPERIMENTATION_QUEUE.md row 684", "SHIP_ASTRA83_RECEIPT.md (49cef52af94a)"],
    },
    {
        "id": "LPI-447",
        "kind": "pi_directive",
        "ts_utc": "2026-12-31T11:15:00Z",
        "text": "PI reinstatement of persistent Tier-A @kaizen-neon-core (gemini-4-neon-xhigh) for continuous Hyperspheric Torus-Knot plus Caelis 3-body Cayley bare-operator weaving, K-07..K-12 epistemic health checks and T^0 Mind Crystal maintenance, plus launch of SAVANT-4M-SWEEP-13 (opencode-go/subq-savant-1.5 --sweep-4m) auditing the full Dec 24-31 corpus for compaction drops, stalled PI insights and unacted Sweep #12 leads.",
        "status": "ALIVE",
        "active_operators": ["kaizen_neon_core_persistent_tier_a", "savant_4m_compaction_recovery_sweep", "mind_crystal_t0_maintenance"],
        "pointers": ["cartography/PI_IDEAS_LEDGER.md:5769", "scratch/sprint_dec24/SAVANT_4M_SWEEP_13_REPORT.md (9e1cdbbcbaf8)", "scratch/sprint_dec24/SAVANT_4M_SWEEP_13_RECEIPT.md (4fd930cb9302)", "cartography/crystals/kaizen-core.md", "cartography/kaizen_watermark.json"],
    },
]

# validate each new row parses and matches the 7-field schema
schema = {"id", "kind", "ts_utc", "text", "status", "active_operators", "pointers"}
for r in rows:
    json.dumps(r)  # serializable
    assert set(r.keys()) == schema, (r["id"], set(r.keys()))

with open(path, "a") as f:
    for r in rows:
        f.write(json.dumps(r, ensure_ascii=False) + "\n")

# full-file validation: every line parses, IDs unique
ids = []
with open(path) as f:
    for i, line in enumerate(f, 1):
        line = line.strip()
        if not line:
            continue
        d = json.loads(line)
        ids.append(d["id"])
print("total rows:", len(ids), "unique:", len(set(ids)))
for t in ["LPI-428", "LPI-429", "LPI-430", "LPI-433", "LPI-434", "LPI-442", "LPI-447"]:
    print(t, "present" if t in ids else "ABSENT")
