import datetime
import json
import re

TS = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
STATE_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json"

with open(STATE_PATH, "r", encoding="utf-8") as f:
    st = json.load(f)

seen = st["seen_arxiv_ids"]

hot_ids = [
    "2612.16126","2612.12474","2612.15445","2612.17333","2605.08755","2612.17346",
    "2612.17324","2612.16349","2612.15069","2612.14811","2612.13552","2612.15631",
    "2612.13385","2612.17172","2612.15488","2612.17313","2612.14712","2612.15228",
    "2612.15470","2612.17181","2612.14378","2612.14983","2612.13193","2612.14021",
    "2612.16256","2612.10354","2612.15485","2612.17335","2612.16579","2612.15249",
    "2612.16318","2612.16621","2612.15199","2612.16958","2612.17246","2612.16782",
    "2612.15909","2612.16851","2612.17224","2612.17277","2612.15486","2612.stochastic-rounding",
    "2612.16584","2612.15491","2612.16120","2612.15277","2612.17232","2612.17283",
    "2612.17072","2612.14636","2612.14240"
]

fy_ids = [
    "2611.37098","2610.02945","2612.10505","2612.15445","2610.36207","2612.11578",
    "2612.12537","2612.15069","2612.04434","2611.19437","2612.13552","2611.16775",
    "2612.05894","2612.15239","2612.mono-monostatic-polyhedron-exact-certification",
    "2612.01131","2612.04720","2611.18798","2611.15783","2612.09066","2612.05960",
    "2612.10752","2611.29524","2612.00414","2611.36858","2612.01111","2612.01557",
    "2612.04443","2612.ideal-mhd-toroidal-equilibria-stability","2611.17776",
    "2612.uniform-log-concavity-partition-inequalities","2611.33208","2611.28108",
    "2612.03976","2611.19809","2612.12173","2612.05752","2612.00687","2611.29381",
    "2612.02528","2611.19755","2611.31045","2612.16111","2611.38364","2611.29185",
    "2611.19478","2612.16407","2612.10083","2612.11388","2612.04226"
]

discover_ids = [
    # Query a
    "2610.15384","2612.06162","2610.27699","2610.34824","2610.30480","2610.21257",
    "2611.08363","2610.39418","2611.40538","2611.05304","2610.03027","2610.10381",
    # Query b
    "2612.15368","2611.36985","2611.proof-compression-quadratic-reciprocity-lean4",
    "2611.shared-representations-scientific-discovery",
    "2612.godel-theorems-proof-compression-agent",
    "2612.quantum-proof-extraction-entanglement-compression",
    "2611.41820","2612.14168","2612.05654","2612.05355","2612.00494","2612.16713",
    "2612.lean-hardware-verification-adversarial-audit","2612.08225","2612.09157",
    # Query c
    "2610.16664","2609.30362","2611.35693","2608.26764","2406.02337","1710.05787",
    "1710.11343","2611.29302","2609.05217","1201.6634","2311.01476","2509.14498",
    "1906.05212","2606.04085","2608.31152"
]

ingested_pulse2 = {
    "2610.27699": {
        "portal": 558,
        "title": "E8-QAT: Efficient 2-Bit Quantization-Aware Training with Implicit Lattice Codebooks",
        "novelty": "N1",
        "pillars_hit": 4,
        "top_pillars": [
            "optimization_quantization(12)",
            "verification_swarm(5)",
            "architecture_silicon(4)",
            "pure_math_formal(3)"
        ]
    },
    "2611.08363": {
        "portal": 559,
        "title": "StrataFlux: Memory-Hierarchy-Native Low-Bit LLM Inference",
        "novelty": "N1",
        "pillars_hit": 3,
        "top_pillars": [
            "architecture_silicon(7)",
            "optimization_quantization(7)",
            "verification_swarm(2)"
        ]
    },
    "2612.lean-hardware-verification-adversarial-audit": {
        "portal": 560,
        "title": "Kernel Acceptance Is Not Enough: Adversarial Vacuity and Mutation Auditing for an Agentic Lean 4 Hardware-Verification Workflow",
        "novelty": "N1",
        "pillars_hit": 5,
        "top_pillars": [
            "pure_math_formal(7)",
            "verification_swarm(6)",
            "optimization_quantization(4)",
            "architecture_silicon(2)",
            "bio_connectome(2)"
        ]
    },
    "2609.30362": {
        "portal": 561,
        "title": "Informational and algebraic renormalization group",
        "novelty": "N1",
        "pillars_hit": 4,
        "top_pillars": [
            "physical_engineering(7)",
            "architecture_silicon(2)",
            "optimization_quantization(2)",
            "pure_math_formal(2)"
        ]
    },
    "2612.15239": {
        "portal": 562,
        "title": "Constant sums of powered distances on a circle and the Nikolov-Rafailov conjecture",
        "novelty": "N1",
        "pillars_hit": 4,
        "top_pillars": [
            "pure_math_formal(6)",
            "optimization_quantization(3)",
            "architecture_silicon(1)",
            "physical_engineering(1)"
        ]
    }
}

queued_wave3 = {
    "2610.39418": "LinQuant: Functional Invariances for Low-Precision Linear Recurrences (MIT)",
    "2611.36985": "Par for the Proof: Agentic Compression of Lean 4 Proofs under Exact Compiler Feedback",
    "2610.16664": "Making LoRA Identifiable: Orthogonal Alignment for Continual Learning (Sony Research)",
    "2609.05217": "Coarse-graining far-from-equilibrium dynamics using oblique projectors (Innsbruck)",
    "2612.06162": "E8Q: Near-Optimal Low-Bit Vector Quantization Leveraging E8 Lattice Geometry",
    "2612.16407": "Positivity of odd diagonal Pade reciprocal coefficients"
}

all_pulled = []
for lst in (hot_ids, fy_ids, discover_ids):
    for pid in lst:
        if pid not in all_pulled:
            all_pulled.append(pid)

newly_added = 0
for pid in all_pulled:
    if pid in ingested_pulse2:
        info = ingested_pulse2[pid]
        seen[pid] = {
            "first_seen_utc": seen.get(pid, {}).get("first_seen_utc", TS),
            "ingested_utc": TS,
            "portal": info["portal"],
            "status": "ingested",
            "title": info["title"]
        }
        newly_added += 1
    elif pid not in seen:
        if pid in queued_wave3:
            seen[pid] = {
                "first_seen_utc": TS,
                "status": "queued_wave3",
                "title": queued_wave3[pid]
            }
        else:
            seen[pid] = {
                "first_seen_utc": TS,
                "status": "triaged_skip"
            }
        newly_added += 1

# Update ingested_portals
for pid, info in ingested_pulse2.items():
    st["ingested_portals"][f"Portal {info['portal']}"] = {
        "arxiv_id": pid,
        "novelty": info["novelty"],
        "pillars_hit": info["pillars_hit"],
        "portal": info["portal"],
        "status": "ingested",
        "title": info["title"],
        "top_pillars": info["top_pillars"]
    }

# Update feeds timestamps
for feed in st.get("feeds", []):
    feed["last_pulled_utc"] = TS

# Append Pulse 2 discover_queries if not present
pulse2_queries = [
    {
        "pillar_cluster": "lattice_ternary_sram_inference",
        "query": "lattice quantization ternary sub-2-bit SRAM L3 cache LLM inference"
    },
    {
        "pillar_cluster": "lean4_proof_compression_hodge",
        "query": "Lean 4 formal verification proof compression hypergraph Hodge Laplacian scientific discovery"
    },
    {
        "pillar_cluster": "wishart_orthogonal_rg_lumpability",
        "query": "Wishart orthogonal continual learning renormalization group coarse-graining lumpability"
    }
]
existing_clusters = {q.get("pillar_cluster") for q in st.get("discover_queries", [])}
for q in pulse2_queries:
    if q["pillar_cluster"] not in existing_clusters:
        st["discover_queries"].append(q)

# Add wave3_reserve (note: full_text_fetched=False for honesty)
st["wave3_reserve"] = {
    pid: {
        "full_text_fetched": False,
        "status": "queued_wave3",
        "title": title
    }
    for pid, title in queued_wave3.items()
}

# Recompute exact counts
status_counts = {}
for v in seen.values():
    s = v.get("status", "unknown")
    status_counts[s] = status_counts.get(s, 0) + 1

st["counts"] = {
    "ingested_this_run": len(ingested_pulse2),
    "ingested_total": status_counts.get("ingested", 0),
    "prior_frontier_portals_arxiv_ids": status_counts.get("prior_frontier_portal", 0),
    "queued_wave2": status_counts.get("queued_wave2", 0),
    "queued_wave3": status_counts.get("queued_wave3", 0),
    "total_tracked_ids": len(seen),
    "triaged_skip": status_counts.get("triaged_skip", 0)
}
st["last_run_utc"] = TS
st["last_pulse_iteration"] = 2
st["next_portal_number"] = 563

# Sort seen_arxiv_ids cleanly
st["seen_arxiv_ids"] = dict(sorted(seen.items()))

with open(STATE_PATH, "w", encoding="utf-8") as f:
    json.dump(st, f, indent=2, sort_keys=False)
    f.write("\n")

print(f"Updated state: TS={TS}, newly_added={newly_added}, counts={st['counts']}, next_portal={st['next_portal_number']}")
