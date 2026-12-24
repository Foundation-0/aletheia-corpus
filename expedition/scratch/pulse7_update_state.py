#!/usr/bin/env python3
"""Update alphaxiv_portal_state.json for Pulse #7 cleanly and verify consistency."""
import json
from collections import Counter
from pathlib import Path

STATE_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json")
TS = "2026-12-14T02:30:00Z"

state = json.loads(STATE_PATH.read_text())

state["last_pulse_iteration"] = 7
state["last_run_utc"] = TS
state["next_portal_number"] = 622

for f in state.get("feeds", []):
    f["last_pulled_utc"] = TS

new_queries = [
    {
        "pillar_cluster": "pulse7_core_hadamard_moe_resolvent_equivariant_lean4",
        "query": "Latest papers on Hadamard quantization, MoE routing, spectral resolvents, equivariant 3-body models, and Lean 4 formal theorem proving",
    },
    {
        "pillar_cluster": "pulse7_k12_orth_lyapunov_polyregular_automata_combinatorics",
        "query": "Recent papers on Foster-Lyapunov stability in dynamical systems, polyregular functions and automata, and exact bounds in number theory or combinatorics",
    },
    {
        "pillar_cluster": "pulse7_k12_orth_qec_hardware_symplectic_sleep_bio",
        "query": "Recent papers on quantum hardware and error correction, geometric invariants in physics, and biological sleep memory consolidation",
    },
]
existing_clusters = {q.get("pillar_cluster") for q in state.get("discover_queries", [])}
for q in new_queries:
    if q["pillar_cluster"] not in existing_clusters:
        state["discover_queries"].append(q)

ingested_p7 = {
    "Portal 617": {
        "arxiv_id": "2611.37100",
        "novelty": "N1",
        "pillars_hit": 4,
        "portal": 617,
        "status": "ingested",
        "title": "Localizing and Fixing the Instability of Hadamard Rotations on 4-bit Vision Transformers",
        "top_pillars": [
            "optimization_quantization(3)",
            "architecture_silicon(2)",
        ],
    },
    "Portal 618": {
        "arxiv_id": "2611.27359",
        "novelty": "N1",
        "pillars_hit": 1,
        "portal": 618,
        "status": "ingested",
        "title": "Trotter Error Bounds in Lean 4 with a Cancellation-Aware Analysis of the Fourth-Order Suzuki Formula",
        "top_pillars": [
            "pure_math_formal(1)",
        ],
    },
    "Portal 619": {
        "arxiv_id": "2611.07410",
        "novelty": "N1",
        "pillars_hit": 0,
        "portal": 619,
        "status": "ingested",
        "title": "Spectral symmetry fingerprints in equivariant representations",
        "top_pillars": [
            "pure_math_formal(manual_law5)",
        ],
    },
    "Portal 620": {
        "arxiv_id": "2609.05005",
        "novelty": "N1",
        "pillars_hit": 1,
        "portal": 620,
        "status": "ingested",
        "title": "A Computational Obstruction to Swapping Area and Dinv: An Automata-Theoretic View of the q,t-Catalan Symmetry",
        "top_pillars": [
            "pure_math_formal(1)",
        ],
    },
    "Portal 621": {
        "arxiv_id": "2606.14521",
        "novelty": "N1",
        "pillars_hit": 2,
        "portal": 621,
        "status": "ingested",
        "title": "Exact Lyapunov spectra of affine cellular automata and the parity rule on networks",
        "top_pillars": [
            "optimization_quantization(1)",
            "physical_engineering(1)",
        ],
    },
}
state["ingested_portals"].update(ingested_p7)

wave7_reserve = {
    "2611.05047": {
        "full_text_fetched": False,
        "sop28_orthogonal": True,
        "status": "queued_wave7",
        "title": "QECert: Formal Foundations for Quantum Error-Correction Theory in Lean (HKUST-GZ)",
    },
    "2610.32229": {
        "full_text_fetched": False,
        "status": "queued_wave7",
        "title": "Training an MoE LLM in MXFP4: How We Closed the Gap to BF16 (AMD)",
    },
    "2612.17776": {
        "full_text_fetched": True,
        "status": "queued_wave7",
        "title": "PREMIX: Towards Optimal Caching for Hybrid LLM Serving (UC Berkeley/UW/Harvard/MIT/Perplexity)",
    },
    "2612.boundary-jets-inverse-differential-equations": {
        "full_text_fetched": True,
        "sop28_orthogonal": True,
        "status": "queued_wave7",
        "title": "Boundary jets and algebraic obstructions for inverse differential equations",
    },
    "2610.22710": {
        "full_text_fetched": False,
        "sop28_orthogonal": True,
        "status": "queued_wave7",
        "title": "Area Theorems for Quantum Error Correction (Duke)",
    },
    "2612.13265": {
        "full_text_fetched": False,
        "status": "queued_wave7",
        "title": "How Predictable Is Expert Routing in MoE Models? (AMD/Rutgers/UMD)",
    },
    "2612.11658": {
        "full_text_fetched": False,
        "sop28_orthogonal": True,
        "status": "queued_wave7",
        "title": "A resolvent based Pohozaev identity for the spectral fractional Laplacian",
    },
    "2609.hierarchy-recovery-holonomy-contextuality": {
        "full_text_fetched": False,
        "sop28_orthogonal": True,
        "status": "queued_wave7",
        "title": "Three Layers of Realisation: Hierarchy Recovery, Holonomy, Information, Contextuality and Categorical Dynamics (JHU)",
    },
}
state["wave7_reserve"] = wave7_reserve

# All 49 strictly new IDs from Pulse #7
ingested_ids = {
    "2611.37100": (617, "Localizing and Fixing the Instability of Hadamard Rotations on 4-bit Vision Transformers"),
    "2611.27359": (618, "Trotter Error Bounds in Lean 4 with a Cancellation-Aware Analysis of the Fourth-Order Suzuki Formula"),
    "2611.07410": (619, "Spectral symmetry fingerprints in equivariant representations"),
    "2609.05005": (620, "A Computational Obstruction to Swapping Area and Dinv: An Automata-Theoretic View of the q,t-Catalan Symmetry"),
    "2606.14521": (621, "Exact Lyapunov spectra of affine cellular automata and the parity rule on networks"),
}

triaged_skip_ids = [
    "2612.alternating-profiles-inverse-differential-equations",
    "2612.17084",
    "2612.16161",
    "2612.16438",
    "2612.07467",
    "2610.19845",
    "2610.33860",
    "2612.12992",
    "2503.18514",
    "1810.08760",
    "2105.08358",
    "2409.07882",
    "2212.11631",
    "2207.07450",
    "2610.34096",
    "2611.09317",
    "2505.22968",
    "2610.05626",
    "2609.13065",
    "2608.02773",
    "2609.19162",
    "2607.20534",
    "2610.03399",
    "2609.04121",
    "2609.15059",
    "2612.07034",
    "2612.08566",
    "2611.26447",
    "2610.18124",
    "2609.03825",
    "2609.15612",
    "10.64898/2026.09.21.753161",
    "10.64898/2026.09.02.748628",
    "10.64898/2026.08.13.744575",
    "10.64898/2026.08.04.742295",
    "10.64898/2026.09.15.751731",
]

seen = state["seen_arxiv_ids"]
added = 0
for pid, (pnum, title) in ingested_ids.items():
    if pid not in seen:
        seen[pid] = {
            "first_seen_utc": TS,
            "portal": pnum,
            "pulse": 7,
            "status": "ingested",
            "title": title,
        }
        added += 1

for pid, meta in wave7_reserve.items():
    if pid not in seen:
        seen[pid] = {
            "first_seen_utc": TS,
            "pulse": 7,
            "status": "queued_wave7",
            "title": meta["title"],
        }
        added += 1

for pid in triaged_skip_ids:
    if pid not in seen:
        seen[pid] = {
            "first_seen_utc": TS,
            "pulse": 7,
            "status": "triaged_skip",
        }
        added += 1

# Sort seen_arxiv_ids keys cleanly for diff stability
state["seen_arxiv_ids"] = dict(sorted(seen.items()))

status_counts = Counter(
    v.get("status", "unknown") if isinstance(v, dict) else "unknown"
    for v in state["seen_arxiv_ids"].values()
)
state["counts"] = {
    "ingested_this_run": 5,
    "ingested_total": len(state["ingested_portals"]),
    "own_foundation0_paper": status_counts.get("own_foundation0_paper", 0),
    "prior_frontier_portals_arxiv_ids": status_counts.get("prior_frontier_portal", 0),
    "queued_wave2": status_counts.get("queued_wave2", 0),
    "queued_wave3": status_counts.get("queued_wave3", 0),
    "queued_wave4": status_counts.get("queued_wave4", 0),
    "queued_wave5": status_counts.get("queued_wave5", 0),
    "queued_wave5_ready": status_counts.get("queued_wave5_ready", 0),
    "queued_wave6": status_counts.get("queued_wave6", 0),
    "queued_wave7": status_counts.get("queued_wave7", 0),
    "total_tracked_ids": len(state["seen_arxiv_ids"]),
    "triaged_skip": status_counts.get("triaged_skip", 0),
}

STATE_PATH.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
print(f"Added {added} new IDs. Updated counts:", json.dumps(state["counts"], indent=2))
