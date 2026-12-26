#!/usr/bin/env python3
"""Update alphaxiv_portal_state.json for Pulse 4 (2026-12-12) with strict invariants."""
from __future__ import annotations

import json
import pathlib
import re
from collections import Counter

STATE_PATH = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json")
FP_PATH = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md")
STEP18_PATH = pathlib.Path(
    "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/ff4388e9-357e-4cc3-aeaa-b0cbbaf1438d/.system_generated/steps/18/output.txt"
)
TS = "2026-12-12T14:29:00Z"

HOT_IDS = [
    "2612.supersonic-fracture-interatomic-potential", "2612.17333", "2612.16126", "2612.17346",
    "2608.19748", "2612.17181", "2612.17324", "2612.15445", "2612.16349", "2612.17172",
    "2612.12474", "2612.16256", "2612.17335", "2612.16782", "2612.15631", "2612.16851",
    "2612.stochastic-rounding", "2612.17313", "2612.16981", "2612.14811", "2612.14712",
    "2612.17277", "2612.17232", "2612.15069", "2612.16892", "2612.13552", "2612.16914",
    "2612.15488", "2612.17294", "2612.17300", "2612.17323", "2612.17132", "2612.16879",
    "2612.17284", "2612.17239", "2612.16356", "2612.13385", "2612.16310",
    "2612.semg-movement-intent-rehabilitation", "2612.16243", "2612.16107", "2612.15199",
    "2612.17171", "2612.17319", "2612.16505", "2612.16829", "2612.15485", "2612.17334",
    "2612.16566", "2612.13193", "2612.15470",
]
FYP_IDS = [
    "2611.37098", "2610.02945", "2612.00414", "2612.16126", "2610.36207", "2612.10505",
    "2612.11578", "2612.17333", "2612.12537", "2612.04434", "2612.supersonic-fracture-interatomic-potential",
    "2611.19437", "2612.05894", "2611.16775", "2612.15239", "2612.mono-monostatic-polyhedron-exact-certification",
    "2612.01131", "2612.04720", "2611.18798", "2612.09066", "2612.16407", "2612.05960",
    "2612.10752", "2611.29524", "2611.36858", "2612.01111", "2612.01557", "2612.04443",
    "2612.ideal-mhd-toroidal-equilibria-stability", "2611.17776", "2612.uniform-log-concavity-partition-inequalities",
    "2611.33208", "2611.28108", "2612.03976", "2611.19809", "2612.12173", "2612.05752",
    "2612.00687", "2611.29381", "2612.02528", "2611.19755", "2611.31045", "2612.16111",
    "2611.38364", "2611.29185", "2611.19478", "2612.10083", "2612.11388", "2612.04226", "2612.08531",
]
Q_QUANT = [
    "2610.31412", "2610.27699", "2603.11021", "2611.22721", "2610.41822", "2610.14745",
    "2610.00432", "2610.04490", "2606.10531", "2606.10520", "2607.08643", "2611.00403",
    "2612.11878", "2610.37336", "2506.13771", "2401.06118",
]
Q_BYTE = [
    "2608.04678", "2611.05255", "2610.05978", "2608.03599", "2608.15454", "2605.12928",
    "2401.13660", "2212.10544", "2610.12495", "2610.22906", "2611.31790", "2512.15586",
    "2105.13626", "2603.03583",
]
Q_GPU = [
    "2609.30059", "2610.36848", "2606.26453", "2608.21157", "2611.03517", "2611.30027",
    "2611.09722", "2609.36800", "2611.04447", "2610.34907", "2610.37200", "2611.04331",
    "2612.06990", "2611.26268", "2609.16389", "2612.13790", "2611.04222", "2609.33074",
    "2608.02611", "2512.09196",
]
Q_CAD = [
    "2612.09474", "2612.16158", "2611.02433", "2611.28853",
    "2612.tracking-callout-occurrences-drawing-revisions", "2609.25615", "2608.11793",
    "2607.27558", "2609.35242", "2611.28646", "2607.08891", "2508.18733", "2505.23395",
    "2610.19571", "2609.12723", "2611.38814", "2611.02659", "2611.24681", "2612.10499",
]
Q_LEAN = re.findall(r"\[ID=([^\]]+)\]", STEP18_PATH.read_text())

INGESTED_PULSE4 = {
    "Portal 573": {
        "arxiv_id": "2612.11878",
        "novelty": "N1",
        "pillars_hit": 3,
        "portal": 573,
        "status": "ingested",
        "title": "PRQ: Vector Quantization with Pseudo-Random Implicit Codebooks",
        "top_pillars": [
            "optimization_quantization(14)",
            "architecture_silicon(5)",
            "verification_swarm(1)",
        ],
    },
    "Portal 574": {
        "arxiv_id": "2611.09722",
        "novelty": "N1",
        "pillars_hit": 3,
        "portal": 574,
        "status": "ingested",
        "title": "FOSCAR: Accelerating Decode Attention over 2- and 4-Bit KV Caches through Affine Folding",
        "top_pillars": [
            "architecture_silicon(12)",
            "optimization_quantization(12)",
            "verification_swarm(2)",
        ],
    },
    "Portal 575": {
        "arxiv_id": "2611.30027",
        "novelty": "N1",
        "pillars_hit": 4,
        "portal": 575,
        "status": "ingested",
        "title": "Faster than FP8 Without FP4 Hardware: 4-bit KV-Cache Decoding on Hopper GPUs",
        "top_pillars": [
            "optimization_quantization(9)",
            "architecture_silicon(7)",
            "verification_swarm(2)",
            "pure_math_formal(1)",
        ],
    },
    "Portal 576": {
        "arxiv_id": "2611.05255",
        "novelty": "N1",
        "pillars_hit": 4,
        "portal": 576,
        "status": "ingested",
        "title": "DeepMem: Going Deeper With Memories",
        "top_pillars": [
            "architecture_silicon(5)",
            "optimization_quantization(4)",
            "pure_math_formal(1)",
            "verification_swarm(1)",
        ],
    },
    "Portal 577": {
        "arxiv_id": "2608.26334",
        "novelty": "N1",
        "pillars_hit": 3,
        "portal": 577,
        "status": "ingested",
        "title": "ProofEvolve: Neuro-Symbolic Evolution for Formal Automated Theorem Proving",
        "top_pillars": [
            "pure_math_formal(6)",
            "verification_swarm(5)",
            "architecture_silicon(2)",
        ],
    },
    "Portal 578": {
        "arxiv_id": "2612.16158",
        "novelty": "N1",
        "pillars_hit": 4,
        "portal": 578,
        "status": "ingested",
        "title": "AutoMind-DCAD: Precise Geometric Question Answering on Engineering Drawings with DXF-Native Geometric Understanding",
        "top_pillars": [
            "architecture_silicon(4)",
            "optimization_quantization(4)",
            "pure_math_formal(1)",
            "verification_swarm(1)",
        ],
    },
}

WAVE4_RESERVE = {
    "2612.tracking-callout-occurrences-drawing-revisions": {
        "full_text_fetched": True,
        "status": "queued_wave4",
        "title": "Tracking Callout Occurrences Across Engineering Drawing Revisions (Pin2pin.ai / NJUST; 19.30mm vs 29.65mm STEP counterexample + 0/30 PDF-text & 0/86 VLM joint pair bound)",
    },
    "2603.11021": {
        "full_text_fetched": False,
        "status": "queued_wave4",
        "title": "Leech Lattice Vector Quantization for Efficient LLM Compression (Qualcomm AI Research)",
    },
    "2611.00403": {
        "full_text_fetched": False,
        "status": "queued_wave4",
        "title": "MXCode: Vector Quantization for MX-Native Inference at Scale (Microsoft)",
    },
    "2612.13790": {
        "full_text_fetched": False,
        "status": "queued_wave4",
        "title": "BiTonic: Unlocking NVFP4 KV Cache for Long-Context LLM Decoding on FP8 Tensor Cores (USTC / Tencent)",
    },
    "2609.25615": {
        "full_text_fetched": False,
        "status": "queued_wave4",
        "title": "Evidence-gated multimodal parsing and vectorization of architectural floor plans (Tsinghua)",
    },
    "2610.37200": {
        "full_text_fetched": False,
        "status": "queued_wave4",
        "title": "PipeLink: Contract-Guided Linking of GPU Kernel Components (Peking University)",
    },
}

NEW_QUERIES = [
    {
        "pillar_cluster": "pulse4_quant_lattice_codebooks",
        "query": "Compact LLM quantization using lattice codebooks or sub-2-bit vector quantization",
    },
    {
        "pillar_cluster": "pulse4_byte_constant_state",
        "query": "Non-attention or constant-state byte-level language model architectures",
    },
    {
        "pillar_cluster": "pulse4_hopper_wgmma_triton",
        "query": "GPU Hopper WGMMA and Triton kernel optimization for deep learning inference or training",
    },
    {
        "pillar_cluster": "pulse4_lean4_proof_synthesis",
        "query": "Formal verification and Lean 4 proof synthesis or automated theorem proving",
    },
    {
        "pillar_cluster": "pulse4_cad_vector_drawings",
        "query": "CAD and vector engineering drawing extraction or geometric parsing",
    },
]


def main() -> None:
    state = json.loads(STATE_PATH.read_text())
    fp_txt = FP_PATH.read_text()
    fp_ids = set(re.findall(r"\b\d{4}\.\d{4,5}\b", fp_txt)) | set(
        re.findall(r"\b26\d{2}\.[a-z0-9][a-z0-9-]{4,}\b", fp_txt)
    )

    seen = state["seen_arxiv_ids"]
    ingested_ids = {v["arxiv_id"] for v in INGESTED_PULSE4.values()}

    # Safety check: 0 overlap with existing seen_arxiv_ids or frontier_portals.md
    for aid in ingested_ids:
        if aid in seen:
            raise RuntimeError(f"Duplicate ingested ID already in state: {aid}")
        if aid in fp_ids:
            raise RuntimeError(f"Duplicate ingested ID already in frontier_portals.md: {aid}")

    all_pulled = []
    for lst in (HOT_IDS, FYP_IDS, Q_QUANT, Q_BYTE, Q_GPU, Q_LEAN, Q_CAD):
        for aid in lst:
            if aid not in all_pulled:
                all_pulled.append(aid)

    added_new = 0
    for aid in all_pulled:
        if aid in seen:
            continue
        if aid in ingested_ids:
            seen[aid] = {"first_seen_utc": TS, "status": "ingested"}
        elif aid in WAVE4_RESERVE:
            seen[aid] = {"first_seen_utc": TS, "status": "queued_wave4"}
        elif aid in fp_ids:
            seen[aid] = {"first_seen_utc": TS, "status": "prior_frontier_portal"}
        else:
            seen[aid] = {"first_seen_utc": TS, "status": "triaged_skip"}
        added_new += 1

    # Ensure every ingested and wave4 reserve ID is in seen
    for aid in ingested_ids:
        seen[aid] = {"first_seen_utc": TS, "status": "ingested"}
    for aid in WAVE4_RESERVE:
        if aid not in seen:
            seen[aid] = {"first_seen_utc": TS, "status": "queued_wave4"}
            added_new += 1

    state["ingested_portals"].update(INGESTED_PULSE4)
    state["wave4_reserve"] = WAVE4_RESERVE
    existing_clusters = {q.get("pillar_cluster") for q in state["discover_queries"]}
    for q in NEW_QUERIES:
        if q["pillar_cluster"] not in existing_clusters:
            state["discover_queries"].append(q)

    for feed in state["feeds"]:
        feed["last_pulled_utc"] = TS

    state["last_pulse_iteration"] = 4
    state["last_run_utc"] = TS
    state["next_portal_number"] = 579

    c = Counter(v["status"] if isinstance(v, dict) else v for v in seen.values())
    state["counts"] = {
        "ingested_this_run": len(INGESTED_PULSE4),
        "ingested_total": c["ingested"],
        "prior_frontier_portals_arxiv_ids": c["prior_frontier_portal"],
        "queued_wave2": c["queued_wave2"],
        "queued_wave3": c["queued_wave3"],
        "queued_wave4": c["queued_wave4"],
        "total_tracked_ids": len(seen),
        "triaged_skip": c["triaged_skip"],
    }

    if state["counts"]["ingested_total"] != len(state["ingested_portals"]):
        raise RuntimeError(
            f"Mismatch ingested_total={state['counts']['ingested_total']} vs ingested_portals={len(state['ingested_portals'])}"
        )
    sum_parts = (
        c["ingested"]
        + c["prior_frontier_portal"]
        + c["queued_wave2"]
        + c["queued_wave3"]
        + c["queued_wave4"]
        + c["triaged_skip"]
    )
    if sum_parts != len(seen):
        raise RuntimeError(f"Count partition mismatch: {sum_parts} != {len(seen)} ({dict(c)})")

    STATE_PATH.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    print(f"Updated {STATE_PATH} cleanly! added_new={added_new}")
    print("Counts:", json.dumps(state["counts"], indent=2))


if __name__ == "__main__":
    main()
