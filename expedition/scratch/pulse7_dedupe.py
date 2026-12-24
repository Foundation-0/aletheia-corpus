#!/usr/bin/env python3
"""Pulse #7 strict deduplication against alphaxiv_portal_state.json and frontier_portals.md."""
import json
import re
from pathlib import Path

STATE_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json")
PORTALS_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md")

hot_ids = [
    "2612.17333", "2612.supersonic-fracture-interatomic-potential", "2612.16126",
    "2612.17346", "2612.17324", "2612.16349", "2612.17181", "2612.17172",
    "2612.16566", "2612.boundary-jets-inverse-differential-equations", "2612.12474",
    "2612.15445", "2612.15631", "2612.alternating-profiles-inverse-differential-equations",
    "2612.16981", "2612.16782", "2612.16256", "2612.17335", "2612.14712",
    "2612.17323", "2612.17232", "2612.16310", "2612.17284", "2612.16851",
    "2612.16892", "2612.17171", "2612.stochastic-rounding", "2612.17776",
    "2612.16706", "2612.17277", "2612.checkjson-llm-tool-call-repair", "2612.11711",
    "2612.17230", "2612.17132", "2612.16984", "2612.16914",
    "2612.self-supervised-spike-sorting-clustering", "2612.17084",
    "2612.anime-restoration-line-selective-supersampling", "2612.17347",
    "2612.17285", "2612.17343", "2612.15069", "2612.16584", "2612.16161",
    "2612.13193", "2612.16243", "2612.16438", "2612.14811", "2612.17289",
]

foryou_ids = [
    "2611.37098", "2610.02945", "2612.00414", "2612.17333", "2610.36207",
    "2612.10505", "2612.11578", "2612.supersonic-fracture-interatomic-potential",
    "2612.12537", "2612.04434", "2612.16126", "2611.19437", "2612.05894",
    "2612.15239", "2612.mono-monostatic-polyhedron-exact-certification", "2612.01131",
    "2612.04720", "2611.18798", "2612.09066", "2612.16407", "2612.05960",
    "2612.10752", "2611.29524", "2611.36858", "2612.01111", "2612.04443",
    "2612.01557", "2612.ideal-mhd-toroidal-equilibria-stability",
    "2612.uniform-log-concavity-partition-inequalities", "2611.33208",
    "2611.28108", "2612.03976", "2611.19809", "2612.12173", "2612.05752",
    "2612.00687", "2611.29381", "2612.02528", "2611.31045", "2612.16111",
    "2611.19755", "2611.38364", "2611.29185", "2611.19478", "2612.10083",
    "2612.11388", "2612.04226", "2612.08531", "2611.37113", "2612.11539",
]

discover_q1 = [
    ("2612.01389", "Less Random, More Incoherent: Greedy Hadamard Alignment for LLM Quantization"),
    ("2611.37100", "Localizing and Fixing the Instability of Hadamard Rotations on 4-bit Vision Transformers"),
    ("2612.13265", "How Predictable Is Expert Routing in MoE Models?"),
    ("2612.07467", "Lean-Blockchain Agentic Coding: Certifying Existing Python in Lean 4"),
    ("2612.14168", "LePallas: Lean-Assisted Formal Verification of TPU Pallas Kernels"),
    ("2612.lean-formalization-riemann-lindelof-hypothesis", "A Lean 4 formalization of Littlewood's theorem: RH implies Lindelof"),
    ("2611.04447", "Formalizing PTX in Lean to Prove GPU Kernel Correctness"),
    ("2612.11658", "A resolvent based Pohozaev identity for the spectral fractional Laplacian"),
    ("2610.19845", "Resolvent Expansions at All Spectral Thresholds for 3D Discrete Schrodinger Operators"),
    ("2611.07410", "Spectral symmetry fingerprints in equivariant representations"),
    ("2610.33860", "Numina Fuse: Interactive Autoformalization in Lean 4"),
    ("2611.27359", "Trotter Error Bounds in Lean 4 with a Cancellation-Aware Analysis of the Fourth-Order Suzuki Formula"),
    ("2612.12992", "FacetMoE: Rethinking MoE Training for Fine-Grained Experts"),
    ("2610.32229", "Training an MoE LLM in MXFP4: How We Closed the Gap to BF16"),
]

discover_q2 = [
    ("2503.18514", "Polyregular Model Checking"),
    ("2604.11935", "Polyregular equivalence is undecidable in higher-order types"),
    ("2609.05005", "A Computational Obstruction to Swapping Area and Dinv: An Automata-Theoretic View of the q,t-Catalan Symmetry"),
    ("1810.08760", "Polyregular Functions"),
    ("2105.08358", "Comparison-free polyregular functions"),
    ("2409.07882", "N-polyregular functions arise from well-quasi-orderings"),
    ("2212.11631", "On the growth rate of polyregular functions"),
    ("2207.07450", "Z-polyregular functions"),
    ("2606.14521", "Exact Lyapunov spectra of affine cellular automata and the parity rule on networks"),
    ("2610.34096", "Computing functions through the orbits of dynamical systems: the case of cellular automata"),
    ("2611.09317", "Stable probabilistic emulation of partially observed dynamical systems"),
    ("2505.22968", "Categorical Lyapunov Theory II: Stability of Systems"),
    ("2610.05626", "On global Lyapunov functions being Morse"),
]

discover_q3 = [
    ("2609.hierarchy-recovery-holonomy-contextuality", "Three Layers of Realisation: Hierarchy Recovery, Holonomy, Information, Contextuality and Categorical Dynamics"),
    ("2610.22710", "Area Theorems for Quantum Error Correction"),
    ("2609.13065", "Error Correction in a Distributed Quantum Computer"),
    ("2608.02773", "Quantum error correction at ultra-low overhead"),
    ("2609.19162", "Holomorphic Quantum Error Correction Codes"),
    ("2607.20534", "Quantum error correction and biological error correction: A structural analogy between qubits and neurons"),
    ("2610.03399", "Optimizing quantum error correction through error attribution"),
    ("2609.04121", "Quantum thermalization achieves optimal approximate quantum error correction"),
    ("2609.15059", "Fermionic quantum error correction is never free"),
    ("2611.05047", "QECert: Formal Foundations for Quantum Error-Correction Theory in Lean"),
    ("2612.07034", "SynQBench: Hardware-Grounded Synthetic Benchmarks for Neural Quantum Error Correction Decoders"),
    ("2612.08566", "ChatQEC: An Assistant for Quantum Error Correction"),
    ("2611.26447", "Scaling classical hardware for accurate real-time quantum error correction"),
    ("2610.18124", "Local error correction prolongs time-crystalline memory"),
    ("2609.03825", "Energetic Costs of Subspace Quantum Error Correction"),
    ("2609.15612", "Reducing Decoding Latency in Quantum Error Correction by Early Starting Clustering"),
    ("10.64898/2026.09.21.753161", "A systems-level model of sleep-dependent memory-consolidation failure in neurodegeneration"),
    ("10.64898/2026.09.02.748628", "Hippocampal stimulation timed to memory reactivation shapes human sleep oscillatory dynamics"),
    ("10.64898/2026.08.13.744575", "Claustral pathway coordinates distributed cortical dynamics with hippocampal output during sleep"),
    ("10.64898/2026.08.04.742295", "Dissociable reactivation during NREM and REM sleep supports memory consolidation"),
    ("10.64898/2026.09.15.751731", "Hunger and sleep recruit distinct brain systems to form spatial memory"),
]

state = json.loads(STATE_PATH.read_text())
portals_text = PORTALS_PATH.read_text()

seen = set()
seen_map = state.get("seen_arxiv_ids", {})
if isinstance(seen_map, dict):
    seen.update(seen_map.keys())
elif isinstance(seen_map, list):
    seen.update(seen_map)

for k, v in state.get("ingested_portals", {}).items():
    if isinstance(v, dict) and "arxiv_id" in v:
        seen.add(v["arxiv_id"])

for wkey in ["wave2_reserve", "wave3_reserve", "wave4_reserve", "wave5_ready_to_append", "wave5_reserve", "wave6_reserve"]:
    w = state.get(wkey, {})
    if isinstance(w, dict):
        seen.update(w.keys())

def in_portals(pid: str) -> bool:
    return pid in portals_text

def check_batch(name, items):
    new_items = []
    for item in items:
        pid = item[0] if isinstance(item, tuple) else item
        title = item[1] if isinstance(item, tuple) else ""
        is_seen = pid in seen
        is_fp = in_portals(pid)
        if not is_seen and not is_fp:
            new_items.append((pid, title))
    print(f"=== {name}: {len(new_items)}/{len(items)} NEW ===")
    for pid, title in new_items:
        print(f"  NEW: {pid}" + (f" | {title}" if title else ""))
    return new_items

print(f"Total tracked in state: {len(seen)}")
print("Sample seen_arxiv_ids entry:", next(iter(seen_map.items())) if isinstance(seen_map, dict) and seen_map else type(seen_map))
print("last_pulse_iteration:", state.get("last_pulse_iteration"), "next_portal_number:", state.get("next_portal_number"))

all_candidates = {}
for src, batch in [
    ("hot", hot_ids),
    ("for_you", foryou_ids),
    ("q1_core", discover_q1),
    ("q2_orth_math_dyn", discover_q2),
    ("q3_orth_qec_bio", discover_q3),
]:
    new_items = check_batch(src, batch)
    for pid, title in new_items:
        if pid not in all_candidates:
            all_candidates[pid] = {"sources": [], "title": title}
        all_candidates[pid]["sources"].append(src)
        if title and not all_candidates[pid]["title"]:
            all_candidates[pid]["title"] = title

print(f"\nUNIQUE NEW CANDIDATES ACROSS ALL 5 SOURCES: {len(all_candidates)}")
all_scanned = set(hot_ids) | set(foryou_ids) | {x[0] for x in discover_q1} | {x[0] for x in discover_q2} | {x[0] for x in discover_q3}
print(f"TOTAL UNIQUE SCANNED IDS: {len(all_scanned)}")
