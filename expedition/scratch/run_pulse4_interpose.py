#!/usr/bin/env python3
"""Run Turn-0 7-pillar portal_ingest_interpose.py on Pulse 4 K-11 full-text candidates."""
from __future__ import annotations

import json
import pathlib
import subprocess

TEXT_DIR = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse4_texts")
TOOL = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py"

CANDIDATES = [
    (
        "2612.11878",
        "PRQ: Vector Quantization with Pseudo-Random Implicit Codebooks",
        "High-dimensional vector quantization via lookup-free implicit pseudo-random codebooks. "
        "Proves dimension-doubling rate-distortion inequality c_ub(2d) < c_lb(d) for all d >= 3 against "
        "Zador universal lower bound and lattice quantizers (D4, E8, Barnes-Wall Lambda16, Leech Lambda24) "
        "on isotropic Gaussian sources. Reconstructs d-dimensional packed 4-bit E2M1 codewords on the fly "
        "in registers via 1-2 32-bit linear congruential generator integer multiply-adds z = (a*s + b) mod 2^32 "
        "with shared block microscales and zero stored codebook memory or memory lookup, supporting 1-bit to 3-bit "
        "weights, IVF nearest-neighbor search, quantization-aware distillation, and fused tensor-core GEMM kernels.",
    ),
    (
        "2611.09722",
        "FOSCAR: Accelerating Decode Attention over 2- and 4-Bit KV Caches through Affine Folding",
        "Exact algebraic affine folding of group-shared scale and zero-point offset parameters across bilinear "
        "matrix-product reductions C = A(s*q + z) via operand-folding and accumulator-folding, eliminating "
        "per-element dequantization instruction-issue bottlenecks by factor 2*h_q/g while preserving exact arithmetic "
        "equivalence under online softmax normalization. Combines bit-level mantissa injection and direct subnormal "
        "placement (0x4300|q -> q+128 BF16 on Hopper; q -> q/2 E2M1 and q*2^-9 E4M3 on Blackwell) with warp-specialized "
        "TMA/wgmma/tcgen05 tensor-core GPU pipelines.",
    ),
    (
        "2611.30027",
        "Faster than FP8 Without FP4 Hardware: 4-bit KV-Cache Decoding on Hopper GPUs",
        "Roofline instruction-issue budget characterization (~7 thread instructions per byte at peak HBM bandwidth) "
        "for low-bit matrix-vector decode kernels without native 4-bit tensor-core silicon. Eliminates shared-memory "
        "roundtrips and bank conflicts via write-time permutation layout, wgmma operand transposition keeping decoded "
        "fragments in registers, affine scale/offset folding, and exact 5-instruction bitwise embedding of E2M1 4-bit "
        "values into E4M3 8-bit floating-point tensor-core operands with regrouped 32-element block scales.",
    ),
    (
        "2611.05255",
        "DeepMem: Going Deeper With Memories",
        "Causal dyadic multiscale sequence operator separating lossless exact-bit transport from compressed semantic "
        "abstraction. Constructs an exact algebraically invertible lifting subband transform on bipolar bit-plane "
        "carriers K^(0) in {-1,+1}^8 preserving constant total scalar coefficients 8T across resolutions, paired with "
        "constant-state gated outer-product fast-weight linear recurrence M_t = gamma_t M_{t-1} + k_t v_t^T, "
        "parameter-tied iterative shared-state bottleneck refinement, and shifted causal super-resolution unpacking "
        "preventing future-span leakage.",
    ),
    (
        "2608.26334",
        "ProofEvolve: Neuro-Symbolic Evolution for Formal Automated Theorem Proving",
        "Kernel-verified evolutionary closure over partial AND-OR proof directed acyclic graphs (DAGs) in a "
        "behaviorally indexed strategy archive. Preserves verified sub-DAGs from incomplete derivation attempts via "
        "kernel-checked partial-closure fitness, extracts closed sub-DAGs into a monotonically growing persistent "
        "typed theorem schema library L_t subseteq L_{t+1}, and performs typed schema recombination exposing residual "
        "premises as new subgoals with formal soundness invariance under a dependent type-theory kernel (Lean 4).",
    ),
    (
        "2612.16158",
        "AutoMind-DCAD: Precise Geometric Question Answering on Engineering Drawings with DXF-Native Geometric Understanding",
        "Invertible fixed-precision radix-1000 numeric serialization of vector CAD primitive graphs (DXF entities, "
        "coordinates, arcs, lines, layers at 0.001 mm resolution) compressing raw geometry streams 7.7x (166k -> 21.6k "
        "tokens), paired with a bidirectional geometry encoder, zero-initialized gated cross-attention bridges selectively "
        "attached to full-attention layers of a hybrid linear-recurrence/attention backbone, and progressive multi-stage "
        "length-scaling curriculum, alongside an empirical ceiling showing 52.5% neural failure on exact geometric computation.",
    ),
    (
        "2612.tracking-callout-occurrences-drawing-revisions",
        "Tracking Callout Occurrences Across Engineering Drawing Revisions",
        "Exact geometric counterexample and channel-capacity impossibility bound for engineering drawing callout-to-instance "
        "tracking across revisions. Constructs a rigid-frame STEP point-to-face correspondence reversal where a changed "
        "physical part occurrence undergoes smaller Euclidean displacement (19.30 mm) than a preserved occurrence (29.65 mm), "
        "ruling out any shared absolute-distance threshold; proves exact 0/30 joint-credit impossibility for four deterministic "
        "PDF text-extraction profiles whose outputs remain byte-identical across controlled geometric leader/wire edits, "
        "and measures 0/86 joint state-and-location pair recovery by raster vision-language baselines.",
    ),
]

out = {}
for pid, title, stripped in CANDIDATES:
    body_path = TEXT_DIR / f"{pid}.body.txt"
    cmd_raw = [
        "python3", "-I", "-B", TOOL,
        "--title", title,
        "--file", str(body_path),
        "--top-k", "8",
        "--json",
    ]
    p_raw = subprocess.run(cmd_raw, capture_output=True, text=True, check=False)
    cmd_st = [
        "python3", "-I", "-B", TOOL,
        "--title", f"[Stage-B] {title}",
        "--text", stripped,
        "--top-k", "8",
        "--json",
    ]
    p_st = subprocess.run(cmd_st, capture_output=True, text=True, check=False)
    if p_raw.returncode != 0 or p_st.returncode != 0:
        print(f"ERR {pid}: raw_rc={p_raw.returncode} st_rc={p_st.returncode}")
        print(p_raw.stderr[:300], p_st.stderr[:300])
        continue
    d_raw = json.loads(p_raw.stdout)
    d_st = json.loads(p_st.stdout)
    out[pid] = {"title": title, "stripped": stripped, "raw": d_raw, "stage_b": d_st}

    def fmt_pillars(d):
        ps = d.get("pillars") or d.get("pillar_scores") or []
        hits = []
        if isinstance(ps, list):
            for p in ps:
                cnt = p.get("hit_count", 0) or len(p.get("matched_primitives", []))
                if cnt > 0:
                    hits.append(f"{p.get('pillar_id', p.get('id'))}({cnt})")
        elif isinstance(ps, dict):
            for k, v in ps.items():
                if v:
                    hits.append(f"{k}({v})")
        return hits

    print("=" * 78)
    print(f"{pid} — {title}")
    print("  RAW pillars:", fmt_pillars(d_raw))
    print("  STG-B pillars:", fmt_pillars(d_st))
    for label, d in [("RAW", d_raw), ("STG-B", d_st)]:
        rh = d.get("rag_hits") or d.get("archive_hits") or []
        top = [(h.get("node_id") or h.get("id"), round(h.get("score", 0), 3)) for h in rh[:5] if isinstance(h, dict)]
        print(f"  {label} RAG top5:", top)

out_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse4_interpose_raw.json")
out_path.write_text(json.dumps(out, indent=2))
print(f"\nSaved {out_path} ({out_path.stat().st_size} B)")

