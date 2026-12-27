#!/usr/bin/env python3
"""Build PORTAL_DAG.json, EXCAVATION_FINDINGS.md (<=30L), and SHA256SUMS."""
import hashlib
import json
import pathlib
import re

OUT = pathlib.Path(__file__).resolve().parent
RAW = OUT / "raw"
IP = RAW / "interpose"

harvest = json.loads((RAW / "harvest_all.json").read_text())

def sanitize(s):
    if not isinstance(s, str):
        return s
    return re.sub(r"/home/[A-Za-z0-9_.-]+", "$HOME", s)

# Summarize portal repo inventories
portals = {}
for owner in ["ashhart", "libdense", "colonytech"]:
    sub = [r for r in harvest if r["owner"] == owner]
    nf = [r for r in sub if not r["fork"]]
    fk = [r for r in sub if r["fork"]]
    portals[owner] = {
        "public_repos": len(sub),
        "non_fork_repos": len(nf),
        "fork_repos": len(fk),
        "non_default_branch_repos": [
            {
                "repo": r["name"],
                "default_branch": r["default_branch"],
                "branch_count_fetched": len(r["branches"]),
                "non_default_sample": r["non_default_branches"][:8],
            }
            for r in nf if r["non_default_branches"]
        ],
        "open_pr_repos": [
            {
                "repo": r["name"],
                "open_pr_count_fetched": len(r["open_prs"]),
                "top_prs": [
                    {"number": p["number"], "title": p["title"], "head": p["head"], "user": p["user"]}
                    for p in r["open_prs"][:6]
                ],
            }
            for r in nf if r["open_prs"]
        ],
        "repos": [
            {
                "name": r["name"],
                "fork": r["fork"],
                "stars": r["stars"],
                "language": r["language"],
                "license": r["license"],
                "default_branch": r["default_branch"],
                "pushed_at": r["pushed_at"],
                "has_contributing": r["has_contributing"],
                "branches_fetched": len(r["branches"]),
                "open_prs_fetched": len(r["open_prs"]),
                "readme_bytes": r["readme_len"],
                "url": r["url"],
                "description": (r["description"] or "")[:180],
                "outbound_url_count": len(r["outbound_urls"]),
            }
            for r in sub
        ],
    }

# SOP-19 interposition outputs
interpositions = {}
for f in sorted(IP.glob("*.json")):
    d = json.loads(f.read_text())
    hits = [
        {
            "pillar": p["pillar"],
            "score": p["score"],
            "matched_primitives": [
                m.get("primitive") if isinstance(m, dict) else str(m)
                for m in p.get("matched_primitives", [])
            ],
        }
        for p in d.get("pillar_matrix", [])
        if p.get("hit")
    ]
    rag_top = [
        sanitize(str(r.get("id") or r.get("title") or r))[:120]
        for r in d.get("rag_hits", [])[:5]
    ]
    interpositions[f.stem] = {
        "title": d.get("title"),
        "pillars_hit": d.get("pillars_hit"),
        "pillars_total": d.get("pillars_total"),
        "hits": hits,
        "rag_top5": rag_top,
    }

# Cycle-safe depth-0/1/2 DAG edges
dag_nodes = [
    {"id": "gh:ashhart", "depth": 0, "kind": "github_user", "url": "https://github.com/ashhart", "repos": 43},
    {"id": "gh:libdense", "depth": 0, "kind": "github_org", "url": "https://github.com/libdense", "repos": 39},
    {"id": "gh:colonytech", "depth": 0, "kind": "github_org", "url": "https://github.com/colonytech", "repos": 22},
    {"id": "hf:TensorFold", "depth": 1, "kind": "hf_org", "url": "https://huggingface.co/TensorFold", "models": 86, "top": "Qwen3.8-27B-MLX-4bit (62991 dl), Nemotron-3.5-Lightning-30B-A3B-MLX-4bit (61385 dl), Ergo-TFQ-3.00, DeepSeek-V4.1-Flash-1214-TFQ-Micro-1.00bpw"},
    {"id": "hf:merlin-numa", "depth": 1, "kind": "hf_user", "url": "https://huggingface.co/merlin-numa", "models": 2, "top": "qwen4-35b-a3b-softspace-1t-shadow (140 dl), qwen4-35b-a3b-softspace-1t"},
    {"id": "web:tensorfold.dev", "depth": 1, "kind": "site", "url": "https://tensorfold.dev"},
    {"id": "web:colony.technology", "depth": 1, "kind": "site", "url": "https://colony.technology"},
    {"id": "web:aquariuslab.org/blog/pulsar", "depth": 1, "kind": "paper_blog", "url": "https://aquariuslab.org/blog/pulsar"},
    {"id": "zenodo:25464866", "depth": 2, "kind": "doi", "url": "https://doi.org/10.5281/zenodo.25464866", "title": "aquarius: exact reading and writing in a closed circulation", "date": "2026-12-20", "downloads": 826},
    {"id": "zenodo:24406206", "depth": 2, "kind": "doi", "url": "https://doi.org/10.5281/zenodo.24406206", "note": "densewiki enwik9 88,982,491B (API timed out)"},
    {"id": "zenodo:24443907", "depth": 2, "kind": "doi", "url": "https://doi.org/10.5281/zenodo.24443907", "note": "dense-solver PHP 2.87ms (API timed out)"},
    {"id": "gh:aquariuslab/pulsar", "depth": 2, "kind": "github_repo", "url": "https://github.com/aquariuslab/pulsar"},
    {"id": "gh:lmtlssss/math", "depth": 2, "kind": "github_repo", "url": "https://github.com/lmtlssss/math"},
    {"id": "git:colony/speedrunpapi/exact-llm", "depth": 2, "kind": "proof_module", "url": "https://github.com/colonytech/speedrunpapi/tree/main/proofs/exact-llm"},
    {"id": "gh:MiaAI-Lab/GLM-5.3-EXL3-3x-DGX-Sparks-TensorFold", "depth": 2, "kind": "github_repo", "url": "https://github.com/MiaAI-Lab/GLM-5.3-EXL3-3x-DGX-Sparks-TensorFold"},
    {"id": "gh:pequalnp", "depth": 2, "kind": "site", "url": "https://pequalnp.com"},
]

dag_edges = [
    ("gh:ashhart", "hf:TensorFold", "model_releases"),
    ("gh:ashhart", "web:tensorfold.dev", "homepage"),
    ("gh:ashhart", "gh:MiaAI-Lab/GLM-5.3-EXL3-3x-DGX-Sparks-TensorFold", "TFQ_PR34_KV4_ref"),
    ("gh:libdense", "hf:merlin-numa", "paired_weights"),
    ("gh:libdense", "web:aquariuslab.org/blog/pulsar", "pulsar_core"),
    ("gh:libdense", "gh:colonytech", "shared_softspace_glean_stack"),
    ("gh:libdense", "zenodo:24406206", "densewiki_doi"),
    ("gh:libdense", "zenodo:24443907", "dense_solver_doi"),
    ("gh:libdense", "gh:pequalnp", "dense_dragonslayer"),
    ("gh:colonytech", "web:colony.technology", "homepage"),
    ("gh:colonytech", "zenodo:25464866", "aquarius_2_2_2"),
    ("gh:colonytech", "gh:aquariuslab/pulsar", "pulsar_v1"),
    ("gh:colonytech", "gh:lmtlssss/math", "jointprice_lean"),
    ("gh:colonytech", "git:colony/speedrunpapi/exact-llm", "exact16_cross_isa"),
]

# Verbatim T0 benchmarks & bare operators
benchmarks_t0 = {
    "ashhart/HKV": {
        "head_commit": "29b30469",
        "license": "MIT",
        "dc_box_formula": "UB(q,b) = s_b*(max(q,0)*b_max + min(q,0)*b_min); midpoint = s_b*dot(q,(b_min+b_max)/2)",
        "zero_underestimation_claim": "0/262,144 violations on NousResearch/Meta-Llama-3.1-8B-Instruct L15 65,536 tok (real post-RoPE keys)",
        "qwen4_35b_1m": "peak_gpu 30.97 vs 57.60 GiB stock; full_attn_kv 10.00 MiB vs 25.00 GiB (2,560.0x); decode 62.0 vs 36.4 tok/s (1.70x); prefill 639.4 vs 554.3 tok/s; 8/8 recall; cold resume save 85.9 ms / open 17.0 ms / TTFT 556.1 ms; L4 host 0.000 GiB, NVMe 10.703 GiB; note RSS prefill 29.864 / post-probe 34.318 GiB vs stock 2.857/2.872 GiB",
        "qwen4_kl_64k": "PPL 5.350 vs 5.357 (-0.133%), KL 0.04651 nats, Top-1 91.02% (32K: KL 0.03592, Top-1 92.97%)",
        "deepseek_mla_128k": "15.71 MiB vs 34,560.0 MiB (2,200x), prefill 3,383.4 vs 367.3 tok/s (9.21x), decode 26.0 vs 14.3 tok/s (1.82x); 610K CPU torch_mla 0.582 MiB (1,151x), 1.63 ms open, 99.83% pruned",
        "offload_h2h_64k": "DC-Box 280.5 MiB/q (29.2x vs FlexGen 8,192 MiB, 3.7x vs ShadowKV 1,024 MiB), 0.0 MiB host RAM, Top-32 86.04%, cos 0.8637, 18.85 ms/group",
        "metal_flash_decode": "8-warp Metal int8 kernel ~0.40 ms across 32L Llama-3.1-8B, max parity err 4.45e-4",
    },
    "ashhart/TFQ": {
        "license": "Apache-2.0 (GitHub reports NOASSERTION)",
        "weyl_tfp5": "half w = lut_fp16[(state * 0x61C88647u) >> 21]; PWV5 4 KiB lut_fp16[2048] + 2 KiB lut_e4m3[2048]; XXH64=0xd94ffc03d8b9c9d8; 1.5..5.0 bpw half-bit ladder; FLAG_PER_ROWBLK_RATE per-128-row-block; N(0,1) 2.0b=11.597 dB (+0.270 vs EXLR8), 2.5b=14.514 dB, 3.0b=17.493 dB",
        "tfp6_zero_lut": "IH-4 pure-ALU 4 int8 [-125,+125]/uint32, A8/A16 cos=0.999984; M5 Max 36.85 TFLOPS prefill, 299 GB/s M=4 MTP; GB10 sm_121 106.6 TFLOPS in 18.50 KiB SMEM (0 spills); MI300X 1.87x dequant",
        "llama31_8b_2p5": "KL 0.122527 (-17.02% vs EXLR8 0.147660), PPL 8.5267 vs 8.6240, Top-1 85.53% vs 84.55%",
        "pr34_flag_kv4": "FLAG_KV4=0x10 (Bizuayeu/TFQ b907ad69): MLA latent 512 -> E2M1 + E4M3/16 + f32 row scale (292 B vs 1024 B BF16); RoPE 64 -> E4M3 + f32 (68 B); index 128 -> E4M3 + f32 (132 B); row scale s=max(2^(e-8),2^-126); exact BF16 before s",
    },
    "ashhart/tf-rewind": {
        "license": "MIT",
        "ct_inverse": "S_{t-1} = (S_t - c_t k_t^T)/alpha_t with c_t = beta_t(v_t - alpha_t S_{t-1} k_t) (zero beta singularity); sup min(E_back,E_fwd(r*Delta)) = u_eff^(r*kappa/(r*kappa+1))",
        "qwen38_27b": "2304/2304 heads <=7.78e-5, 160/160 parity across Delta={4,16,32,64,128}; Delta=4: 3.95 ms (9.7 avg steps) vs ReplaySSM Tape 20.38 ms / Full 792.88 ms; ring tape Delta<=64 = 281.3 MiB",
        "thm5_chunk_gemm": "S_P = (S_T - C_tilde K^T)/A_back -> 19.0x faster (0.67 vs 12.67 ms), MaxRelErr 1.29e-6; ChunkGrad 27B@128K 288->93.6-144 GiB",
    },
    "ashhart/mixed-radix-ir": {
        "license": "NONE",
        "bench_n933120": "N=933120=2^8*3^6*5: fused i64 div/mod 1140.97 ms (1.0x) -> Barrett u32 266.70 ms (4.3x) -> i32 gather 8.69 ms (131.2x) -> ping-pong realize 7.75 ms (147.3x) -> binary exp T^18=T^2 o T^16 3.58 ms (318.9x)",
    },
    "ashhart/MCDMA": {
        "license": "Apache-2.0",
        "tb5_4cable": "M5 Ultra 4xTB5: 23.9 GB/s 1-dir, 1 MiB RTT 94 us, 160 KiB RTT 32 us, 64 B RTT 7.7 us; Strix->Spark 4 KiB WRITE 5.710 us / READ 5.220 us",
    },
    "libdense/qwen4-35b-a3b-softspace-1t": {
        "license": "Apache-2.0",
        "rtx3070_sm86": "b=4 70.95 tok/s (6.02x vs 11.79, 4.37 vs 32.90 GiB H2D); b=1 warm 37.55 / cold 27.21 tok/s (--spec-draft 4, 94.23% accept); io_uring 23.87 tok/s in 2.08 GiB RAM (3.2 s boot); active KV 56.88 MiB (b=1) / 62.51 MiB (b=4); SC040 FWHT-4 + D4 lattice 99.83% cos, 1.964x MSE cut; L2 scan 26.73 us @ 1M / 35.52 us @ 10M; sparse mmap recall 0.31 ms @ #999.9B; n2 mLoRA swap 0.4143 ms; scope note: sparse mmap random-access, not serial 1T prefill",
    },
    "libdense/glean-codec": {
        "license": "Apache-2.0",
        "l_magic": "L_MAGIC=59,594,895,360=2^12*3^2*5*7*11*13*17*19, B_RADIX=65536, M_PREC=4096, X_HI=3,905,611,062,312,960; unifies binary/16-way rANS + mixed-radix Lehmer BB-ANS (m in 2..22, 240); 15 Lean 4.37.1 proofs; ~21 KiB 0-import wasm32",
    },
    "libdense/glean-train": {
        "license": "NONE",
        "highlights": "Q16.48 two-pass Gram-Schmidt nullspace proj (d=64..2048, err<=1.61e-13); Q16.48 AdamW + IEEE fp16 stochastic rounding; revact_sp4 1000L rewind memcmp==0; qwen4_prefix_tree N4/N5; 92.17-92.68 Gevals/s on RTX 3070",
    },
    "libdense/softspace-math": {
        "license": "Apache-2.0",
        "counts": "v1.0.1: 49 Lean 4.37.1 modules, 1,635 decls (0 sorry, 0 Mathlib); 35 Andrews-Curtis MS families, AK(3)>=31; Kanamori-McAloon g(4,5)>=179, g(4,6)>=361; qLDPC C10xC6 [[120,18,12]] eta=21.60; FMM <3,4,5>_Z=48, <4,4,4>_Z=49; SHA-256 r=43 MitM 16.86 ms",
    },
    "colonytech/speedrunpapi": {
        "license": "NOASSERTION",
        "exact16_llm": "SmolLM2-135M/360M/1.7B: int16 block-shifted operands + 2-term outlier peel (max logit diff 1.137->0.058, 63/64 cont, PPL 30.5714 vs 30.5717); U8U8 4-prod avoids VPMADDUBSW U8S8 saturation (2*255*128=65280>32767); bit-exact across 7 machines (x86-64/ARM64, f64/f32/i8)",
        "unit_dials": "Mordell (1973) CRT unit sets: sum eps_i/m_i = 1/M (mod 1) -> zero-mul readback; (5,8,13) 45 LUT-6/5 lvls vs (7,8,9) 94/8; (15,17,128) 89/7 vs (15,16,17) 203/12; balanced 4-dial (8,9,11,13) & (1828,1857,1859,1889)",
        "circom_bugs": "Broken witnesses: Num2Bits(254), Decoder(4), MontgomeryAdd(), Edwards2Montgomery(), Pedersen(8) unrestricted",
    },
    "colonytech/glean": {
        "license": "Apache-2.0",
        "pr1_opt": "Open PR #1 (MeganerdDev, feat/glean-010-superopt): 155 Lean 4.35.0 thms; step.lean pinned byte-exact; AOT 11.6x-282x; SL(2,Z) Mat2.pow 3,142.1x @ T=1e6; Knuth-D div128 11.67x CPU / 8.90x WASM; 7-term Horner log2q 6.30x CPU / 12.64x WASM; CUDA CTA fusion 4.02x RTX 3070 (<=26 regs, 0 spills, 0 FMA)",
    },
    "colonytech/softspace": {
        "license": "NOASSERTION (README: CC-BY-4.0 spec + BSD-2-Clause schemas/code)",
        "metrics": "draft-lmtlssss-softspace-05 (doi 10.5281/zenodo.25464671): pass h 57.585 bits/particle; theorem a0 405x EPFL twenty; T4 1M particles 0.4902 ms / 22.04 mJ; M1 Metal 2.50x; creature-lattice-002 247.726M weights layer0 in 73.83 MiB unified RAM (5.038 ms, 14.05 GB/s)",
    },
}

# SOP-23 defects / PR queue
pr_queue = [
    {
        "id": "PRQ-HKV-01",
        "repo": "https://github.com/ashhart/HKV",
        "license": "MIT",
        "has_contributing": False,
        "file": "palimpsest/mlx_x0/l4_archive.py:237-240",
        "blob_sha": "d1ce5208ee33fdcfbefd51a5c191a346c85316a5",
        "defect": "Missing _fp16_scale_ceil(amax): bscale=(amax/127.0).astype(np.float16) uses RNE and rounds DOWN on 1,030/2,000 arbitrary amax samples (e.g. 0.126 -> 127*bscale=0.1259613 < 0.126, ceil=128 clipped to 127) and 1,079 tiny int8*fp16 sweep points, breaking the Zero-Underestimation Theorem. mla.py:103-106 and torch_mla.py:211 already implement _fp16_scale_ceil. Also l4_archive.py lacks Linux posix_fadvise(POSIX_FADV_DONTNEED) fallback.",
        "status": "READY_TO_STAGE",
        "next_action": "Open clean MIT PR reusing _fp16_scale_ceil + exact division ceil(xmax/bscale_f32) (avoiding inv_s 1-ULP error) + regression test.",
    },
    {
        "id": "PRQ-HKV-02",
        "repo": "https://github.com/ashhart/HKV",
        "license": "MIT",
        "has_contributing": False,
        "file": "horizonkv/torch_mla.py:231-233",
        "blob_sha": "47614aebeac17f4e0873c43fe32eaeea4e9c475b",
        "defect": "Uses inv_s = 1.0 / np.maximum(bscale.astype(np.float32)[:, None], 1e-8) then floor/ceil(x * inv_s), which can drift 1 ULP from exact IEEE division xmax / bscale_f32 near integer boundaries.",
        "status": "NEEDS_VERIFICATION",
        "next_action": "Add exact float32/float64 division boundary test before staging PR with PRQ-HKV-01.",
    },
    {
        "id": "PRQ-TFQ-01",
        "repo": "https://github.com/ashhart/TFQ",
        "license": "Apache-2.0 (SPDX NOASSERTION on GitHub API)",
        "has_contributing": False,
        "file": "LICENSE",
        "blob_sha": None,
        "defect": "GitHub license classifier reports NOASSERTION despite Apache-2.0 header text in LICENSE.",
        "status": "NEEDS_VERIFICATION",
        "next_action": "Inspect tail of LICENSE for non-standard wording; low-priority hygiene PR if warranted.",
    },
    {
        "id": "PRQ-LIBDENSE-LIC",
        "repo": "https://github.com/libdense/glean-train",
        "license": "NONE (14 of 35 non-fork libdense repos lack license)",
        "has_contributing": False,
        "file": "LICENSE",
        "blob_sha": None,
        "defect": "Missing LICENSE file in glean-train, swarmchamber-glean, softtriad, etc. (note: 13/34 ashhart non-fork & 2/21 colonytech non-fork also missing LICENSE; TFQ/libdense/softspace/speedrunpapi/minefield show NOASSERTION).",
        "status": "NEEDS_VERIFICATION",
        "next_action": "Do not vendor code from unlicensed repos (T1 governance); cite math/operators only unless Apache-2.0/MIT confirmed.",
    },
]

# SOP-22 ranked unlocks mapped to our 7 pillars
unlocks = [
    {
        "rank": "U-1",
        "lock_pillar": "WD-CSD v5.1 KV decode + orda-aska M1 Max Metal",
        "key_operator": "ashhart/HKV DC-Box (exact min-max UB + midpoint centroid) + absorbed MLA (c_KV:512, k_pe:64) + _fp16_scale_ceil + PR#34 FLAG_KV4 (E2M1+E4M3/16)",
        "ev_cost_q": "high/low (MIT, clean formula, 0 retraining)",
        "law5_obstruction": "Exact UB requires ceiled scale (l4_archive.py bug) & cannot shrink active per-step attention window for dense global synthesis; NVMe latency ~18.9 ms/group on random probes.",
        "stage1_gate": "Benchmark DC-Box + _fp16_scale_ceil on real Dory 2.0 4B K/V blocks (B=16): assert 0/N UB violations + measure I/O reduction vs WD-CSD v5.1 baseline.",
    },
    {
        "rank": "U-2",
        "lock_pillar": "SphereMap-LUT4/LUT2-g64 + ANE Q15.16 + Dory 2.0 4B",
        "key_operator": "ashhart/TFQ Weyl golden-angle QMC trellis (0x61C88647) + FLAG_PER_ROWBLK_RATE half-bit ladder + TFP6 zero-LUT IH-4 ALU int8 decoder",
        "ev_cost_q": "high/med (Apache-2.0, zero LUT bank conflicts on ANE/Metal)",
        "law5_obstruction": "TFP6 targets A8 int8 MMA [-125,+125] (3.0-6.0 bpw sweet spot); below 2.0 bpw SphereMap-LUT2-g64 spherical geometry may dominate IH-4 Gaussian tails.",
        "stage1_gate": "CPU Rate-Distortion test N(0,1) + Dory 2.0 4B layer-0 weights: compare IH-4 zero-LUT vs Weyl 0x61C88647 4 KiB LUT vs SphereMap-LUT4/LUT2-g64 at 2.0/2.5/3.0 bpw.",
    },
    {
        "rank": "U-3",
        "lock_pillar": "SiliKernels + Weft + ANE Q15.16 + math0",
        "key_operator": "colonytech/speedrunpapi exact-16 (2-term outlier peel + U8U8 4-prod avoiding VPMADDUBSW saturation) + Mordell CRT unit sets + libdense/glean-codec L_MAGIC unified rANS/BB-ANS",
        "ev_cost_q": "high/low (CPU-verifiable exact arithmetic + zero-mul CRT)",
        "law5_obstruction": "exact-16 costs 4 int8/f32 products (vs 1 naive matmul) unless targeting bit-exact cross-ISA verification; U8S8 saturation strictly breaks AVX2 parity without U8U8 split.",
        "stage1_gate": "Implement U8U8 2-peel matmul + (5,8,13)/(8,9,11,13) Mordell CRT check on CPU; verify 0 ULP drift vs f64 & test L_MAGIC=59,594,895,360 rANS roundtrip on Weft weights.",
    },
    {
        "rank": "U-4",
        "lock_pillar": "Stage-3 FC-Net / hybrid GDN rewind + orda-aska",
        "key_operator": "ashhart/tf-rewind c_t-inverse S_{t-1}=(S_t-c_t k_t^T)/alpha_t + Thm-5 single-GEMM chunk inversion (19.0x) + ashhart/mixed-radix-ir T^18 binary-exp lowering",
        "ev_cost_q": "med-high/low (MIT, algebraically exact)",
        "law5_obstruction": "Non-stationary decay-drift kappa<<1 breaks fixed-r backward inversion without scalar alpha_t runtime certificate; ring tape uses O(Delta_max) memory.",
        "stage1_gate": "CPU fp32 verification of Theorem-5 chunk inversion vs sequential GDN scan with beta=0.999 spikes & kappa=0.01 flushes (gate: MaxRelErr < 1e-4).",
    },
    {
        "rank": "U-5",
        "lock_pillar": "WD-CSD v5.1 KV + Dory 2.0 4B + SiliKernels + math0",
        "key_operator": "libdense/qwen4-35b-a3b-softspace-1t SC040 FWHT-4 + D4 checkerboard lattice KV (1.964x MSE cut) + SC044 L2 centroid scan + colonytech/glean PR#1 Q32.32 Knuth-D/Horner log2q + N2 orthogonal mLoRA",
        "ev_cost_q": "med/med (Apache-2.0 for qwen4-1t & glean; avoid unlicensed repos)",
        "law5_obstruction": "1T-token claim is sparse mmap random access, NOT serial 1T prefill; q2lm 2.25b without zero degrades SwiGLU coherence; softspace-local-ai metrics RTX 3070 only.",
        "stage1_gate": "CPU eval of FWHT-4 + D4 lattice vs INT8/NVFP4 on Dory 2.0 4B KV tensors (gate: MSE cut >= 1.5x at equal bpw, zero-drift parity) + audit PR#1 Horner log2q on 4096 corners.",
    },
]

dag = {
    "schema": "aletheia.portal_dag.v1",
    "generated_date": "2026-12-26",
    "constraints": {"gpu": 0, "lean_runs": 0, "claude_h4": 0, "git_push": 0},
    "totals": {
        "public_repos": sum(p["public_repos"] for p in portals.values()),
        "non_fork_repos": sum(p["non_fork_repos"] for p in portals.values()),
        "fork_repos": sum(p["fork_repos"] for p in portals.values()),
        "by_owner": {k: {"pub": v["public_repos"], "orig": v["non_fork_repos"], "fork": v["fork_repos"]} for k, v in portals.items()},
    },
    "nodes": dag_nodes,
    "edges": [{"from": a, "to": b, "rel": c} for a, b, c in dag_edges],
    "portals": portals,
    "sop19_interpositions": interpositions,
    "benchmarks_t0": benchmarks_t0,
    "sop23_pr_queue": pr_queue,
    "sop22_unlocks": unlocks,
}

dag_path = OUT / "PORTAL_DAG.json"
dag_text = json.dumps(dag, indent=2)
assert "/home/" not in dag_text, "unix_home_path leak in PORTAL_DAG.json"
dag_path.write_text(dag_text)

# EXCAVATION_FINDINGS.md — strictly <= 30 lines!
findings_lines = [
    "# Portal Excavation: `ashhart/HKV` + `ashhart` + `libdense` + `colonytech` (2026-12-26)",
    "- **Scope & Counts (CPU-only, `0` GPU/Lean/H4/push):** `104` public repos (`90` non-fork, `14` fork) — `ashhart`: `43` (`34` orig, `9` fork; HF `TensorFold`: `86` models), `libdense`: `39` (`35` orig, `4` fork; HF `merlin-numa`: `2`), `colonytech`: `22` (`21` orig, `1` fork); nested links: `tensorfold.dev`, `colony.technology`, `aquariuslab.org/blog/pulsar`, Zenodo `25464866` (`826` dl), `24406206`, `24443907`, `lmtlssss/math`, `aquariuslab/pulsar`, `pequalnp.com`.",
    "- **SOP-9 Non-Default Branches & Open PRs:** `ashhart` (`6` br repos: `TensorFold` `100`+ br / `20`+ PRs incl. `#12129..12133`, `MCDMA` `7` br/`2` PRs, `ATC` `10` br/`2` PRs, `TFQ` `2` br/`2` PRs incl. **`#34 FLAG_KV4`**, `tf-starlight` `26` br/`7` PRs, `NearDAR` `3` br; `tf-myelin` `4` PRs, `PhaseMesh` `2` PRs); `libdense` (`0` non-default br, `0` open PRs); `colonytech` (`glean` `4` br / PR **`#1` `--opt`**, `pbit` PR **`#2` SoftForge-Opt v3**, `denserender` PR `#1`, `frac` `100`+ br, `speedrunpapi` `93` br).",
    "- **License Hygiene (T1):** `13/34` `ashhart`, `14/35` `libdense` (incl. `glean-train`, `swarmchamber-glean`, `softtriad`), and `2/21` `colonytech` non-fork repos have NO license; `TFQ` reports `NOASSERTION` despite Apache-2.0 header text; `HKV` is clean `MIT`, `TensorFold`/`softspace-local-ai`/`qwen4-1t`/`glean-codec`/`softspace-math`/`glean` are `Apache-2.0`.",
    "## High-Signal Bare Operators & Verbatim T0 Numbers (`Stage A -> B`, `K-11`)",
    "- **`ashhart/HKV` (`29b30469`, MIT) -> `WD-CSD v5.1`, `orda-aska`:** `DC-Box` `UB(q,b)=s_b*(max(q,0)*b_max+min(q,0)*b_min)` + midpoint `s_b*dot(q,(b_min+b_max)/2)`, `0/262,144` violations on `Llama-3.1-8B` L15 `65,536` tok, `280.5 MiB/q` (`29.2x` vs FlexGen, `3.7x` vs ShadowKV, `0.0 MiB` host RAM, `86.04%` top-32, `18.85 ms/grp`). `Qwen4-35B-A3B` `1M`: `10.00 MiB` vs `25.00 GiB` KV (`2,560.0x`), peak GPU `30.97` vs `57.60 GiB`, decode `62.0` vs `36.4 tok/s`, `8/8` recall, cold resume `17.0 ms` open / `556.1 ms` TTFT (`34.32 GiB` post-probe RSS vs `2.87 GiB` stock). `DeepSeek-V2-Lite` MLA `128K`: `15.71 MiB` (`2,200x`), prefill `9.21x`, decode `1.82x`; `610K` CPU `torch_mla` `0.582 MiB` (`1,151x`); Metal 8-warp `int8` FlashDecode `~0.40 ms`/32L (`max err 4.45e-4`).",
    "- **`ashhart/TFQ` (`TFP5`/`TFP6`, PR `#34`) -> `SphereMap-LUT4/LUT2-g64`, `ANE Q15.16`, `Dory 2.0 4B`, `WD-CSD v5.1`:** Weyl golden-angle LUT `lut_fp16[(state*0x61C88647u)>>21]` (`4 KiB`, `2.0b=11.597 dB`, `2.5b=14.514 dB`, `3.0b=17.493 dB`; `Llama-3.1-8B` `2.5b` KL `0.122527`, `-17.02%` vs EXLR8) + per-128-row-block `FLAG_PER_ROWBLK_RATE`. `TFP6` zero-LUT `IH-4` ALU `int8` (`[-125,+125]`, `A8/A16 cos=0.999984`, M5 Max `36.85 TFLOPS`, GB10 `106.6 TFLOPS` in `18.50 KiB` SMEM). PR `#34` `FLAG_KV4=0x10`: MLA latent `512` `E2M1`+`E4M3/16`+`f32` (`292 B` vs `1024 B`), RoPE `64` `E4M3`+`f32` (`68 B`), scale `s=max(2^(e-8),2^-126)`.",
    "- **`ashhart/tf-rewind` (MIT) & `mixed-radix-ir` -> `Stage-3 FC-Net`, `orda-aska`, `SiliKernels`:** Singularity-free `S_{t-1}=(S_t-c_t k_t^T)/alpha_t` (`c_t=beta_t(v_t-alpha_t S_{t-1} k_t)`), minimax `u_eff^(r*kappa/(r*kappa+1))`; `Qwen3.8-27B` `2304/2304` heads `<=7.78e-5`, `Delta=4` `3.95 ms` vs ReplaySSM Tape `20.38 ms` / Full `792.88 ms`; Thm-5 single-GEMM `S_P=(S_T-C_tilde K^T)/A_back` **`19.0x`** (`0.67` vs `12.67 ms`, `err 1.29e-6`). `mixed-radix-ir` `N=933120`: `1140.97 ms -> 7.75 ms` (`147.3x` ping-pong) -> `3.58 ms` (`318.9x` `T^18=T^2 o T^16`). `MCDMA` 4xTB5: `23.9 GB/s`, `1 MiB` RTT `94 us`.",
    "- **`libdense/qwen4-35b-a3b-softspace-1t` (`Apache-2.0`) -> `WD-CSD v5.1`, `SiliKernels`, `Dory 2.0 4B`:** RTX 3070 `sm_86` `b=4` `70.95 tok/s` (`6.02x`, `4.37` vs `32.90 GiB` H2D), `b=1` warm `37.55` / cold `27.21 tok/s`, `io_uring` `23.87 tok/s` (`2.08 GiB` RAM, `3.2 s` boot); `SC040` FWHT-4 + `D4` lattice KV (`99.83%` cos, **`1.964x` MSE cut**, `56.88 MiB` active KV); `SC044` L2 scan `26.73 us @ 1M`; sparse `mmap` recall `0.31 ms @ #999.9B` (*not* serial 1T prefill); `q2lm` `2.25b` degrades SwiGLU coherence (opt-in only).",
    "- **`libdense/glean-codec`, `glean-train`, `softspace-math` -> `Weft`, `math0`, `ANE Q15.16`:** `L_MAGIC=59,594,895,360` (`2^12*3^2*5*7*11*13*17*19`) unifies binary/16-way rANS + mixed-radix Lehmer BB-ANS (`m in 2..22, 240`, `0` side-bits, `15` Lean 4.37.1 proofs, `~21 KiB` 0-import wasm32). `glean-train` (`NO LICENSE`): `Q16.48` 2-pass Gram-Schmidt (`<=1.61e-13`), stochastic fp16 AdamW. `softspace-math` v1.0.1 (`Apache-2.0`): `49` Lean modules/`1,635` decls (`35` AC families, `AK(3)>=31`, `g(4,5)>=179`, `g(4,6)>=361`, `C10xC6 [[120,18,12]]` `eta=21.60`, `<3,4,5>_Z=48`, `<4,4,4>_Z=49`, SHA-256 `r=43` `16.86 ms`).",
    "- **`colonytech/speedrunpapi` -> `ANE Q15.16`, `SiliKernels`, `math0`:** `exact-16` (`SmolLM2-135M/360M/1.7B`): `int16` block-shift + **2-term outlier peel** (`max logit diff 1.137->0.058`, `63/64` cont, PPL `30.5714`), **`U8U8` 4-prod** avoids AVX2 `VPMADDUBSW` `U8S8` saturation (`2*255*128=65,280>32,767`), bit-exact across **7 machines** (`f64`/`f32`/`i8`). Mordell (1973) CRT unit sets (`sum eps_i/m_i = 1/M mod 1`, zero-mul readback): `(5,8,13)` `45/5` vs `(7,8,9)` `94/8`; `(15,17,128)` `89/7` vs `(15,16,17)` `203/12`. Circom `Broken`: `Num2Bits(254)`, `Decoder(4)`, `MontgomeryAdd()`, `Edwards2Montgomery()`, `Pedersen(8)`.",
    "- **`colonytech/glean` PR `#1` & `softspace` (`draft-05`) -> `SiliKernels`, `orda-aska`:** PR `#1` (`155` Lean 4.35.0 thms): `SL(2,Z)` `Mat2.pow` `3,142.1x @ T=1e6`, 2-limb Knuth-D `div128` `11.67x` CPU / `8.90x` WASM, 7-term Horner `log2q` `6.30x` CPU / `12.64x` WASM, CUDA CTA fusion `4.02x` RTX 3070 (`<=26` regs, `0` spills/FMA). `softspace`: `pass h` `57.585 b/particle`, `thm a0` `405x`, `creature-lattice-002` M1 Metal `247.726M` wts in `73.83 MiB` (`5.038 ms`).",
    "## SOP-19 Interposition (`portal_ingest_interpose.py`, 8 stripped packets)",
    "- `HKV_DCBox_MLA` `3/7` (opt_quant `s=3`, arch_silicon `s=2`, verif `s=1`); `TFQ_Weyl_TFP6` `2/7` (arch `s=2`, opt `s=1`); `tf_rewind_ct_inv` `4/7` (arch/hist/opt/math `s=1`); `mixed_radix_ir` `1/7` (arch `s=1`); `qwen4_1t_d4_iouring` `4/7` (opt `s=7`, arch `s=4`, math `s=1`, verif `s=1`); `glean_codec_rans_bbans` `1/7` (math `s=2`); `glean_train_and_math` `3/7` (math `s=3`, arch `s=2`, opt `s=1`); `speedrunpapi_exact16_unitdials` `2/7` (opt `s=2`, verif `s=1`).",
    "## SOP-23 Defect & PR Queue",
    "- **`PRQ-HKV-01` (`READY_TO_STAGE`, MIT):** `ashhart/HKV` `palimpsest/mlx_x0/l4_archive.py:237-240` (`d1ce5208`) omits `_fp16_scale_ceil(amax)` (present in `mla.py:103-106` & `torch_mla.py:211`). RNE `float16` rounds DOWN on **`1,030/2,000`** synthetic `amax` (e.g. `0.126 -> 127*bscale=0.1259613 < 0.126`, `ceil=128` clipped to `127`) & `1,079` `int8*fp16` points, violating Zero-Underestimation! Also lacks Linux `posix_fadvise` fallback.",
    "- **`PRQ-HKV-02` (`NEEDS_VERIFICATION`):** `horizonkv/torch_mla.py:231-233` (`47614aeb`) uses `floor/ceil(x * (1.0/bscale))` instead of exact IEEE division `x / bscale` (1-ULP boundary risk). **`PRQ-TFQ-01`:** `TFQ/LICENSE` reports `NOASSERTION`. **`PRQ-LIBDENSE-LIC`:** avoid vendoring from unlicensed repos.",
    "## SOP-22 Ranked Forward Unlocks (`U-1..U-5`, Obstructions & Stage-1 Gates)",
    "- **`U-1` (`WD-CSD v5.1` + `orda-aska`):** DC-Box + `_fp16_scale_ceil` + absorbed MLA + PR `#34` `KV4`. *Obstruction:* RNE bug & bounded active window. *Gate:* `0/N` UB violations on Dory 2.0 4B `B=16` KV + I/O ratio.",
    "- **`U-2` (`SphereMap-LUT4/LUT2-g64` + `ANE Q15.16` + `Dory 2.0 4B`):** Weyl `0x61C88647` + `FLAG_PER_ROWBLK_RATE` + `TFP6` zero-LUT `IH-4`. *Obstruction:* `IH-4` Gaussian tail vs spherical LUT below `2.0 bpw`. *Gate:* CPU R-D @ `2.0/2.5/3.0 bpw`.",
    "- **`U-3` (`SiliKernels` + `Weft` + `ANE Q15.16` + `math0`):** `exact-16` 2-peel `U8U8` + Mordell CRT `(5,8,13)/(8,9,11,13)` + `L_MAGIC` rANS/BB-ANS. *Obstruction:* 4-prod cost unless exact-ISA mode. *Gate:* `0`-ULP vs `f64` + Weft rANS roundtrip.",
    "- **`U-4` (`Stage-3 FC-Net` + `orda-aska`):** `tf-rewind` Thm-5 chunk GEMM + `mixed-radix-ir` `T^18`. *Obstruction:* `kappa<<1` drift needs `alpha_t` cert. *Gate:* CPU `fp32` `beta=0.999` `MaxRelErr<1e-4`.",
    "- **`U-5` (`WD-CSD v5.1` + `SiliKernels` + `math0`):** `SC040` FWHT-4 + `D4` KV lattice + `glean` PR `#1` Knuth-D/Horner `log2q`. *Obstruction:* `q2lm` drops SwiGLU; 1T is sparse mmap. *Gate:* `>=1.5x` MSE cut vs INT8/NVFP4 @ equal bpw.",
    "- **Artifacts:** `$HOME/Projects/expedition/scratch/sprint_dec24/portals_hkv_libdense_colonytech/{EXCAVATION_FINDINGS.md,PORTAL_DAG.json,SHA256SUMS}` (raw fetches in `raw/`).",
]
findings_text = "\n".join(findings_lines) + "\n"
assert len(findings_lines) <= 30, f"Too many lines: {len(findings_lines)}"
assert "/home/" not in findings_text, "unix_home_path leak in EXCAVATION_FINDINGS.md"
findings_path = OUT / "EXCAVATION_FINDINGS.md"
findings_path.write_text(findings_text)

# SHA256SUMS
def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

sums = f"{sha256(findings_path)}  EXCAVATION_FINDINGS.md\n{sha256(dag_path)}  PORTAL_DAG.json\n"
(OUT / "SHA256SUMS").write_text(sums)
print(f"WROTE EXCAVATION_FINDINGS.md ({len(findings_lines)}L, {len(findings_text)}B) sha256={sha256(findings_path)[:16]}")
print(f"WROTE PORTAL_DAG.json ({len(dag_text)}B) sha256={sha256(dag_path)[:16]}")
print(f"WROTE SHA256SUMS")
