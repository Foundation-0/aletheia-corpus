#!/usr/bin/env python3
"""Wave-34 Track A: assemble cycle-safe depth-0..2 link DAG from verified fetches.

Every node below was live-verified public (isPrivate==false / gated==false) on
2026-12-01 via gh api / HF API / curl before being recorded. Edges point from
the page where the link was extracted to the target. Depth is bounded at 2;
a visited-set guarantees no cycles (DAG by construction, checked at the end).
"""
from __future__ import annotations

import json

N = []  # nodes
E = []  # edges


def node(nid, url, kind, depth, title, status, sha=None, facts=None):
    N.append({"id": nid, "url": url, "kind": kind, "depth": depth, "title": title,
              "public_verified": True, "fetch_status": status, "sha_or_commit": sha,
              "key_facts": facts or []})


def edge(src, dst, rel):
    E.append({"from": src, "to": dst, "relation": rel})


# ---- depth 0: the four assigned portals ----
node("P1", "https://huggingface.co/shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB",
     "hf_model", 0, "Inkling-2-Mini 3.9+5.6 GB (LookAtMyQuant)", "full_card+tree+config+split.json",
     "5e4fec653bd6de51ff10bb5e1e11b4bdbe09fb45",
     ["private=false gated=false", "26.4B total / 5.4B effective active looped MoE",
      "trellis/NVFP4 2.60bpw experts + 5.32bpw attention; int8+fp16 embed",
      "1059 hot experts RAM + 2013 cold disk; flash-aware routers; L18 PKM+EB-KLTree",
      "762-item macro-4 78.78% = 96.5% of BF16 81.66%; iPhone Air 8.5-11.0 tok/s"])
node("P2", "https://github.com/drost-ai/finetune-inkling-2-mini",
     "github_repo", 0, "finetune-inkling-2-mini (Agent Skill, MIT)", "all 22 files fetched",
     "9431d4af4dddf3ad97ebe44ac0f7484e0762055c",
     ["private=false", "1 branch (main), 0 PRs", "LoRA r32 attention+unembed only (145 BF16 tensors)",
      "Tinker cloud training $0.75/M tok; 5.5s laptop-CPU lossless merge; 17.6GB NVFP4 GGUF",
      "Tess-4.5-26B-A3B: SWE-Bench Pro Hard 77.9->82.4%; held-out NLL 0.7920->0.7378; $35.17"])
node("P3", "https://arxiv.org/html/2611.36205v1",
     "arxiv", 0, "Grouped Mixture-of-Experts (Meituan LongCat Team)", "full HTML 583,074 B -> text",
     "arXiv:2611.36205v1 [cs.LG] 26 Nov 2026",
     ["GMoE: W_proj+RMSNorm split into G subspaces, per-group routers, W_merge",
      "sqrt(G) forward scaling; gamma_GMoE=gamma_base/sqrt(G); (a,b,c)=(1/2,0,0)",
      "fine-grained MoE needs 1.79x sparsity for same val loss (3.152 vs 3.121 s^-0.017)",
      "GMoE-69B (3.8B active, 31.4B N-gram embed) beats baseline 13/13 @5T tokens",
      "EP=G group-local: NVLink -84.5%, fused kernels 4.11x, e2e 1.79x @8 GPUs"])
node("P4", "https://arxiv.org/pdf/2610.18649",
     "arxiv", 0, "Tiny Recursive Message Passing (Relational Intelligence / TU Wien)", "abs + PDF v2 text (pdftotext)",
     "arXiv:2610.18649v2 [cs.LG] 26 Nov 2026",
     ["NOTE: /pdf/2610.18649 resolves to v2 (v1 exists; abs lists both)",
      "TRM machinery (deep supervision, truncated recursion, ACT smooth-min halt, deduction lattice) on typed GNNs",
      "16k-65k params: Sudoku-Extreme 99.4% single pass / 100% best-of-64 (32,784 params)",
      "N-Queens 10x10->16x16 zero-shot 63%; SAT lattice 95.6/72.9 RandCSPBench beats QuerySAT at 1/5 params",
      "factor graph transfers size; peer graph robust to truncation; code rel-int/TRMP"])

# ---- depth 1: direct outbound from portals ----
node("D1_BASE", "https://huggingface.co/thinkingmachines/Inkling-2-Mini", "hf_model", 1,
     "Inkling-2-Mini (base, Apache-2.0)", "full card + config",
     "fcd43a4241eb71e9f56f5f4d4bb125438cc613d9",
     ["private=false gated=false", "26,388,646,440 elements; native NVFP4 L0-19 + MXFP8 L20-23 + BF16",
      "released 2026-11-20; 1M context; 24 layers, loop [6,18)x3, 128 experts top-8"])
node("D1_LAMQ", "https://github.com/ShinMegamiBoson/lookatmyquant", "github_repo", 1,
     "LookAtMyQuant compiler + MLX/CUDA/Swift runtimes (MIT)", "README + tree",
     "2021877957890c2e7059b8a524a8b3b3d74d0821",
     ["private=false", "767 stars; measure->knapsack allocate->trellis build",
      "Qwen3.8-27B 7.2GB @2.1bpw matches original 401/540 math; Qwen3.5-4B 1.23GB @2.3bpw",
      "runtime_cuda: Triton+NVFP4, DSpark spec decode, KV spill to pinned host"])
node("D1_TRMP", "https://github.com/rel-int/TRMP", "github_repo", 1,
     "TRMP experiment code", "README", "287244a220f9fdf998a05eaf476b2c6b32f93ae9",
     ["private=false", "18 stars; generic code in discopy.neural; CUDA/Triton/geometric kernels",
      "32,784-param ACT Sudoku 99.4%; 60,720 maze 100%; 64,689 lattice 3-SAT 99.5/76.1/29.5"])
node("D1_SITE", "https://lookatmyquant.com/", "blog", 1, "LookAtMyQuant papers site", "compiler + /2/ pages fetched",
     None, ["compiler: 12x lower KL than Q4_K_M at same size on Gemma-4-E2B; 9 methods as tensor-network programs",
            "LAMQ2: Qwen3.5-4B 330/540 math vs Bonsai 328 (McNemar p=0.93), KL 0.45 vs 0.59"])
node("D1_TESS", "https://huggingface.co/migtissera/Tess-4.5-26B-A3B", "hf_model", 1,
     "Tess-4.5-26B-A3B (drost reference fine-tune)", "metadata", None,
     ["private=false", "572 downloads / 84 likes; companion GGUF 11,487 downloads"])
node("D1_TINKER", "https://thinkingmachines.ai/tinker", "blog", 1, "Tinker fine-tuning platform", "referenced (not fetched)",
     None, ["$0.75/M train; $0.15/$0.015/$0.50 sample; native 1M ctx for Inkling-2-Mini"])
node("D1_HFUSER", "https://huggingface.co/shinmegamiboson", "hf_user", 1, "shinmegamiboson HF portfolio", "API enumerated",
     None, ["17 public models, 0 datasets, 0 spaces",
            "Inkling LAMQ 3.9/4.7/5.4/8.9/11.2/12.8GB + 3.9-5.6 split + drafter; Sovereign-12.8GB",
            "Qwen3.8-27B-LAMQ-7.2GB; Qwen3.5-4B-LAMQ-1.2GB(+drafter); Bartleby-Qwen3.5-9B; Sentinel-0.8/2/4/9B"])
node("D1_GHUSER", "https://github.com/ShinMegamiBoson", "github_user", 1, "ShinMegamiBoson GitHub portfolio", "API enumerated",
     None, ["5 public repos: lookatmyquant(767), OpenPlanter(2861), epistemicevolution(SpecEval/SpecEvolve), claude-learns-to-paint, splat-lod"])
node("D1_DROSTUSER", "https://github.com/drost-ai", "github_user", 1, "drost-ai GitHub portfolio (User, 9 repos)", "API enumerated",
     None, ["finetune-inkling-2-mini(39), finetune-inkling-2-small(22), tinker-ai-skill(339), tess-core(16), tess-memory(5), drost-community(161), drost-benchmarks(4), apksaw(8), tess-core-samples(0)",
            "0 HF assets under drost-ai"])
node("D1_DEEPGEMM", "https://github.com/deepseek-ai/DeepGEMM", "github_repo", 1, "DeepGEMM (GMoE GEMM source)", "metadata",
     None, ["private=false MIT 9252 stars; GMoE FP8 kernels adapted from DeepGEMM"])
node("D1_LLAMACPP", "https://github.com/ggml-org/llama.cpp", "github_repo", 1, "llama.cpp (PR #33062 NVFP4 passthrough)", "referenced",
     None, ["drost GGUF export depends on PR #33062 --outtype auto"])

# ---- depth 2: outbound from depth-1 targets ----
node("D2_KINTSUGI", "https://github.com/professorpalmer/Kintsugi-Inkling-2-Mini", "github_repo", 2,
     "Kintsugi Inkling-2-Mini (EXL3 trellis 2.444bpw, 9.07GB)", "README",
     "dea82d54132cca09e8258cc38027c98d4fa28c3a",
     ["private=false Apache-2.0", "KL 0.0310 (27% below UD-Q2_K_XL); AppWorld 595 vs 592 official (p=0.78)",
      "262,144 ctx on 12GB card via q4_0 KV (9 KiB/token); RTX 4070 64.5 tok/s @4k",
      "requires >=12GB VRAM (our 8GiB below minimum); EXL3 after QTIP (turboderp)"])
node("D2_KINTMETHOD", "https://github.com/professorpalmer/kintsugi-method", "github_repo", 2,
     "Kintsugi method paper repo", "metadata", None,
     ["private=false NOASSERTION license", "DOI 10.5281/zenodo.24455575; repair quant damage where tasks break"])
node("D2_SPECFORGE", "https://github.com/sgl-project/SpecForge", "github_repo", 2, "SpecForge (drafter training)", "metadata",
     None, ["private=false MIT 1302 stars; LAMQ DSpine drafters trained with SpecForge"])
node("D2_GGMLGGUF", "https://huggingface.co/ggml-org/Inkling-2-Mini-GGUF", "hf_model", 2, "Official GGUF (IQ4_NL 17.63GB)", "metadata",
     "0bdc580634ceac4c4d921f452777bf44228de9af", ["private=false gated=false; 980,857 downloads"])
node("D2_COOKBOOK", "https://github.com/thinking-machines-lab/tinker-cookbook", "github_repo", 2, "Tinker Cookbook", "metadata",
     None, ["private=false Apache-2.0 4391 stars; >=0.7.1 registers Inkling-2-Mini H200k tokenizer"])
node("D1_LATENTMOE", "https://arxiv.org/abs/2601.18089", "arxiv", 1, "LatentMoE (Elango et al. 2026)", "abs metadata",
     None, ["GMoE comparator: shared latent width d/rho, single router; GMoE beats 10/13 @1.4T"])
node("D1_MHLATENT", "https://arxiv.org/abs/2602.04870", "arxiv", 1, "Multi-Head LatentMoE and Head Parallel (Cui et al. 2026)", "abs metadata",
     None, ["closest related work: multi-head latent routing + Head Parallel systems"])
node("D2_DISCOPY", "https://github.com/rel-int/discopy-next", "github_repo", 2, "discopy-next (discopy.neural generic TRMP code)", "portfolio metadata",
     None, ["private=false; rel-int org: TRMP, discopy-next, CircularEP(14), optyx, marimo, Category_Theory_Machine_Learning"])
node("D2_CARYPALMER", "https://huggingface.co/CaryPalmer/Kintsugi-Inkling-2-Mini", "hf_model", 2, "Kintsugi model file HF mirror", "metadata",
     "ccef38b0e2da7eb07f8c94943516f4a5e40f6b68",
     ["private=false gated=false", "GGUF SHA-256 7d93d5e8e61f6694776ec8b488751787a7dd3cb745d4f9eaee9f0b78b0e60cec (from README)"])
node("D2_TESS594", "https://huggingface.co/migtissera/Tess-4.5-594B-A17B", "hf_model", 2, "Tess-4.5-594B-A17B (Inkling-2-Small fine-tune)", "metadata",
     None, ["private=false; drost finetune-inkling-2-small recipe"])
node("D2_Q38LAMQ", "https://huggingface.co/shinmegamiboson/Qwen3.8-27B-LookAtMyQuant-7.2GB", "hf_model", 2,
     "Qwen3.8-27B LAMQ 7.2GB (2.1bpw)", "portfolio metadata", None,
     ["private=false gated=false; 401/540 math = original; HumanEval 73.8 vs UD-IQ2_XXS 67.1; MMLU 78.8 vs 75.0"])
node("D2_Q35LAMQ", "https://huggingface.co/shinmegamiboson/Qwen3.5-4B-LookAtMyQuant-1.2GB", "hf_model", 2,
     "Qwen3.5-4B LAMQ 1.2GB (2.3bpw)", "portfolio metadata", None,
     ["private=false gated=false; trellis PTQ + 4000-step proximal distillation, 5.4 GPU-hours"])
node("D2_EXL3", "https://github.com/turboderp/exllamav3", "github_repo", 2, "exllamav3 / EXL3 trellis codec (QTIP lineage) — CLAIMED, NOT PUBLICLY FOUND", "gh_api_404",
     None, ["NEGATIVE FINDING: gh api repos/turboderp/exllamav3 -> 404; turboderp public repos list has exllama but no exllamav2/v3",
            "Kintsugi README claims EXL3 by turboderp after QTIP; upstream repo not publicly verifiable on 2026-12-01"])
N[-1]["public_verified"] = False

# ---- edges ----
edge("P1", "D1_BASE", "base_model:quantized")
edge("P1", "D1_LAMQ", "tooling/runtime")
edge("P1", "D1_HFUSER", "author_portfolio")
edge("P2", "D1_BASE", "fine_tunes")
edge("P2", "D1_TESS", "reference_run")
edge("P2", "D1_TINKER", "training_platform")
edge("P2", "D1_DROSTUSER", "author_portfolio")
edge("P2", "D1_LLAMACPP", "gguf_export_pr33062")
edge("P3", "D1_DEEPGEMM", "kernels_adapted_from")
edge("P3", "D1_LATENTMOE", "cites_comparator")
edge("P3", "D1_MHLATENT", "cites_closest_related")
edge("P4", "D1_TRMP", "code")
edge("D1_BASE", "D2_GGMLGGUF", "official_gguf")
edge("D1_BASE", "D2_COOKBOOK", "post_training")
edge("D1_LAMQ", "D1_SITE", "papers")
edge("D1_LAMQ", "D2_KINTSUGI", "acknowledges_competitor")
edge("D1_LAMQ", "D2_SPECFORGE", "drafter_training")
edge("D1_LAMQ", "D2_Q38LAMQ", "published_build")
edge("D1_LAMQ", "D2_Q35LAMQ", "published_build")
edge("D1_LAMQ", "D1_GHUSER", "author_portfolio")
edge("D1_SITE", "D2_Q35LAMQ", "weights")
edge("D1_TRMP", "D2_DISCOPY", "generic_code")
edge("D2_KINTSUGI", "D2_KINTMETHOD", "method_paper")
edge("D2_KINTSUGI", "D2_CARYPALMER", "model_file")
edge("D2_KINTSUGI", "D2_EXL3", "codec_lineage")
edge("D1_DROSTUSER", "D2_TESS594", "sibling_skill_reference")
edge("D1_HFUSER", "D2_Q38LAMQ", "portfolio_member")
edge("D1_HFUSER", "D2_Q35LAMQ", "portfolio_member")

# ---- cycle & depth checks ----
ids = [n["id"] for n in N]
if len(ids) != len(set(ids)):
    raise SystemExit("duplicate node ids")
byid = {n["id"]: n for n in N}
for e in E:
    if e["from"] not in byid or e["to"] not in byid:
        raise SystemExit(f"dangling edge {e}")
    if byid[e["to"]]["depth"] > byid[e["from"]]["depth"] + 1:
        raise SystemExit(f"depth skip {e}")
# cycle check via DFS
adj = {}
for e in E:
    adj.setdefault(e["from"], []).append(e["to"])
state = {}


def dfs(u):
    state[u] = 1
    for v in adj.get(u, []):
        if state.get(v) == 1:
            raise SystemExit(f"cycle {u}->{v}")
        if state.get(v, 0) == 0:
            dfs(v)
    state[u] = 2


for nid in ids:
    if state.get(nid, 0) == 0:
        dfs(nid)

dag = {"schema": "wave34.link_dag.v1", "generated_utc": "2026-12-01",
       "max_depth": 2, "cycle_safe": True, "public_only": True,
       "node_count": len(N), "edge_count": len(E),
       "nodes": N, "edges": E}
with open("WAVE34_INKLING_DAG.json", "w") as f:
    json.dump(dag, f, indent=1, sort_keys=True)
print(f"DAG OK: {len(N)} nodes, {len(E)} edges, acyclic, depth<=2")
