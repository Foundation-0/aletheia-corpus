# Wave-2 CPU prep receipt · 2026-12-25

- **GO** for target-only Nanbeige4.3-3B Q4_K_M, batch 1 at 8,192 tokens on the local 8 GiB RTX 3080 Laptop. **NO-GO** for resident BF16 at ≥4,096 tokens. Cloud compute/storage/paid egress **$0.00 / $0.00 / $0.00**.
- **4,169,800,704** params (3,149,011,968 outside both vocab matrices), hidden 3,072, 22 shared layers × 2 passes, 44 KV slots, causal GQA 48Q/8KV × 128 and full Q/K RoPE. An official separate DFlash2 drafter has 872,445,184 params.
- **Disk** BF16 shards 8,339,624,728 B, full BF16 repo 8,362,019,637 B, Q4 target 2,793,675,360 B, Q4 draft 513,918,176 B. **VRAM budget** BF16 weights 8,339,601,408 B plus 738,197,504 B FP16 KV at 4K. At 8K, Q4 file budget plus FP16 KV is 4,270,070,368 B (3.976813 GiB) before runtime buffers.
- Apache-2.0 permits commercial use and quantized redistribution under `ahrazzle/...` with the license, change notices and applicable upstream notices. Transformers 5.24.0 / torch 2.15.0 has no native Nanbeige mapping, and this upstream code imports a removed module. [Audit and pinned sources](wave2_prep/NANBEIGE43_PREP_PLAN.md)
- Exact CPU checks in `-I -B`, `-I -O -B`, `-I -B -W error` each passed **134,608 checks across 20 groups** with byte-identical stdout and zero bare assertions. [Oracle](wave2_prep/lop3_mu4_prep/ref_lop3_mu4.py) · [Verifier and tie diagnostic](wave2_prep/lop3_mu4_prep/verify_cpu_ref.py)
- [CUDA draft](wave2_prep/lop3_mu4_prep/lop3_mu4_kernel.cu) compiled offline for SM 8.6 with CUDA 13.4.92. The plane kernel has four partition LOP3s, four POPCs and 24 registers with no spills. Stable sparse compaction and fixed-order FP32 FMA target the PR #43 tie flip. All 41/192 Dory L4+SAM differences came from one prompt. Per-step logits and GPU parity, speed and logging overhead remain unmeasured. [Kernel contract and shadow gates](wave2_prep/lop3_mu4_prep/README.md)

## Later local RTX 3080 runs

```bash
cd "$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/lop3_mu4_prep"
mkdir -p .build
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B verify_cpu_ref.py --emit-fixture .build/fixture.txt
CUDA_VISIBLE_DEVICES="" nvcc -std=c++17 -arch=sm_86 --ftz=false -DWAVE2_SMOKE lop3_mu4_kernel.cu -o .build/wave2_smoke
CUDA_VISIBLE_DEVICES=0 ./.build/wave2_smoke .build/fixture.txt
cd ..
# With CUDA-enabled Nanbeige-capable llama.cpp and the pinned GGUF staged locally.
CUDA_VISIBLE_DEVICES=0 llama-cli -m ./Nanbeige4.3-3B-Q4_K_M.gguf -ngl 99 -fa on -c 8192 -ctk f16 -ctv f16 --jinja --temp 0 -n 128 -p 'Explain grouped-query attention in two sentences.'
```

Prep used empty CUDA visibility, zero GPU executions, zero Lean builds, zero weight downloads and zero paid calls.
