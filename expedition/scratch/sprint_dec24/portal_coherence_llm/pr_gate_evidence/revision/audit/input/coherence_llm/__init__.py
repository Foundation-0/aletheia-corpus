"""Coherence LLM — Plug-and-play Lohe Anatomy, Reversible Virtual-Memory KV,
Platonic Portable Memory, and Audited Zero-Training Geometric Optimizations
for standard HuggingFace CausalLMs.

Quick start::

    from coherence_llm import anatomy, attach_fold_memory, FoldKVCache, PortableVault, optimize

    # 1. Lohe Dynamical Anatomy scan (||w_h||/||x|| kick, RoPE UV/IR bands, PR)
    report = anatomy.scan(model, ["Your calibration text..."], tokenizer=tokenizer)

    # 2. Drop-in M7+M8 Reversible Virtual Memory (3-bit KIVI cold + clean IR radar + IVF/re-basing)
    with attach_fold_memory(model, block_size=32, k_unfold=8, cold_bits=3) as cache:
        out = model.generate(**inputs, past_key_values=cache, max_new_tokens=64)
        print(cache.memory_stats())

    # 3. Gate 18 Portable Memory Vault
    vault = PortableVault.from_cache(cache, source_model="Qwen3-8B")

    # 4. Zero-training structural optimizations
    optimize.apply_split_uv_factoring(model, cut_ratio=0.30)
    optimize.fold_heads_mean_bias(model, report, k_total=32)
"""

__version__ = "0.3.0"

from coherence_llm import anatomy, heal, memory, optimize, portable
from coherence_llm.memory import (
    FoldKVCache,
    FoldKVConfig,
    LivingCache,
    MLAFoldConfig,
    MLAFoldLayer,
    MonoidFoldCache,
    MonoidFoldConfig,
    attach_fold_memory,
    attach_monoid_fold,
)
from coherence_llm.model_adapter import ModelGeometrySpec, inspect_config, inspect_model
from coherence_llm.portable import CrossModelAligner, OutOfSampleCRTChart, PortableVault

__all__ = [
    "__version__",
    "anatomy",
    "heal",
    "memory",
    "portable",
    "optimize",
    "FoldKVConfig",
    "FoldKVCache",
    "attach_fold_memory",
    "MonoidFoldConfig",
    "MonoidFoldCache",
    "attach_monoid_fold",
    "MLAFoldConfig",
    "MLAFoldLayer",
    "LivingCache",
    "OutOfSampleCRTChart",
    "CrossModelAligner",
    "PortableVault",
    "ModelGeometrySpec",
    "inspect_config",
    "inspect_model",
]
