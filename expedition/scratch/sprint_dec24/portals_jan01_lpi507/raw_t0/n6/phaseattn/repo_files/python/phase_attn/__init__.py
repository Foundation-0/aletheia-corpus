"""PhaseAttn: Co-Rotating Pre-RoPE Gauge KV-Cache Compression, PhaseLoRA, & Shared-Carrier Swarm Memory."""

from phase_attn.cache import PhaseAttnCache, PhaseAttnConfig, PRESETS
from phase_attn.cartridge import (
    compose_gemma4_cartridges,
    pack_phasepkt_cartridge,
    parse_iswa_slot,
    serialize_iswa_slot,
    shift_gemma4_keqv_rope_blocks,
    unpack_phasepkt_cartridge,
)
from phase_attn.diagnostics import measure_rope_gauge_physics
from phase_attn.gauge import extract_wo_column_norms, rope_rewind, rope_unwind
from phase_attn.lattices import (
    get_codebook,
    make_randomized_hadamard,
    pack_indices,
    unpack_indices,
)
from phase_attn.lora import (
    KV_INVARIANT_TARGET_MODULES,
    PHASE_LORA_TARGET_MODULES,
    STEPhaseAttnCache,
    effective_linear_column_norms,
    is_kv_invariant_lora,
    ste_lattice_quantize,
    ste_llamacpp_e8_quantize,
    unwrap_backbone,
)
from phase_attn.multipole import (
    MultipoleArchive,
    attend_l4_consolidated,
    build_multipole_archive,
    consolidate_l4_sleep,
    multipole_attention,
)
from phase_attn.observatory import (
    compute_auroc,
    compute_ei_phase_portrait,
    parse_observatory_log,
    simulate_moe_router_thermodynamics,
)
from phase_attn.packet import load_phase_packet, save_phase_packet
from phase_attn.receipts import canonical_receipt_hash, seal_receipt, verify_receipt

__version__ = "4.0.0"

__all__ = [
    "KV_INVARIANT_TARGET_MODULES",
    "MultipoleArchive",
    "PHASE_LORA_TARGET_MODULES",
    "PRESETS",
    "PhaseAttnCache",
    "PhaseAttnConfig",
    "STEPhaseAttnCache",
    "__version__",
    "attend_l4_consolidated",
    "build_multipole_archive",
    "canonical_receipt_hash",
    "compose_gemma4_cartridges",
    "compute_auroc",
    "compute_ei_phase_portrait",
    "consolidate_l4_sleep",
    "effective_linear_column_norms",
    "extract_wo_column_norms",
    "get_codebook",
    "is_kv_invariant_lora",
    "load_phase_packet",
    "make_randomized_hadamard",
    "measure_rope_gauge_physics",
    "multipole_attention",
    "pack_indices",
    "pack_phasepkt_cartridge",
    "parse_iswa_slot",
    "parse_observatory_log",
    "rope_rewind",
    "rope_unwind",
    "save_phase_packet",
    "seal_receipt",
    "serialize_iswa_slot",
    "shift_gemma4_keqv_rope_blocks",
    "simulate_moe_router_thermodynamics",
    "ste_lattice_quantize",
    "ste_llamacpp_e8_quantize",
    "unpack_indices",
    "unpack_phasepkt_cartridge",
    "unwrap_backbone",
    "verify_receipt",
]
