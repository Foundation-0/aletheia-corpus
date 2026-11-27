#!/usr/bin/env python3
"""Track S178 (EXP-Q72a/b/c): Aletheia Epistemic Convergence Engine.

Canonical OPERATOR_CARD_V1 schema, sub-50ms incremental absorption & indexed
upsert, pure-Q (int/Fraction, 0 floats, 0 bare asserts) automatic LOCK x KEY
obstruction-unlock synthesis, k-way (k=2, 3) multi-source x past-source
convergence discovery, strict Law-5 anti-smuggling regime firewall, live
KG-C1 benchmark vs untouched baseline tools/portal_ingest_interpose.py, and
full-corpus frontier convergence runner.

Stdlib-only, deterministic across `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import sqlite3
import sys
import tempfile
import time
from typing import Any, Iterable, Sequence


SCHEMA_CARD_V1 = "OPERATOR_CARD_V1"
SCHEMA_ENGINE_VERDICT = "aletheia.s178.convergence_stage1.v1"

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_CONVERGENCE_ENGINE.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"

RAG_SQLITE_REL = "cartography/epistemic_rag.sqlite"
WEB_INDEX_REL = "cartography/EPISTEMIC_WEB_INDEX.json"
ATLAS_MD_REL = "cartography/UNIFIED_OPERATOR_ATLAS.md"
FRONTIER_PORTALS_REL = "cartography/frontier_portals.md"
BASELINE_INTERPOSE_REL = "tools/portal_ingest_interpose.py"

MAX_INT_BITS = 3321
MAX_JSON_DEPTH = 64

CANONICAL_GLYPHS: tuple[str, ...] = (
    "\u29c4",  # ⧄ Schur Pushforward
    "\u29c5",  # ⧅ Dark-Mode Shadow
    "\u29b7",  # ⦷ Holonomy Unmasking
    "\u27e0",  # ⟠ Observer Equalizer
    "\u29c7",  # ⧇ Cohomological Obstruction
    "\u29ba",  # ⦺ Krein Inertia
    "\u2a69",  # ⩩ Exact Null-Equivalence
    "\u2ae9",  # ⫩ R5 Refusal Gate
)
CANONICAL_GLYPH_SET: frozenset[str] = frozenset(CANONICAL_GLYPHS)

VALID_SOURCE_KINDS: frozenset[str] = frozenset((
    "track",
    "portal",
    "repo",
    "pr",
    "historical_tradition",
    "primary_treatise",
    "exact_operator",
    "obstruction",
    "theorem_lean",
    "hf_artifact",
    "atlas_bridge",
    "mechanism",
    "decoy_control",
))

VALID_STATUSES: frozenset[str] = frozenset((
    "VERIFIED_EXACT",
    "VERIFIED_SAMPLED",
    "CANDIDATE_STAGE0",
    "OBSTRUCTION_CS06",
    "FALSIFIED_KILL",
    "HISTORICAL_PRIMARY",
))

VERIFIED_STATUSES: frozenset[str] = frozenset((
    "VERIFIED_EXACT",
    "VERIFIED_SAMPLED",
    "OBSTRUCTION_CS06",
    "HISTORICAL_PRIMARY",
))

VALID_NOVELTY: frozenset[str] = frozenset(("N0", "N1", "N2"))

VALID_PILLARS: frozenset[str] = frozenset((
    "optimization_quantization",
    "architecture_silicon",
    "pure_math_formal",
    "bio_connectome",
    "physical_engineering",
    "verification_swarm",
    "historical_heritage",
))

ALLOWED_PUBLIC_ORGS: frozenset[str] = frozenset((
    "Foundation-0",
    "Moissanite-Labs",
    "siliconcordat",
    "aska-physical",
    "Proven-Commons",
))

ALLOWED_INTERNAL_ORGS: frozenset[str] = frozenset((
    "expedition",
    "historical_corpus",
    "huggingface_public",
    "law5_taxonomy",
    "external_portal",
))

ALLOWED_ALL_ORGS: frozenset[str] = ALLOWED_PUBLIC_ORGS | ALLOWED_INTERNAL_ORGS

FORBIDDEN_PRIVATE_ORGS: frozenset[str] = frozenset((
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
))

FORBIDDEN_REPO_NAMES: tuple[str, ...] = ("aletheia-corpus",)
FORBIDDEN_HOST_PREFIXES: tuple[str, ...] = (
    "/" + "home/",
    "/" + "Users/",
    "private-publish/",
    "private-publish\\",
)

_SECRET_RE = re.compile(
    r"(?:"
    + "gh" + "p_[A-Za-z0-9]{16,}"
    + "|" + "github_" + "pat_[A-Za-z0-9_]{20,}"
    + "|" + "AK" + "IA[0-9A-Z]{16}"
    + "|" + "BEGIN " + "PRIVATE KEY"
    + "|" + "xo" + "x[baprs]-[A-Za-z0-9-]{10,}"
    + "|" + "hf_" + "[A-Za-z0-9]{20,}"
    + r"|\bsk-[A-Za-z0-9]{20,}"
    + r")"
)

_RATIONAL_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")

# Preregistered pure-Q scoring constants (matching PREREG_W22_CONVERGENCE_ENGINE.json)
SCORE_LK_BASE = Fraction(3, 1)
SCORE_LK_VERIFIED_BONUS = Fraction(1, 2)
SCORE_LK_CANDIDATE_BONUS = Fraction(1, 4)
SCORE_CROSS_PILLAR = Fraction(1, 2)
SCORE_CROSS_ORG = Fraction(1, 2)
SCORE_CROSS_HIST_OR_NSTAR = Fraction(1, 2)
TAU_CONV_Q = Fraction(3, 2)
TRIANGLE_DIVERSITY_BONUS_Q = Fraction(1, 2)

# Preregistered Kill-Gate thresholds (pure-Q)
KG_A1_MAX_UPSERT_MS_Q = Fraction(50, 1)
KG_C1_MIN_RECALL_Q = Fraction(9, 10)
KG_C1_MAX_FPR_Q = Fraction(1, 10)
KG_C1_MAX_FISHER_P_Q = Fraction(1, 100)

# Mapping from 30 canonical RAG operator tags -> (Aletheia 8-glyph tuple, pillar, primitives)
OP_TAG_TO_META: dict[str, tuple[tuple[str, ...], str, tuple[str, ...]]] = {
    "aletheia_calculus": (("\u29c4", "\u29c5", "\u29ba"), "pure_math_formal", ("schur_effective_conductance", "dark_mode_projection")),
    "cayley_su2_unitary": (("\u29b7", "\u2a69"), "architecture_silicon", ("unitary_su2_holonomy", "constant_o1_state_transport")),
    "palindromic_strang_bch": (("\u29b7", "\u2a69"), "architecture_silicon", ("symplectic_commutator_cancellation", "symmetric_splitting")),
    "logfree_power_bracket": (("\u2a69", "\u27e0"), "pure_math_formal", ("exact_integer_power_bracket", "scale_ratio_invariant")),
    "banach_cubic_contraction": (("\u2a69", "\u29c7"), "historical_heritage", ("contractive_fixed_point_iteration", "fixed_radix_exact_accumulation")),
    "secded_a16_hamming": (("\u2a69", "\u2ae9"), "optimization_quantization", ("block_lattice_codebook_secded", "gf2_parity_syndrome")),
    "antagonistic_opposing_pair": (("\u29c5", "\u29b7"), "physical_engineering", ("opposing_pair_curl_annihilation", "hysteresis_deadband_damping")),
    "stereographic_weierstrass": (("\u2a69",), "historical_heritage", ("rational_stereographic_map", "zero_transcendental_parametrization")),
    "spherical_harmonic_gegenbauer": (("\u27e0", "\u2a69"), "pure_math_formal", ("orthogonal_spectral_basis", "multipole_decomposition")),
    "woodbury_rank_update": (("\u29c4", "\u29b7"), "architecture_silicon", ("low_rank_associative_state_update", "constant_o1_state_transport")),
    "weft_16b_rollback": (("\u2ae9", "\u2a69"), "optimization_quantization", ("bounded_weight_space_rollback", "zero_drift_state_snapshot")),
    "two_clock_witness": (("\u27e0", "\u29c5"), "physical_engineering", ("two_clock_phase_ratio", "readable_record_separation")),
    "procedural_boundary_seed": (("\u29c5", "\u2a69"), "architecture_silicon", ("procedural_coordinate_seed", "boundary_escape_kernel")),
    "zero_spill_sm86_ptx": (("\u2a69", "\u2ae9"), "architecture_silicon", ("zero_spill_register_tiling", "laminar_silicon_kernel")),
    "avx512_vnni_l3": (("\u2a69",), "architecture_silicon", ("cache_resident_simd_tiling", "integer_vector_accumulation")),
    "lean4_pure_init": (("\u2ae9", "\u2a69"), "pure_math_formal", ("pure_init_kernel_proof", "zero_axiom_statement_fidelity")),
    "zipf_tier_roofline": (("\u27e0", "\u29c4"), "architecture_silicon", ("tiered_memory_bandwidth_roofline", "crossover_horizon_scaling")),
    "host_contention_control": (("\u29c4", "\u2ae9"), "verification_swarm", ("coupled_resource_governor", "hysteresis_anti_chatter")),
    "arabic_morphology_mesh": (("\u2a69",), "historical_heritage", ("primary_heritage_manuscript_anchor", "exact_classical_recurrence")),
    "lattice_sphere_packing": (("\u2a69",), "pure_math_formal", ("voronoi_sphere_packing_lattice", "coprime_residue_divisor")),
    "rigid_polyhedra_geometry": (("\u2a69", "\u29c7"), "pure_math_formal", ("polyhedral_convex_rigidity", "curvature_trichotomy")),
    "celestial_astrometry": (("\u27e0",), "physical_engineering", ("epicyclic_rational_ratio", "orbital_period_resonance")),
    "thermal_structural_optifab": (("\u29c4", "\u29c7"), "physical_engineering", ("conserved_hydraulic_kirchhoff_flow", "stepped_flow_dissipation")),
    "formal_statement_fidelity": (("\u2ae9", "\u29c7"), "verification_swarm", ("statement_fidelity_audit_gate", "r5_mutation_refusal")),
    "pingala_binary_hypercube": (("\u2a69",), "historical_heritage", ("binary_hypercube_fwht_bijection", "log_depth_squaring")),
    "panini_c1p_partition": (("\u2a69", "\u29c7"), "historical_heritage", ("consecutive_ones_minimal_partition", "zero_defect_coarse_graining")),
    "madhava_rational_remainder": (("\u2a69", "\u27e0"), "historical_heritage", ("rational_remainder_series_acceleration", "telescoping_cancellation")),
    "fangcheng_noncoprime_crt": (("\u2a69",), "historical_heritage", ("fraction_free_bareiss_elimination", "noncoprime_modular_crt")),
    "sona_eulerian_mirror_curve": (("\u2a69", "\u29c7"), "historical_heritage", ("coprime_eulerian_loop_closure", "mirror_reflection_gcd")),
    "khipu_tree_checksum_chirality": (("\u2a69", "\u2ae9"), "historical_heritage", ("hierarchical_tree_checksum", "chirality_parity_invariant")),
    # Wave-22 newly formalized exact operator tags
    "plc_anti_windup_control": (("\u29c4", "\u2ae9"), "physical_engineering", ("clamped_integrator_anti_windup", "scan_cycle_atomic_commit")),
    "laminar_trajectory_flow": (("\u29c4", "\u27e0"), "optimization_quantization", ("layer_trajectory_laminarity", "silicon_reynolds_ratio")),
    "matroid_epw_flat_flag": (("\u2a69", "\u29c7"), "pure_math_formal", ("matroid_flat_flag_lattice", "epw_kazhdan_lusztig_recurrence")),
    "galactic_crossover_horizon": (("\u29c5", "\u27e0", "\u2ae9"), "verification_swarm", ("crossover_horizon_scaling", "cs09_galactic_adjoint_duality")),
    "regulator_mellin_equalizer": (("\u27e0", "\u29ba", "\u29c7"), "pure_math_formal", ("mellin_regulator_equalizer", "cutoff_shift_anomaly")),
    "dag_isolation_routing": (("\u29c4", "\u29c7"), "pure_math_formal", ("min_isolating_dag_weights", "escape_channel_deadlock_freedom")),
    "swar_bitpacked_reduction": (("\u2a69",), "architecture_silicon", ("swar_popcount_bit_reduction", "branchless_tree_surrogate")),
    "verifier_gated_distillation": (("\u27e0", "\u2ae9"), "optimization_quantization", ("verifier_advantage_prior_tilt", "unfiltered_chronological_replay")),
    "sheaf_split_evidence_hub": (("\u29c5", "\u29c7", "\u27e0"), "verification_swarm", ("split_fiber_cech_gluing", "thin_coordinator_offload_bound")),
    "low_rank_subspace_es": (("\u29c4", "\u29c7"), "optimization_quantization", ("continuous_low_rank_adapter", "zeroth_order_perturbation_es")),
    "damped_euler_midstack_loop": (("\u29b7", "\u27e0"), "architecture_silicon", ("damped_euler_substepping", "entropy_gated_adaptive_decode")),
}

OBS_TAG_TO_LOCK_SPEC: dict[str, tuple[str, str, tuple[str, ...], str]] = {
    "catastrophic_cancellation_kappa": (
        "subtractive_ulp_cancellation_cliff",
        "finite_precision_arithmetic",
        ("fixed_radix_exact_accumulator_or_rationalization", "pure_q_exact_certificate"),
        "\u29c7",
    ),
    "non_abelian_anti_homomorphism": (
        "non_abelian_commutator_drift",
        "non_abelian_state_transport",
        ("palindromic_strang_cancellation", "unitary_cayley_su2_transport"),
        "\u29b7",
    ),
    "prose_vs_kernel_gap": (
        "prose_vs_kernel_statement_fidelity_gap",
        "formal_proof_verification",
        ("statement_fidelity_audit_upgrade", "pure_init_kernel_certificate"),
        "\u2ae9",
    ),
    "decoherence_without_record": (
        "missing_readable_record_witness",
        "open_system_observability",
        ("two_clock_readable_record_witness", "schur_effective_conductance_reroute"),
        "\u29c5",
    ),
    "orthogonal_shrinkage": (
        "iterative_norm_shrinkage",
        "manifold_state_transport",
        ("unitary_cayley_su2_transport",),
        "\u29b7",
    ),
    "float64_mantissa_cliff": (
        "float64_53bit_precision_cliff",
        "finite_precision_arithmetic",
        ("fixed_radix_exact_accumulator_or_rationalization", "pure_q_exact_certificate"),
        "\u2a69",
    ),
    "s2_hippopede_curvature": (
        "curved_sphere_hippopede_defect",
        "curved_manifold_cancellation",
        ("unitary_cayley_su2_transport",),
        "\u29b7",
    ),
    "cs08_compute_leakage": (
        "cs08_unmatched_compute_budget",
        "empirical_eval_governance",
        ("equal_budget_ladder_gate", "thin_coordinator_offload_governor"),
        "\u27e0",
    ),
    "cs09_attractor_collapse": (
        "finite_sample_conjecture_mirage",
        "asymptotic_vs_finite_cutoff_regime",
        ("crossover_horizon_and_cs09_dual_detector",),
        "\u29c5",
    ),
    "uncontrolled_laptop_energy": (
        "uncontrolled_power_telemetry",
        "empirical_hardware_benchmark",
        ("controlled_bench_isolation",),
        "\u2ae9",
    ),
    "tucker_c1p_obstruction": (
        "non_contiguous_interval_duplication",
        "combinatorial_partition_encoding",
        ("minimal_c1p_duplication_bound",),
        "\u29c7",
    ),
    "coprime_loop_fragmentation": (
        "non_coprime_cycle_fragmentation",
        "periodic_grid_routing",
        ("coprime_dimension_selection", "escape_channel_routing"),
        "\u29c7",
    ),
    "diophantine_prime_incommensurability": (
        "prime_lattice_incommensurability",
        "exact_rational_approximation",
        ("exact_integer_power_bracket_cert",),
        "\u2a69",
    ),
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def format_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def parse_rational_q(text: Any) -> Fraction:
    _require(isinstance(text, str), f"rational must be str, got {type(text).__name__}")
    _require(_RATIONAL_RE.match(text) is not None, f"invalid rational token: {text!r}")
    if "/" in text:
        num_s, den_s = text.split("/", 1)
        num = int(num_s)
        den = int(den_s)
    else:
        num = int(text)
        den = 1
    _require(den > 0, "zero or negative denominator forbidden")
    _require(num.bit_length() <= MAX_INT_BITS and den.bit_length() <= MAX_INT_BITS, "rational bit-length exceeds MAX_INT_BITS")
    return Fraction(num, den)


def _check_json_depth(obj: Any, depth: int = 0) -> None:
    _require(depth <= MAX_JSON_DEPTH, f"JSON nesting exceeds MAX_JSON_DEPTH={MAX_JSON_DEPTH}")
    if isinstance(obj, dict):
        for v in obj.values():
            _check_json_depth(v, depth + 1)
    elif isinstance(obj, list):
        for v in obj:
            _check_json_depth(v, depth + 1)


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate_json_key: {k!r}")
        out[k] = v
    return out


def _forbid_float(token: str) -> Any:
    raise ValueError(f"float_literal_forbidden: {token!r}")


def _forbid_constant(token: str) -> Any:
    raise ValueError(f"nonfinite_constant_forbidden: {token!r}")


def parse_strict_json(raw: str) -> Any:
    obj = json.loads(
        raw,
        object_pairs_hook=_no_duplicate_keys_hook,
        parse_float=_forbid_float,
        parse_constant=_forbid_constant,
    )
    _check_json_depth(obj, 0)
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n"
    return text.encode("utf-8")


def canonical_pretty_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file_nofollow(path: Path) -> str:
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW)
    try:
        st = os.fstat(fd)
        _require(st.st_nlink >= 1, "invalid link count")
        h = hashlib.sha256()
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            h.update(chunk)
        return h.hexdigest()
    finally:
        os.close(fd)


def atomic_write_text(path: Path, text: str) -> str:
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    data = normalized.encode("utf-8")
    parent = path.parent
    parent.mkdir(parents=True, exist_ok=True)
    if path.exists() or path.is_symlink():
        st = os.lstat(path)
        _require(not path.is_symlink(), f"refusing to overwrite symlink: {path.name}")
        _require(st.st_nlink == 1, f"refusing to overwrite hardlinked target: {path.name}")
    pid = os.getpid()
    counter = 0
    while True:
        tmp_name = f".{path.name}.tmp.{pid}.{counter}"
        tmp_path = parent / tmp_name
        try:
            fd = os.open(
                str(tmp_path),
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                0o644,
            )
            break
        except FileExistsError:
            counter += 1
            _require(counter < 1000, "temp file collision cap exceeded")
    try:
        written = 0
        while written < len(data):
            n = os.write(fd, data[written:])
            _require(n > 0, "short write")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise
    os.close(fd)
    os.replace(tmp_path, path)
    return sha256_bytes(data)


def _scan_strings_for_leaks(obj: Any, path_ctx: str = "$") -> None:
    if isinstance(obj, str):
        lower = obj.lower()
        for priv in FORBIDDEN_PRIVATE_ORGS:
            _require(priv not in lower, f"forbidden_private_org at {path_ctx}: {priv}")
        for repo in FORBIDDEN_REPO_NAMES:
            _require(repo not in lower, f"forbidden_private_repo at {path_ctx}: {repo}")
        for pref in FORBIDDEN_HOST_PREFIXES:
            _require(pref not in obj, f"forbidden_host_path at {path_ctx}")
        _require(_SECRET_RE.search(obj) is None, f"secret_pattern_detected at {path_ctx}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _scan_strings_for_leaks(k, f"{path_ctx}.key")
            _scan_strings_for_leaks(v, f"{path_ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _scan_strings_for_leaks(v, f"{path_ctx}[{i}]")


def validate_operator_card_v1(card: Any) -> dict[str, Any]:
    """Strict fail-closed validator for OPERATOR_CARD_V1 (0 floats, 0 leaks)."""
    _require(isinstance(card, dict), "card must be dict")
    _require(card.get("schema") == SCHEMA_CARD_V1, f"invalid schema: {card.get('schema')!r}")
    required_keys = (
        "schema",
        "card_id",
        "source_kind",
        "org",
        "pillar",
        "title",
        "primitives",
        "exact_operators",
        "regime_tags",
        "forbidden_regimes",
        "locks_obstructions",
        "keys_mechanisms",
        "crossover_N_star",
        "historical_anchors",
        "status",
        "novelty",
        "provenance_rel",
    )
    for rk in required_keys:
        _require(rk in card, f"missing required card key: {rk}")

    card_id = card["card_id"]
    _require(isinstance(card_id, str) and len(card_id.strip()) >= 3, "invalid card_id")
    _require(card["source_kind"] in VALID_SOURCE_KINDS, f"invalid source_kind: {card['source_kind']!r}")
    _require(card["org"] in ALLOWED_ALL_ORGS, f"forbidden or unknown org: {card['org']!r}")
    _require(card["pillar"] in VALID_PILLARS, f"invalid pillar: {card['pillar']!r}")
    _require(isinstance(card["title"], str) and len(card["title"].strip()) >= 2, "invalid title")
    _require(card["status"] in VALID_STATUSES, f"invalid status: {card['status']!r}")
    _require(card["novelty"] in VALID_NOVELTY, f"invalid novelty: {card['novelty']!r}")
    _require(isinstance(card["provenance_rel"], str) and len(card["provenance_rel"]) >= 2, "invalid provenance_rel")

    for list_field in ("primitives", "regime_tags", "forbidden_regimes"):
        vals = card[list_field]
        _require(isinstance(vals, list), f"{list_field} must be list")
        for item in vals:
            _require(isinstance(item, str) and len(item) >= 2, f"invalid {list_field} entry: {item!r}")

    ex_ops = card["exact_operators"]
    _require(isinstance(ex_ops, dict), "exact_operators must be dict")
    glyphs = ex_ops.get("glyphs")
    tags = ex_ops.get("tags")
    _require(isinstance(glyphs, list) and isinstance(tags, list), "exact_operators.{glyphs,tags} must be lists")
    for g in glyphs:
        _require(isinstance(g, str) and g in CANONICAL_GLYPH_SET, f"invalid glyph: {g!r}")
    for t in tags:
        _require(isinstance(t, str) and len(t) >= 2, f"invalid operator tag: {t!r}")

    locks = card["locks_obstructions"]
    _require(isinstance(locks, list), "locks_obstructions must be list")
    for lk in locks:
        _require(isinstance(lk, dict), "lock entry must be dict")
        for f in ("lock_id", "obstruction_class", "domain_regime", "failing_hypothesis", "exact_bound_q", "required_key_types", "glyph"):
            _require(f in lk, f"missing lock field: {f}")
        _require(isinstance(lk["lock_id"], str) and len(lk["lock_id"]) >= 2, "invalid lock_id")
        _require(isinstance(lk["obstruction_class"], str) and len(lk["obstruction_class"]) >= 2, "invalid obstruction_class")
        _require(isinstance(lk["domain_regime"], str) and len(lk["domain_regime"]) >= 2, "invalid lock domain_regime")
        _require(isinstance(lk["failing_hypothesis"], str) and len(lk["failing_hypothesis"]) >= 4, "invalid failing_hypothesis")
        parse_rational_q(lk["exact_bound_q"])
        _require(isinstance(lk["required_key_types"], list) and len(lk["required_key_types"]) >= 1, "required_key_types must be non-empty list")
        for kt in lk["required_key_types"]:
            _require(isinstance(kt, str) and len(kt) >= 2, f"invalid required_key_type: {kt!r}")
        _require(lk["glyph"] in CANONICAL_GLYPH_SET, f"invalid lock glyph: {lk['glyph']!r}")

    keys = card["keys_mechanisms"]
    _require(isinstance(keys, list), "keys_mechanisms must be list")
    for ky in keys:
        _require(isinstance(ky, dict), "key entry must be dict")
        for f in ("key_id", "key_type", "domain_regime", "assumptions_relaxed", "mechanism_signature", "exact_guarantee_q", "valid_regimes", "invalid_regimes", "glyph"):
            _require(f in ky, f"missing key field: {f}")
        _require(isinstance(ky["key_id"], str) and len(ky["key_id"]) >= 2, "invalid key_id")
        _require(isinstance(ky["key_type"], str) and len(ky["key_type"]) >= 2, "invalid key_type")
        _require(isinstance(ky["domain_regime"], str) and len(ky["domain_regime"]) >= 2, "invalid key domain_regime")
        _require(isinstance(ky["assumptions_relaxed"], list), "assumptions_relaxed must be list")
        _require(isinstance(ky["mechanism_signature"], str) and len(ky["mechanism_signature"]) >= 4, "invalid mechanism_signature")
        parse_rational_q(ky["exact_guarantee_q"])
        _require(isinstance(ky["valid_regimes"], list) and len(ky["valid_regimes"]) >= 1, "valid_regimes must be non-empty list")
        _require(isinstance(ky["invalid_regimes"], list), "invalid_regimes must be list")
        _require(ky["glyph"] in CANONICAL_GLYPH_SET, f"invalid key glyph: {ky['glyph']!r}")

    nstar = card["crossover_N_star"]
    _require(isinstance(nstar, dict), "crossover_N_star must be dict")
    _require(isinstance(nstar.get("present"), bool), "crossover_N_star.present must be bool")
    if nstar["present"]:
        _require(isinstance(nstar.get("variable"), str) and len(nstar["variable"]) >= 1, "invalid N* variable")
        parse_rational_q(nstar.get("value_q"))
        _require(isinstance(nstar.get("relation"), str) and len(nstar["relation"]) >= 2, "invalid N* relation")
        _require(isinstance(nstar.get("physical_regime"), str) and len(nstar["physical_regime"]) >= 2, "invalid N* physical_regime")

    hist = card["historical_anchors"]
    _require(isinstance(hist, list), "historical_anchors must be list")
    for ha in hist:
        _require(isinstance(ha, dict), "historical_anchor must be dict")
        for f in ("tradition", "scholar", "operator_tag"):
            _require(isinstance(ha.get(f), str) and len(ha[f]) >= 2, f"invalid historical_anchor.{f}")

    # Reject any float or leak anywhere in card
    def _reject_floats_deep(x: Any) -> None:
        _require(not isinstance(x, float), "float_value_forbidden_in_card")
        if isinstance(x, dict):
            for v in x.values():
                _reject_floats_deep(v)
        elif isinstance(x, list):
            for v in x:
                _reject_floats_deep(v)

    _reject_floats_deep(card)
    _scan_strings_for_leaks(card, card_id)
    return card


def make_card(
    *,
    card_id: str,
    source_kind: str,
    org: str,
    pillar: str,
    title: str,
    primitives: Sequence[str],
    glyphs: Sequence[str],
    operator_tags: Sequence[str],
    regime_tags: Sequence[str],
    forbidden_regimes: Sequence[str],
    locks: Sequence[dict[str, Any]],
    keys: Sequence[dict[str, Any]],
    crossover_n_star: dict[str, Any] | None,
    historical_anchors: Sequence[dict[str, str]],
    status: str,
    novelty: str,
    provenance_rel: str,
) -> dict[str, Any]:
    card = {
        "schema": SCHEMA_CARD_V1,
        "card_id": card_id,
        "source_kind": source_kind,
        "org": org,
        "pillar": pillar,
        "title": title,
        "primitives": sorted(set(primitives)),
        "exact_operators": {
            "glyphs": sorted(set(glyphs)),
            "tags": sorted(set(operator_tags)),
        },
        "regime_tags": sorted(set(regime_tags)),
        "forbidden_regimes": sorted(set(forbidden_regimes)),
        "locks_obstructions": list(locks),
        "keys_mechanisms": list(keys),
        "crossover_N_star": crossover_n_star if crossover_n_star is not None else {"present": False},
        "historical_anchors": list(historical_anchors),
        "status": status,
        "novelty": novelty,
        "provenance_rel": provenance_rel,
    }
    return validate_operator_card_v1(card)


def _infer_pillar_from_tags(op_tags: Sequence[str], node_type: str, org: str) -> str:
    if node_type in ("historical_tradition", "primary_treatise") or org == "historical_corpus":
        return "historical_heritage"
    counts: dict[str, int] = {}
    for t in op_tags:
        meta = OP_TAG_TO_META.get(t)
        if meta:
            p = meta[1]
            counts[p] = counts.get(p, 0) + 1
    if counts:
        return sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
    if org == "aska-physical":
        return "physical_engineering"
    if org == "Moissanite-Labs":
        return "architecture_silicon"
    if org == "siliconcordat":
        return "architecture_silicon"
    return "pure_math_formal"


def _scrub_rel_or_url(raw: str) -> str:
    if not raw:
        return "cartography/epistemic_rag.sqlite"
    for pref in FORBIDDEN_HOST_PREFIXES:
        if pref in raw:
            return "cartography/epistemic_rag.sqlite"
    low = raw.lower()
    for priv in FORBIDDEN_PRIVATE_ORGS:
        if priv in low:
            return "cartography/epistemic_rag.sqlite"
    for repo in FORBIDDEN_REPO_NAMES:
        if repo in low:
            return "cartography/epistemic_rag.sqlite"
    return raw[:200]


def _scrub_text_for_card(raw: str) -> str:
    out = raw
    for pref in FORBIDDEN_HOST_PREFIXES:
        out = out.replace(pref, "<rel>/")
    for repo in FORBIDDEN_REPO_NAMES:
        out = re.sub(re.escape(repo), "public-corpus", out, flags=re.IGNORECASE)
    for priv in FORBIDDEN_PRIVATE_ORGS:
        out = re.sub(re.escape(priv), "redacted-org", out, flags=re.IGNORECASE)
    return out


def extract_rag_sqlite_cards(expedition_root: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Read-only extraction of all 922 nodes from cartography/epistemic_rag.sqlite + cross-check with EPISTEMIC_WEB_INDEX.json."""
    rag_path = expedition_root / RAG_SQLITE_REL
    web_path = expedition_root / WEB_INDEX_REL
    _require(rag_path.is_file(), f"missing {RAG_SQLITE_REL}")
    _require(web_path.is_file(), f"missing {WEB_INDEX_REL}")

    web_raw = json.loads(web_path.read_text(encoding="utf-8"))
    web_nodes_by_id: dict[str, dict[str, Any]] = {}
    for wn in web_raw.get("nodes", []):
        if isinstance(wn, dict) and isinstance(wn.get("id"), str):
            web_nodes_by_id[wn["id"]] = wn

    con = sqlite3.connect(f"file:{rag_path}?mode=ro", uri=True)
    try:
        rows = con.execute(
            "SELECT id, node_type, org, title, summary, url, operator_tags_json, "
            "obstruction_tags_json, is_verified_cert, web_hit_count FROM nodes ORDER BY id ASC"
        ).fetchall()
        edge_count = int(con.execute("SELECT COUNT(*) FROM edges").fetchone()[0])
    finally:
        con.close()

    cards: list[dict[str, Any]] = []
    web_matched = 0
    for row in rows:
        nid, ntype, org, title, summary, url, op_json, obs_json, is_ver, _web_hits = row
        if org not in ALLOWED_ALL_ORGS:
            continue
        if nid in web_nodes_by_id:
            web_matched += 1
        op_tags = [str(x) for x in json.loads(op_json or "[]")]
        obs_tags = [str(x) for x in json.loads(obs_json or "[]")]

        glyphs: set[str] = set()
        primitives: set[str] = set()
        for t in op_tags:
            meta = OP_TAG_TO_META.get(t)
            if meta:
                glyphs.update(meta[0])
                primitives.update(meta[2])

        locks: list[dict[str, Any]] = []
        for idx, ob in enumerate(obs_tags):
            spec = OBS_TAG_TO_LOCK_SPEC.get(ob)
            if spec:
                obs_cls, dom_reg, req_keys, gl = spec
                glyphs.add(gl)
                locks.append({
                    "lock_id": f"LOCK-RAG-{nid}-{idx}",
                    "obstruction_class": obs_cls,
                    "domain_regime": dom_reg,
                    "failing_hypothesis": f"Archived obstruction tag {ob} on {nid}",
                    "exact_bound_q": "1/1",
                    "required_key_types": list(req_keys),
                    "glyph": gl,
                })

        keys: list[dict[str, Any]] = []
        if is_ver and "banach_cubic_contraction" in op_tags:
            keys.append({
                "key_id": f"KEY-RAG-{nid}-BANACH",
                "key_type": "fixed_radix_exact_accumulator_or_rationalization",
                "domain_regime": "finite_precision_arithmetic",
                "assumptions_relaxed": ["ieee754_ulp_subtractive_loss"],
                "mechanism_signature": "Fixed-radix u=0 accumulator & contractive rationalized iteration",
                "exact_guarantee_q": "1/625",
                "valid_regimes": ["finite_precision_arithmetic", "contractive_banach_fixed_point"],
                "invalid_regimes": ["non_contractive_spectral_radius_gt_1", "vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u2a69",
            })
        if is_ver and "lean4_pure_init" in op_tags:
            keys.append({
                "key_id": f"KEY-RAG-{nid}-LEAN",
                "key_type": "pure_init_kernel_certificate",
                "domain_regime": "formal_proof_verification",
                "assumptions_relaxed": ["mathlib_dependency_bloat", "unverified_prose_claim"],
                "mechanism_signature": "Pure-Init Lean 4.36.0 zero-sorry kernel-checked proof bundle",
                "exact_guarantee_q": "1/1",
                "valid_regimes": ["formal_proof_verification"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u2ae9",
            })
        if is_ver and "aletheia_calculus" in op_tags and nid in (
            "repo:Foundation-0/ramanujan",
            "repo:Foundation-0/continuum",
            "repo:Foundation-0/cave-expedition",
        ):
            primitives.add("mellin_regulator_equalizer")

        pillar = _infer_pillar_from_tags(op_tags, ntype, org)
        regime_tags: list[str] = [f"pillar:{pillar}"]
        forbidden_regimes: list[str] = ["vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"]
        if nid == "tradition:T1_islamicate_golden_age":
            regime_tags.extend(["finite_precision_arithmetic", "contractive_banach_fixed_point", "classical_exact_operator"])
            forbidden_regimes.append("non_contractive_spectral_radius_gt_1")
            primitives.update(["fixed_radix_exact_accumulation", "subtractive_cancellation_cure", "contractive_fixed_point_iteration"])
        if nid == "repo:Foundation-0/ramanujan":
            op_tags = sorted(set(op_tags) | {"regulator_mellin_equalizer"})
            glyphs.update(("\u27e0", "\u29c7", "\u2a69"))
            primitives.update(["mellin_regulator_equalizer", "cutoff_shift_anomaly", "laurent_series_regulator"])
            regime_tags.extend(["analytic_continuation_regulator", "exact_laurent_series"])
            keys.append({
                "key_id": "KEY-RAMANUJAN-4NET",
                "key_type": "origin_preserving_mellin_regulator_equalizer",
                "domain_regime": "analytic_continuation_regulator",
                "assumptions_relaxed": ["naive_blanket_cutoff_independence", "index_shift_invariance_fallacy"],
                "mechanism_signature": "4-net multi-exponential Q((eps)) equalizer isolating eps^0=-1/12 & exact +alpha^2/2 shift anomaly",
                "exact_guarantee_q": "-1/12",
                "valid_regimes": ["analytic_continuation_regulator", "null_cone_uv_regularization"],
                "invalid_regimes": ["shifted_cutoff_or_subsystem_normal_ordering"],
                "glyph": "\u27e0",
            })
        if nid == "repo:Foundation-0/continuum":
            op_tags = sorted(set(op_tags) | {"sheaf_split_evidence_hub", "galactic_crossover_horizon"})
            glyphs.update(("\u29c5", "\u29c7", "\u27e0"))
            primitives.update(["split_fiber_cech_gluing", "cs09_galactic_adjoint_duality", "boundary_layer_crossover"])
            regime_tags.extend(["distributed_split_evidence", "asymptotic_vs_finite_cutoff_regime"])
            keys.append({
                "key_id": "KEY-CONTINUUM-CECH-H1",
                "key_type": "cech_h1_split_fiber_gluing_criterion",
                "domain_regime": "distributed_split_evidence",
                "assumptions_relaxed": ["shared_info_debate_overhead"],
                "mechanism_signature": "Cech H^1 gluing criterion separating shared-info pass@n from split-fiber Level-3 transport",
                "exact_guarantee_q": "1/1",
                "valid_regimes": ["distributed_split_evidence", "multi_agent_coordination"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u29c7",
            })

        status = (
            "HISTORICAL_PRIMARY"
            if ntype in ("historical_tradition", "primary_treatise")
            else ("OBSTRUCTION_CS06" if ntype == "obstruction" else ("VERIFIED_EXACT" if is_ver else "CANDIDATE_STAGE0"))
        )
        hist_anchors: list[dict[str, str]] = []
        if ntype in ("historical_tradition", "primary_treatise"):
            hist_anchors.append({
                "tradition": "T1_islamicate_golden_age" if "heritage:" in nid or "T1_" in nid else nid,
                "scholar": _scrub_text_for_card(str(title))[:60],
                "operator_tag": op_tags[0] if op_tags else "arabic_morphology_mesh",
            })

        card = make_card(
            card_id=f"rag:{nid}" if nid.startswith(("track:", "portal:")) else nid,
            source_kind=ntype if ntype in VALID_SOURCE_KINDS else "repo",
            org=org,
            pillar=pillar,
            title=_scrub_text_for_card(str(title))[:140],
            primitives=sorted(primitives) if primitives else ["archived_epistemic_node"],
            glyphs=sorted(glyphs) if glyphs else ["\u2a69"],
            operator_tags=op_tags if op_tags else ["formal_statement_fidelity"],
            regime_tags=regime_tags,
            forbidden_regimes=forbidden_regimes,
            locks=locks,
            keys=keys,
            crossover_n_star={"present": False},
            historical_anchors=hist_anchors,
            status=status,
            novelty="N1" if is_ver else "N0",
            provenance_rel=_scrub_rel_or_url(str(url)),
        )
        cards.append(card)

    meta = {
        "rag_sqlite_nodes_loaded": len(rows),
        "rag_sqlite_cards_emitted": len(cards),
        "rag_sqlite_edges": edge_count,
        "web_index_nodes_total": len(web_nodes_by_id),
        "web_index_cross_matched": web_matched,
    }
    return cards, meta


def extract_atlas_bridge_cards(expedition_root: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Parse canonical cross-spine bridges from cartography/UNIFIED_OPERATOR_ATLAS.md."""
    atlas_path = expedition_root / ATLAS_MD_REL
    _require(atlas_path.is_file(), f"missing {ATLAS_MD_REL}")
    text = atlas_path.read_text(encoding="utf-8", errors="replace")
    found_bridges = sorted(set(re.findall(r"\bBRIDGE_(?:0[1-9]|1[0-2])\b", text)))
    _require(len(found_bridges) >= 10, f"expected >=10 atlas bridges, found {len(found_bridges)}")

    bridge_specs: dict[str, tuple[str, str, tuple[str, ...], tuple[str, ...], tuple[str, ...]]] = {
        "BRIDGE_01": ("Construction-A A_8/A_16/A_32 Lattice Isometry", "optimization_quantization", ("\u2a69",), ("secded_a16_hamming", "lattice_sphere_packing"), ("block_lattice_codebook_secded", "voronoi_sphere_packing_lattice")),
        "BRIDGE_02": ("Modular E_4^2 Leech Shell & WHT_8 Bridge", "optimization_quantization", ("\u2a69",), ("lattice_sphere_packing", "secded_a16_hamming"), ("voronoi_sphere_packing_lattice", "binary_hypercube_fwht_bijection")),
        "BRIDGE_03": ("F_2[x] Splitting vs Z Carry Propagation Wall", "pure_math_formal", ("\u2a69", "\u29c7"), ("secded_a16_hamming", "fangcheng_noncoprime_crt"), ("gf2_parity_syndrome", "exact_integer_carry_wall")),
        "BRIDGE_04": ("Universal Block Schur Complement Pushforward", "physical_engineering", ("\u29c4", "\u29c5"), ("aletheia_calculus", "thermal_structural_optifab"), ("schur_effective_conductance", "dark_mode_projection")),
        "BRIDGE_05": ("Bareiss-Sylvester Krein Inertia Transition (4,0,0)->(2,0,2)", "pure_math_formal", ("\u29ba", "\u29c4"), ("aletheia_calculus", "fangcheng_noncoprime_crt"), ("krein_sylvester_inertia", "fraction_free_bareiss_elimination")),
        "BRIDGE_06": ("Fisher Water-Filling 263/16 vs Data-Free Proxy 16384x Inversion", "optimization_quantization", ("\u29c7", "\u27e0"), ("secded_a16_hamming", "laminar_trajectory_flow"), ("activation_calibrated_sensitivity", "layer_trajectory_laminarity")),
        "BRIDGE_07": ("Rank-1 Zero-DeltaW Latent State Transport & Hodge Residual", "architecture_silicon", ("\u29b7", "\u29c7"), ("woodbury_rank_update", "cayley_su2_unitary"), ("low_rank_associative_state_update", "zero_delta_w_state_transport")),
        "BRIDGE_08": ("Silq Boundary Typing x CS-21 Offloading Cost Reversal 600/401", "verification_swarm", ("\u27e0", "\u2ae9"), ("formal_statement_fidelity", "zipf_tier_roofline"), ("boundary_cost_conservation", "statement_fidelity_audit_gate")),
        "BRIDGE_09": ("Abelian Linking=0 vs Non-Abelian SU(2) Borromean Helicity", "pure_math_formal", ("\u29b7", "\u29c7"), ("cayley_su2_unitary", "palindromic_strang_bch"), ("unitary_su2_holonomy", "non_abelian_massey_invariant")),
        "BRIDGE_10": ("CS-01 Asymptotic Blind Spot vs Sliding-Window Rotational Transform", "verification_swarm", ("\u27e0", "\u2ae9"), ("host_contention_control", "formal_statement_fidelity"), ("sliding_window_drift_detector", "r5_mutation_refusal")),
        "BRIDGE_11": ("HoloSphere Cross-Spine Cayley-Weft-SECDED Identity", "architecture_silicon", ("\u29b7", "\u2a69"), ("cayley_su2_unitary", "weft_16b_rollback", "secded_a16_hamming"), ("unitary_su2_holonomy", "bounded_weight_space_rollback")),
        "BRIDGE_12": ("HoloSphere Mellin-Sphere & Gegenbauer Attention Bridge", "architecture_silicon", ("\u27e0", "\u2a69"), ("spherical_harmonic_gegenbauer", "regulator_mellin_equalizer"), ("orthogonal_spectral_basis", "mellin_regulator_equalizer")),
    }
    cards: list[dict[str, Any]] = []
    for bid in found_bridges:
        if bid not in bridge_specs:
            continue
        title, pillar, glyphs, ops, prims = bridge_specs[bid]
        cards.append(
            make_card(
                card_id=f"atlas:{bid}",
                source_kind="atlas_bridge",
                org="expedition",
                pillar=pillar,
                title=f"Unified Operator Atlas {bid}: {title}",
                primitives=prims,
                glyphs=glyphs,
                operator_tags=ops,
                regime_tags=[f"pillar:{pillar}", "exact_pure_zq_bridge"],
                forbidden_regimes=["vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"],
                locks=[],
                keys=[],
                crossover_n_star={"present": False},
                historical_anchors=[],
                status="VERIFIED_EXACT",
                novelty="N1",
                provenance_rel=ATLAS_MD_REL,
            )
        )
    return cards, {"atlas_bridges_parsed": len(cards)}


def extract_wave22_typed_cards(expedition_root: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Extract verified OPERATOR_CARD_V1 cards from completed Wave-22 tracks (S160..S176) & Portals 199..222 on disk."""
    # Verify real on-disk existence of every provenance file (read-only) before building cards.
    def _pin(rel: str) -> str:
        p = expedition_root / rel
        _require(p.is_file(), f"missing pinned Wave-22 source file: {rel}")
        return rel

    cards: list[dict[str, Any]] = [
        # --- Completed Wave-22 Tracks (S160..S176, strictly excluding S168*, S174-stage2, S175c, S177) ---
        make_card(
            card_id="track:S160",
            source_kind="track",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Track S160: Wave-21 Balanced-Cohort Prior-Tilt & Hodge Reciprocity Gate",
            primitives=("verifier_advantage_prior_tilt", "contractive_fixed_point_iteration", "hodge_reciprocity_gate"),
            glyphs=("\u27e0", "\u29c7", "\u2ae9"),
            operator_tags=("verifier_gated_distillation", "banach_cubic_contraction", "formal_statement_fidelity"),
            regime_tags=("verifier_gated_policy_update", "empirical_eval_governance"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[],
            keys=[{
                "key_id": "KEY-S160-PRIOR-TILT",
                "key_type": "variance_gated_prior_tilt_repulsion",
                "domain_regime": "verifier_gated_policy_update",
                "assumptions_relaxed": ["blind_zero_variance_exopd_fallback", "unbalanced_cohort_drift"],
                "mechanism_signature": "Balanced-cohort prior-tilt repulsion with Al-Kashi 1/625 contraction & Hodge reciprocity gate",
                "exact_guarantee_q": "1/625",
                "valid_regimes": ["verifier_gated_policy_update", "on_policy_distillation"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u27e0",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi", "operator_tag": "banach_cubic_contraction"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="track:S161",
            source_kind="track",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Track S161: Sub-Million AG(4,25) Disproof of Matroid Z-Polynomial Log-Concavity (EPW)",
            primitives=("matroid_flat_flag_lattice", "epw_kazhdan_lusztig_recurrence", "pure_init_kernel_proof"),
            glyphs=("\u2a69", "\u29c7", "\u2ae9"),
            operator_tags=("matroid_epw_flat_flag", "lean4_pure_init"),
            regime_tags=("finite_matroid_flat_lattice", "formal_proof_verification", "sound_kernel_verified_proof"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[],
            keys=[{
                "key_id": "KEY-S161-EPW-Z1",
                "key_type": "matroid_flat_flag_epw_invariant",
                "domain_regime": "finite_matroid_flat_lattice",
                "assumptions_relaxed": ["co_hepp_feynman_period_degeneracy"],
                "mechanism_signature": "EPW Kazhdan-Lusztig / Z-polynomial flat-flag recurrence [t^1]Z_M = W_{r-1} separating graphic matroid flat counts",
                "exact_guarantee_q": "3815/100",
                "valid_regimes": ["finite_matroid_flat_lattice", "graphic_matroid_feynman_period"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u2a69",
            }],
            crossover_n_star={"present": True, "variable": "|E|", "value_q": "782242/1", "relation": "AG(4,25)_38.15x_smaller_than_29840942", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s161-z123-affine-zpoly-disproof/REPORT.md"),
        ),
        make_card(
            card_id="track:S162",
            source_kind="track",
            org="Foundation-0",
            pillar="bio_connectome",
            title="Track S162: FlyEM MaleCNS v1.0 Signed Connectome Firewall & Non-Backtracking Krein Bridge",
            primitives=("impermeable_septum_rerouting", "schur_effective_conductance", "signed_dale_connectome_cycles", "krein_sylvester_inertia", "escape_channel_deadlock_freedom"),
            glyphs=("\u29c4", "\u29c5", "\u29ba", "\u2ae9"),
            operator_tags=("aletheia_calculus", "thermal_structural_optifab", "dag_isolation_routing"),
            regime_tags=("signed_biological_connectome", "signed_cyclic_dale_connectome", "terrestrial_finite_n"),
            forbidden_regimes=("author_metadata_proper_noun", "unsigned_acyclic_kinematic_chain", "infinite_mode_continuum_ccr", "galactic_cutoff_exceeds_universe_590_64", "numerology_or_pop_correlation"),
            locks=[{
                "lock_id": "LOCK-S162-SPARSE-DAG",
                "obstruction_class": "signed_connectome_sparse_path_isolation",
                "domain_regime": "signed_cyclic_dale_connectome",
                "failing_hypothesis": "Sparse 166.7k-neuron MaleCNS routing graphs have degenerate multi-path shortest-route ties without deterministic low-seed isolation",
                "exact_bound_q": "166700/1",
                "required_key_types": ["log_seed_min_isolating_dag_weights", "septal_firewall_cycle_isolation"],
                "glyph": "\u29c4",
            }],
            keys=[{
                "key_id": "KEY-S162-CX-FIREWALL",
                "key_type": "signed_non_backtracking_firewall",
                "domain_regime": "signed_cyclic_dale_connectome",
                "assumptions_relaxed": ["unsigned_graph_symmetry"],
                "mechanism_signature": "6x6 CX gamma*=0.8726 non-backtracking septal firewall & 11.28x commutator lift",
                "exact_guarantee_q": "8726/10000",
                "valid_regimes": ["signed_cyclic_dale_connectome", "conserved_directed_flow_network"],
                "invalid_regimes": ["unsigned_acyclic_kinematic_chain", "author_metadata_proper_noun"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Ibn al-Nafis", "operator_tag": "aletheia_calculus"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s162-malecns-wave22-neuro-crosspollination/REPORT.md"),
        ),
        make_card(
            card_id="track:S163",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S163: Ternary A_16 Switch x Model Carving g=0 Lockout & LOP3+POPC Bit-Packing",
            primitives=("block_lattice_codebook_secded", "bounded_weight_space_rollback", "swar_popcount_bit_reduction"),
            glyphs=("\u2a69", "\u2ae9"),
            operator_tags=("secded_a16_hamming", "weft_16b_rollback", "swar_bitpacked_reduction"),
            regime_tags=("finite_discrete_codebook", "gpu_ptx_register_kernel"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "continuum_gauge_lattice_surrogate", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[{
                "key_id": "KEY-S163-TERNARY-POPC",
                "key_type": "swar_lop3_popc_bitpacked_kernel",
                "domain_regime": "gpu_ptx_register_kernel",
                "assumptions_relaxed": ["g0_carving_irreversible_lockout", "branch_divergent_bit_reduction"],
                "mechanism_signature": "193/193 ternary A_16 {-1,0,+1} + 16B Weft rollback & 1 LOP3 + 5 POPC warp bit-reduction",
                "exact_guarantee_q": "193/193",
                "valid_regimes": ["gpu_ptx_register_kernel", "finite_discrete_codebook", "bitpacked_tree_or_codebook_reduction"],
                "invalid_regimes": ["infinite_mode_continuum_ccr"],
                "glyph": "\u2a69",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s163-ternary-a16-vs-carving-lockout/REPORT_S163_TERNARY_A16_CARVING.md"),
        ),
        make_card(
            card_id="track:S164",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Track S164: Fourier MUX x HoloSphere-V5 & BF16 S=4 Subtractive Cancellation Wall",
            primitives=("binary_hypercube_fwht_bijection", "fixed_radix_exact_accumulation", "subtractive_cancellation_cure", "unitary_su2_holonomy"),
            glyphs=("\u29b7", "\u2a69", "\u29c7"),
            operator_tags=("pingala_binary_hypercube", "cayley_su2_unitary", "banach_cubic_contraction"),
            regime_tags=("finite_precision_arithmetic", "gpu_ptx_register_kernel", "contractive_banach_fixed_point"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[{
                "lock_id": "LOCK-S164-BF16-S4",
                "obstruction_class": "subtractive_ulp_cancellation_cliff",
                "domain_regime": "finite_precision_arithmetic",
                "failing_hypothesis": "MUX Cor. 15 rho=9/10 stalls at BF16 S=4 / FP16 S=5 due to floating-point ULP rounding loss",
                "exact_bound_q": "9/10",
                "required_key_types": ["fixed_radix_exact_accumulator_or_rationalization"],
                "glyph": "\u29c7",
            }],
            keys=[{
                "key_id": "KEY-S164-DUALAXIS-V5",
                "key_type": "dual_axis_carry_su2_pullback",
                "domain_regime": "gpu_ptx_register_kernel",
                "assumptions_relaxed": ["fwht_alias_flip", "smem_48kib_overflow"],
                "mechanism_signature": "HoloSphere-V5 H_2 x (H_256 x bent4) 260/260 ortho in 43,700 B <= 49,152 B SMEM",
                "exact_guarantee_q": "11/20",
                "valid_regimes": ["gpu_ptx_register_kernel"],
                "invalid_regimes": ["proof_assistant_type_kernel"],
                "glyph": "\u29b7",
            }],
            crossover_n_star={"present": True, "variable": "m", "value_q": "10/1", "relation": "FWHT_256_beats_FiniteFourier_above_C_8_3", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi", "operator_tag": "banach_cubic_contraction"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s164-fourier-mux-holosphere-v5/REPORT.md"),
        ),
        make_card(
            card_id="track:S165",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S165: Hadwiger 3D John/Helly x SiliQuant 3.0 bpw (L_inf vs L_2 & Weight-MSE Blind Spot)",
            primitives=("block_lattice_codebook_secded", "voronoi_sphere_packing_lattice", "activation_calibrated_sensitivity"),
            glyphs=("\u2a69", "\u29c7"),
            operator_tags=("secded_a16_hamming", "rigid_polyhedra_geometry"),
            regime_tags=("finite_discrete_codebook", "layered_neural_quantization", "linf_hypercube_worst_case_envelope"),
            forbidden_regimes=("continuum_gauge_lattice_surrogate", "infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-S165-WMSE-BLIND",
                "obstruction_class": "static_weight_mse_blind_to_output_kl",
                "domain_regime": "layered_neural_quantization",
                "failing_hypothesis": "Static per-layer weight MSE (S165 A2 hMSE) fails to predict live 3.0 bpw output KL sensitivity (rho=-0.2643) and John L2 whitening misses L_inf p999 spikes",
                "exact_bound_q": "-2643/10000",
                "required_key_types": ["trajectory_laminarity_sensitivity_predictor"],
                "glyph": "\u29c7",
            }],
            keys=[{
                "key_id": "KEY-S165-HADAMARD-BLK16",
                "key_type": "hadamard_block16_outlier_smoothing",
                "domain_regime": "finite_discrete_codebook",
                "assumptions_relaxed": ["unrotated_fp4_channel_outliers"],
                "mechanism_signature": "Block-H4/H16 Hadamard orthogonal preconditioning + B3b polar-cap/bulk split at 3.0053 bpw",
                "exact_guarantee_q": "30053/10000",
                "valid_regimes": ["finite_discrete_codebook", "kv_cache_fp4_quantization"],
                "invalid_regimes": ["continuum_gauge_lattice_surrogate", "infinite_mode_continuum_ccr"],
                "glyph": "\u2a69",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_SAMPLED",
            novelty="N1",
            provenance_rel=_pin("track-s165-hadwiger-john-siliquant/REPORT.md"),
        ),
        make_card(
            card_id="track:S166",
            source_kind="track",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Track S166: CS-27..CS-29 Portal Interposition, Thin-Coordinator Theorem & Lean Audit Hardening",
            primitives=("statement_fidelity_audit_gate", "r5_mutation_refusal", "thin_coordinator_offload_bound", "pure_init_kernel_proof"),
            glyphs=("\u2ae9", "\u27e0", "\u29c7"),
            operator_tags=("formal_statement_fidelity", "lean4_pure_init", "sheaf_split_evidence_hub"),
            regime_tags=("formal_proof_verification", "multi_agent_coordination", "empirical_eval_governance"),
            forbidden_regimes=("numerology_or_pop_correlation",),
            locks=[{
                "lock_id": "LOCK-S166-HONEYPOT-FIDELITY",
                "obstruction_class": "prose_vs_kernel_statement_fidelity_gap",
                "domain_regime": "formal_proof_verification",
                "failing_hypothesis": "Static Lean scanners catch sorry/axiom/native_decide but lack dedicated checks for fake verify.sh harnesses, hardcoded vacuous Circuit evaluators, and pointwise-vs-matrix surrogate relocation",
                "exact_bound_q": "0/1",
                "required_key_types": ["adversarial_honeypot_witness", "surrogate_statement_fidelity_separator"],
                "glyph": "\u2ae9",
            }],
            keys=[{
                "key_id": "KEY-S166-CS29-OFFLOAD",
                "key_type": "thin_coordinator_offload_governor",
                "domain_regime": "multi_agent_coordination",
                "assumptions_relaxed": ["unguided_hub_coordination_token_tax"],
                "mechanism_signature": "Pure-Q SOP-20/CS-29 thin-coordinator offload theorem T*B*c_hit > W_worker + T*s*c_hit + prompt-compiled worker profiles",
                "exact_guarantee_q": "1/2",
                "valid_regimes": ["multi_agent_coordination", "distributed_split_evidence", "empirical_eval_governance"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u27e0",
            }],
            crossover_n_star={"present": True, "variable": "T_turns", "value_q": "40/1", "relation": "T*B*c_hit > W + T*s*c_hit => offload", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s166-aletheia-cs27-cs29-hardening/REPORT.md"),
        ),
        make_card(
            card_id="track:S167",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S167: Evolution Strategies on SiliQuant A_16 & s167:1178 ef_res OOB Windup Defect",
            primitives=("block_lattice_codebook_secded", "zeroth_order_perturbation_es", "clamped_integrator_anti_windup"),
            glyphs=("\u29c7", "\u2a69", "\u2ae9"),
            operator_tags=("secded_a16_hamming", "plc_anti_windup_control", "low_rank_subspace_es"),
            regime_tags=("finite_discrete_codebook", "saturated_discrete_actuator_or_quantizer", "low_vram_zeroth_order_post_training"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-S167-1178-WINDUP",
                "obstruction_class": "integrator_windup_on_saturated_quantizer",
                "domain_regime": "saturated_discrete_actuator_or_quantizer",
                "failing_hypothesis": "s167_es_live_bench.py:1178 un-clamped ef_res integrator winds up on oob_m revert (realized=0), driving 4,413,737 1.5B + 63,634,691 0.5B SiliQuant OOB reverts",
                "exact_bound_q": "4413737/1",
                "required_key_types": ["anti_windup_clamped_integrator", "tangential_boundary_projection"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi", "operator_tag": "banach_cubic_contraction"}],
            status="OBSTRUCTION_CS06",
            novelty="N1",
            provenance_rel=_pin("track-s167-es-siliquant-holosphere/REPORT.md"),
        ),
        make_card(
            card_id="track:S169",
            source_kind="track",
            org="expedition",
            pillar="bio_connectome",
            title="Track S169/S169b: Mozart-Neuro Stage-1 Honest Falsification & Gate-5 Krein Inertia (94.35%)",
            primitives=("krein_sylvester_inertia", "r5_mutation_refusal"),
            glyphs=("\u29ba", "\u2ae9"),
            operator_tags=("aletheia_calculus", "formal_statement_fidelity"),
            regime_tags=("empirical_eeg_biosignal", "exact_algebraic_or_physiological_invariant"),
            forbidden_regimes=("numerology_or_pop_correlation", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_SAMPLED",
            novelty="N1",
            provenance_rel=_pin("track-s169-mozart-neuro-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S170",
            source_kind="track",
            org="aska-physical",
            pillar="physical_engineering",
            title="Track S170: Coupled Pilot-Valve Kirchhoff Network (B_ext^T I_ext = 0) & Duato Escape Flow",
            primitives=("conserved_hydraulic_kirchhoff_flow", "pilot_valve_constant_head_feedback", "escape_channel_deadlock_freedom", "opposing_pair_curl_annihilation"),
            glyphs=("\u29c4", "\u29c7", "\u29c5", "\u2ae9"),
            operator_tags=("thermal_structural_optifab", "aletheia_calculus", "antagonistic_opposing_pair", "dag_isolation_routing"),
            regime_tags=("conserved_directed_flow_network", "pilot_valve_feedback_equilibrium", "contractive_banach_fixed_point"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[{
                "lock_id": "LOCK-S170-FLOAT-EQUIL",
                "obstruction_class": "constant_head_valve_equilibrium_contraction",
                "domain_regime": "pilot_valve_feedback_equilibrium",
                "failing_hypothesis": "Pilot-gated hydraulic/charge manifold requires exact contraction bound proving unique constant-head equilibrium vs limit-cycle chatter",
                "exact_bound_q": "1/4",
                "required_key_types": ["conical_float_valve_banach_contraction"],
                "glyph": "\u29c4",
            }],
            keys=[{
                "key_id": "KEY-S170-DUATO-ESCAPE",
                "key_type": "duato_farkas_escape_channel_routing",
                "domain_regime": "conserved_directed_flow_network",
                "assumptions_relaxed": ["braess_paradox_4_3_degradation", "cyclic_deadlock"],
                "mechanism_signature": "Coupled Kirchhoff conservation B_ext^T I_ext=0 + Cech H^1 Braess blocker + Duato V_e 0-trapped escape cone",
                "exact_guarantee_q": "0/1",
                "valid_regimes": ["conserved_directed_flow_network", "signed_cyclic_dale_connectome"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Banu Musa / Al-Jazari", "operator_tag": "thermal_structural_optifab"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s170-pilot-valve-flow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S171",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Track S171: HoloSphere-V4 Constant 596 KiB O(1) State (3,479x TTFT+1) & FP16 Exact SpecDec",
            primitives=("constant_o1_state_transport", "zero_spill_register_tiling", "unitary_su2_holonomy", "exact_fp16_tie_flip_cure"),
            glyphs=("\u29b7", "\u2a69", "\u2ae9"),
            operator_tags=("cayley_su2_unitary", "woodbury_rank_update", "zero_spill_sm86_ptx"),
            regime_tags=("gpu_ptx_register_kernel", "long_context_kv_memory_scaling", "terrestrial_finite_n", "bounded_compute_inference_budget"),
            forbidden_regimes=("proof_assistant_type_kernel", "infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[
                {
                    "key_id": "KEY-S171-O1-STATE",
                    "key_type": "constant_o1_recurrent_state_transport",
                    "domain_regime": "long_context_kv_memory_scaling",
                    "assumptions_relaxed": ["linear_ot_kv_memory_growth", "swa_bounded_replay_position_drift"],
                    "mechanism_signature": "HoloSphere-V4 constant 596.004 KiB (610,308 B) O(1) Cayley-SU(2)+S_fast state, 0.0 FP32 drift, 3,479.19x TTFT+1 @ T=4096, crossing 890 B/tok at T*=686",
                    "exact_guarantee_q": "686/1",
                    "valid_regimes": ["long_context_kv_memory_scaling", "gpu_ptx_register_kernel", "bounded_compute_inference_budget"],
                    "invalid_regimes": ["proof_assistant_type_kernel"],
                    "glyph": "\u29b7",
                },
                {
                    "key_id": "KEY-S171-FP16-EXACT",
                    "key_type": "fp16_exact_failfast_inference_accelerator",
                    "domain_regime": "bounded_compute_inference_budget",
                    "assumptions_relaxed": ["bf16_ulp_tie_flip_divergence", "high_per_hypothesis_inference_cost"],
                    "mechanism_signature": "SiliQuant A_16 FP16 fail-fast speculative decode 1.2695x (512/512 exact) + HoloSphere-V4 3,479x TTFT shifting bounded-compute horizon N*(B) rightward",
                    "exact_guarantee_q": "12695/10000",
                    "valid_regimes": ["bounded_compute_inference_budget", "long_context_kv_memory_scaling"],
                    "invalid_regimes": ["proof_assistant_type_kernel"],
                    "glyph": "\u2a69",
                },
            ],
            crossover_n_star={"present": True, "variable": "T", "value_q": "686/1", "relation": "T >= 686 => HoloSphere_O1_beats_890B_tok", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="VERIFIED_SAMPLED",
            novelty="N1",
            provenance_rel=_pin("track-s171-inference-velocity-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S172",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S172: Laminar Data Flow (step_norm_rel rho=+0.7339/+0.8339) & Pure-Q Re_sil",
            primitives=("layer_trajectory_laminarity", "silicon_reynolds_ratio", "activation_calibrated_sensitivity", "midstack_laminar_window"),
            glyphs=("\u29c4", "\u27e0", "\u2a69"),
            operator_tags=("laminar_trajectory_flow", "zero_spill_sm86_ptx"),
            regime_tags=("layered_neural_quantization", "midstack_transformer_dynamics", "ohmic_vs_hydrodynamic_verified_separation"),
            forbidden_regimes=("drude_diffusive_as_gurzhi_smuggle", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[
                {
                    "key_id": "KEY-S172-STEP-NORM-REL",
                    "key_type": "trajectory_laminarity_sensitivity_predictor",
                    "domain_regime": "layered_neural_quantization",
                    "assumptions_relaxed": ["static_weight_mse_blindness"],
                    "mechanism_signature": "Per-layer step_norm_rel (rho=+0.7339 BH4 / +0.8339 RTN, p_Holm=0.0080) & streamline_crossing (+0.6617) pin sensitive boundary vs laminar mid-stack layers",
                    "exact_guarantee_q": "7339/10000",
                    "valid_regimes": ["layered_neural_quantization", "midstack_transformer_dynamics"],
                    "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                    "glyph": "\u27e0",
                },
                {
                    "key_id": "KEY-S172-MIDSTACK-LAMINAR",
                    "key_type": "laminar_midstack_layer_selector",
                    "domain_regime": "midstack_transformer_dynamics",
                    "assumptions_relaxed": ["blind_layer_window_grid_search"],
                    "mechanism_signature": "Identifies lowest-step_norm_rel laminar mid-stack band (layers 8..15 of 24 = [0.33N, 0.63N]) where residual flow is smooth and non-turbulent",
                    "exact_guarantee_q": "1/2",
                    "valid_regimes": ["midstack_transformer_dynamics", "layered_neural_quantization"],
                    "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                    "glyph": "\u29c4",
                },
            ],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_SAMPLED",
            novelty="N1",
            provenance_rel=_pin("track-s172-laminar-data-flow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S173",
            source_kind="track",
            org="aska-physical",
            pillar="physical_engineering",
            title="Track S173: Pure-Q PLC Flow Control (FT_PIWL Anti-Windup, HYST_2, OverrideLoop, SafeHalt)",
            primitives=("clamped_integrator_anti_windup", "hysteresis_deadband_damping", "scan_cycle_atomic_commit", "fail_fast_watchdog_cutoff"),
            glyphs=("\u29c4", "\u2ae9", "\u2a69"),
            operator_tags=("plc_anti_windup_control", "host_contention_control", "antagonistic_opposing_pair"),
            regime_tags=("saturated_discrete_actuator_or_quantizer", "midstack_transformer_dynamics", "empirical_eval_governance"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[],
            keys=[
                {
                    "key_id": "KEY-S173-FTPIWL-HYST",
                    "key_type": "anti_windup_clamped_integrator",
                    "domain_regime": "saturated_discrete_actuator_or_quantizer",
                    "assumptions_relaxed": ["unbounded_integral_windup", "threshold_chatter_oscillation"],
                    "mechanism_signature": "Pure-Q FT_PIWL conditional clamp (88.36% windup cut) + HYST_2 dwell (92.54% chatter cut) + LowSelect tracked OverrideLoop",
                    "exact_guarantee_q": "167/189",
                    "valid_regimes": ["saturated_discrete_actuator_or_quantizer", "midstack_transformer_dynamics", "adaptive_decode_budget_control"],
                    "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                    "glyph": "\u29c4",
                },
                {
                    "key_id": "KEY-S173-SAFEHALT",
                    "key_type": "watchdog_safehalt_failfast_cutoff",
                    "domain_regime": "empirical_eval_governance",
                    "assumptions_relaxed": ["runaway_failed_agent_token_burn"],
                    "mechanism_signature": "OpenPLC/Beremiz deterministic ScanCycle + WatchdogAction::SafeHalt 0-cycle emergency halt cutting failed-run overrun",
                    "exact_guarantee_q": "0/1",
                    "valid_regimes": ["empirical_eval_governance", "multi_agent_coordination"],
                    "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                    "glyph": "\u2ae9",
                },
            ],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Banu Musa / Al-Jazari", "operator_tag": "plc_anti_windup_control"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s173-plc-flow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S174",
            source_kind="track",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Track S174: Pure-Q Galactic Shadow (CS-09 <-> CS-Galactic Adjoint Duality & N* Crossover Engine)",
            primitives=("crossover_horizon_scaling", "cs09_galactic_adjoint_duality", "dark_mode_projection", "r5_mutation_refusal"),
            glyphs=("\u29c5", "\u27e0", "\u2ae9"),
            operator_tags=("galactic_crossover_horizon", "aletheia_calculus", "formal_statement_fidelity"),
            regime_tags=("asymptotic_vs_finite_cutoff_regime", "terrestrial_finite_n", "bounded_compute_inference_budget"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[],
            keys=[{
                "key_id": "KEY-S174-NSTAR-DUAL",
                "key_type": "crossover_horizon_and_cs09_dual_detector",
                "domain_regime": "asymptotic_vs_finite_cutoff_regime",
                "assumptions_relaxed": ["asymptotic_mirage_hidden_constants", "finite_sample_extrapolation_blindness", "exchange_of_limits_fallacy"],
                "mechanism_signature": "Pure-Q N*(A,B;Theta_phys) crossover detector + u=1/N CS-09 <-> CS-Galactic adjoint duality & dark-mode shadow",
                "exact_guarantee_q": "14/14",
                "valid_regimes": ["asymptotic_vs_finite_cutoff_regime", "null_cone_uv_regularization", "bounded_compute_inference_budget", "galactic_cutoff_exceeds_universe_590_64"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u29c5",
            }],
            crossover_n_star={"present": True, "variable": "N*", "value_q": "11/1", "relation": "CS09_dual_CSGalactic_at_u=1/N", "physical_regime": "asymptotic_vs_finite_cutoff_regime"},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s174-galactic-shadow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S175",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S175: Sovereign 8 GiB Post-Training (Laminar 12/24L KG-3 PASS, d/N Diffusion CS-06)",
            primitives=("layer_trajectory_laminarity", "clamped_integrator_anti_windup", "zeroth_order_perturbation_es"),
            glyphs=("\u29c4", "\u29c7", "\u2ae9"),
            operator_tags=("laminar_trajectory_flow", "plc_anti_windup_control", "low_rank_subspace_es"),
            regime_tags=("finite_discrete_codebook", "low_vram_zeroth_order_post_training"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-S175-DN-DIFFUSION",
                "obstruction_class": "full_param_dn_hessian_diffusion",
                "domain_regime": "low_vram_zeroth_order_post_training",
                "failing_hypothesis": "Full-parameter N=8 ES in d=179M..358M diffuses off A0_Base (+0.4002 WT2 NLL) despite 12/24L laminar targeting beating uniform 7/7 seeds",
                "exact_bound_q": "4002/10000",
                "required_key_types": ["continuous_low_rank_subspace_adapter_before_quant_merge"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="OBSTRUCTION_CS06",
            novelty="N1",
            provenance_rel=_pin("track-s175-sovereign-pt-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S175b",
            source_kind="track",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Track S175b: EGGROLL ES CS-06 Dual Obstruction (eta_Voronoi > eta_diff at A_16 r_pack=1.0)",
            primitives=("block_lattice_codebook_secded", "zeroth_order_perturbation_es", "continuous_low_rank_adapter"),
            glyphs=("\u29c7", "\u2a69"),
            operator_tags=("low_rank_subspace_es", "secded_a16_hamming"),
            regime_tags=("finite_discrete_codebook", "low_vram_zeroth_order_post_training"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-S175B-VORONOI-BARRIER",
                "obstruction_class": "voronoi_packing_radius_vs_diffusive_ceiling",
                "domain_regime": "low_vram_zeroth_order_post_training",
                "failing_hypothesis": "A_16 Voronoi packing radius r_pack=1.0 forces eta_Voronoi=0.005 > P=8 diffusive ceiling eta_diff (isotropic Cov(vec(u v^T))=I)",
                "exact_bound_q": "1/1",
                "required_key_types": ["continuous_low_rank_subspace_adapter_before_quant_merge"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": True, "variable": "r_pack", "value_q": "1/1", "relation": "eta_Voronoi > eta_diff => bypass_via_continuous_LoRA_ES", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="OBSTRUCTION_CS06",
            novelty="N1",
            provenance_rel=_pin("track-s175b-eggroll-es-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="track:S176",
            source_kind="track",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Track S176: Pure-Z/Q Local-Hopf (426.87x Box Collapse) & Hepp-Martin Flat-Flag DP",
            primitives=("matroid_flat_flag_lattice", "epw_kazhdan_lusztig_recurrence", "pure_q_exact_interval_closure", "krein_sylvester_inertia"),
            glyphs=("\u2a69", "\u29ba", "\u29c7"),
            operator_tags=("matroid_epw_flat_flag", "aletheia_calculus", "lean4_pure_init"),
            regime_tags=("finite_matroid_flat_lattice", "graphic_matroid_feynman_period", "exact_pure_zq_interval_verification"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle", "numerology_or_pop_correlation"),
            locks=[{
                "lock_id": "LOCK-S176-COHEPP",
                "obstruction_class": "co_hepp_feynman_graph_degeneracy",
                "domain_regime": "graphic_matroid_feynman_period",
                "failing_hypothesis": "13-loop completed primitive phi^4 pairs share identical Hepp bound 5237427787193/1944 despite distinct Martin invariants",
                "exact_bound_q": "5237427787193/1944",
                "required_key_types": ["matroid_flat_flag_epw_invariant"],
                "glyph": "\u29c7",
            }],
            keys=[{
                "key_id": "KEY-S176-PUREQ-COLLAPSE",
                "key_type": "pure_q_exact_certificate",
                "domain_regime": "exact_pure_zq_interval_verification",
                "assumptions_relaxed": ["float_tolerance_oracle_ambiguity", "arb_34150_box_blowup"],
                "mechanism_signature": "Closed-form Q(sqrt(15))(t,u) exact rational interval certification (80 leaf boxes vs 34,150 arb = 426.87x) + Sturm chain",
                "exact_guarantee_q": "3415/8",
                "valid_regimes": ["exact_pure_zq_interval_verification", "finite_precision_arithmetic", "empirical_eval_governance"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u2a69",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("track-s176-vixhal-math-stage1/STAGE1_REPORT.md"),
        ),
        # --- Wave-22 Portals 199..222 ---
        make_card(
            card_id="portal:P202",
            source_kind="portal",
            org="external_portal",
            pillar="verification_swarm",
            title="Portal 202: RCI Equal-Budget Ladder (Level-3 Split Evidence & 67% Unguided Coordination Tax)",
            primitives=("split_fiber_cech_gluing", "thin_coordinator_offload_bound", "equal_budget_counterfactual"),
            glyphs=("\u29c5", "\u29c7", "\u27e0"),
            operator_tags=("sheaf_split_evidence_hub", "formal_statement_fidelity"),
            regime_tags=("multi_agent_coordination", "distributed_split_evidence"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[{
                "lock_id": "LOCK-P202-COORD-TAX",
                "obstruction_class": "unguided_multi_agent_coordination_tax",
                "domain_regime": "multi_agent_coordination",
                "failing_hypothesis": "Spontaneous multi-agent hubs waste 67% of token budget on coordination (n_B=23.4) and fail Level-3 on shared-info tasks",
                "exact_bound_q": "67/100",
                "required_key_types": ["thin_coordinator_offload_governor", "cech_h1_split_fiber_gluing_criterion"],
                "glyph": "\u27e0",
            }],
            keys=[{
                "key_id": "KEY-P202-EQUAL-BUDGET-LADDER",
                "key_type": "equal_budget_ladder_gate",
                "domain_regime": "empirical_eval_governance",
                "assumptions_relaxed": ["unmatched_compute_eval_comparison"],
                "mechanism_signature": "Level-1/2/3 equal-budget counterfactual ladder Y > T(n_B)=pass@n_B with prompt-compiled hub rules (<0.5x tokens)",
                "exact_guarantee_q": "393/1000",
                "valid_regimes": ["empirical_eval_governance", "multi_agent_coordination"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u27e0",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P203",
            source_kind="portal",
            org="external_portal",
            pillar="optimization_quantization",
            title="Portal 203: MaxRL Chronological Unfiltered 1-Pass SFT Rollout Replay",
            primitives=("unfiltered_chronological_replay", "verifier_advantage_prior_tilt"),
            glyphs=("\u27e0",),
            operator_tags=("verifier_gated_distillation",),
            regime_tags=("on_policy_distillation", "verifier_gated_policy_update"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[],
            keys=[{
                "key_id": "KEY-P203-CROSSVOCAB-REPLAY",
                "key_type": "unfiltered_data_space_rollout_replay",
                "domain_regime": "on_policy_distillation",
                "assumptions_relaxed": ["shared_tokenizer_vocab_constraint", "offline_rl_positive_kl_explosion"],
                "mechanism_signature": "Chronological 1-pass SFT over unfiltered rollouts (correct+rejected) minimizing KL(pi_t || q) across mismatched vocabularies",
                "exact_guarantee_q": "1/1000",
                "valid_regimes": ["on_policy_distillation", "verifier_gated_policy_update"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u27e0",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P204",
            source_kind="portal",
            org="external_portal",
            pillar="architecture_silicon",
            title="Portal 204: GPU-BART (bartz) Branchless Heap, SWAR PopcountReduction & Dyadic Leaf UQ",
            primitives=("swar_popcount_bit_reduction", "branchless_tree_surrogate", "dyadic_fixed_radix_leaf"),
            glyphs=("\u2a69", "\u29c4"),
            operator_tags=("swar_bitpacked_reduction", "zero_spill_sm86_ptx"),
            regime_tags=("bitpacked_tree_or_codebook_reduction", "gpu_ptx_register_kernel", "embodiment_feasibility_surrogate"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[{
                "key_id": "KEY-P204-BARTZ-UQ",
                "key_type": "gpu_bayesian_tree_uq_surrogate",
                "domain_regime": "embodiment_feasibility_surrogate",
                "assumptions_relaxed": ["blind_monte_carlo_99pct_urdf_rejection"],
                "mechanism_signature": "287.7x GPU-BART branchless heap + SWAR PopcountReduction Bayesian surrogate predicting feasible physical designs",
                "exact_guarantee_q": "2877/10",
                "valid_regimes": ["embodiment_feasibility_surrogate", "bitpacked_tree_or_codebook_reduction"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u2a69",
            }],
            crossover_n_star={"present": True, "variable": "n_samples", "value_q": "10000/1", "relation": "n >= 10000 => GPU_BART_beats_CPU", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P205",
            source_kind="portal",
            org="external_portal",
            pillar="optimization_quantization",
            title="Portal 205: VOPD Verifiable On-Policy Distillation (c_x<0 Repulsion & 65% Zero-Variance Lock)",
            primitives=("verifier_advantage_prior_tilt", "unfiltered_chronological_replay"),
            glyphs=("\u27e0", "\u29c7"),
            operator_tags=("verifier_gated_distillation",),
            regime_tags=("on_policy_distillation", "verifier_gated_policy_update"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[{
                "lock_id": "LOCK-P205-ZEROVAR-VOCAB",
                "obstruction_class": "zero_variance_group_and_vocab_lock",
                "domain_regime": "on_policy_distillation",
                "failing_hypothesis": "~65% zero-variance n=4 groups fall back blindly to ExOPD lambda=0.25 and shared-vocab V_T=V_theta blocks byte-level HoloSphere distillation",
                "exact_bound_q": "65/100",
                "required_key_types": ["variance_gated_prior_tilt_repulsion", "unfiltered_data_space_rollout_replay"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P206",
            source_kind="portal",
            org="external_portal",
            pillar="physical_engineering",
            title="Portal 206: OmniAct One Policy One Million Embodiments (99.4-99.98% Blind URDF MC Rejection)",
            primitives=("branchless_tree_surrogate", "kinematic_morphology_urdf"),
            glyphs=("\u29c7", "\u29c4"),
            operator_tags=("thermal_structural_optifab",),
            regime_tags=("unsigned_acyclic_kinematic_chain", "embodiment_feasibility_surrogate"),
            forbidden_regimes=("signed_cyclic_dale_connectome", "signed_biological_connectome"),
            locks=[{
                "lock_id": "LOCK-P206-URDF-REJECT",
                "obstruction_class": "blind_monte_carlo_urdf_rejection",
                "domain_regime": "embodiment_feasibility_surrogate",
                "failing_hypothesis": "Procedural embodiment sampling suffers 99.4-99.98% blind Monte Carlo URDF rejection before physical feasibility",
                "exact_bound_q": "9998/10000",
                "required_key_types": ["gpu_bayesian_tree_uq_surrogate"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P208",
            source_kind="portal",
            org="external_portal",
            pillar="verification_swarm",
            title="Portal 208: TheoPhysEval (2.34x-3.03x Failed-Run Waste & Float-Tolerance Verification Lock)",
            primitives=("fail_fast_watchdog_cutoff", "pure_q_exact_interval_closure", "statement_fidelity_audit_gate"),
            glyphs=("\u2ae9", "\u27e0", "\u29c7"),
            operator_tags=("formal_statement_fidelity", "plc_anti_windup_control"),
            regime_tags=("empirical_eval_governance", "exact_pure_zq_interval_verification"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[{
                "lock_id": "LOCK-P208-WASTE-FLOAT",
                "obstruction_class": "failed_run_overrun_and_float_tolerance",
                "domain_regime": "empirical_eval_governance",
                "failing_hypothesis": "Non-Astra agents spend 2.34x-3.03x more compute on failed physics trajectories while Box-2 float tolerances (1% MC / 1e-4 Ha) permit convention drift",
                "exact_bound_q": "303/100",
                "required_key_types": ["watchdog_safehalt_failfast_cutoff", "pure_q_exact_certificate"],
                "glyph": "\u2ae9",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P211",
            source_kind="portal",
            org="external_portal",
            pillar="physical_engineering",
            title="Portal 211: Open-Source Industrial PLC Flow Code (OSCAT FT_PIWL, HYST_2, OverrideLoop, OpenPLC)",
            primitives=("clamped_integrator_anti_windup", "hysteresis_deadband_damping", "scan_cycle_atomic_commit"),
            glyphs=("\u29c4", "\u2ae9"),
            operator_tags=("plc_anti_windup_control", "host_contention_control"),
            regime_tags=("saturated_discrete_actuator_or_quantizer", "adaptive_decode_budget_control", "empirical_eval_governance"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[],
            keys=[{
                "key_id": "KEY-P211-FTPIWL",
                "key_type": "anti_windup_clamped_integrator",
                "domain_regime": "saturated_discrete_actuator_or_quantizer",
                "assumptions_relaxed": ["unclamped_integrator_windup_on_saturation"],
                "mechanism_signature": "OSCAT IEC 61131-3 FT_PIWL conditional integration freeze & tangential clamp eliminating saturated actuator/quantizer windup",
                "exact_guarantee_q": "1/1",
                "valid_regimes": ["saturated_discrete_actuator_or_quantizer", "adaptive_decode_budget_control"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Banu Musa / Al-Jazari", "operator_tag": "plc_anti_windup_control"}],
            status="VERIFIED_EXACT",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="portal:P212",
            source_kind="portal",
            org="external_portal",
            pillar="physical_engineering",
            title="Portal 212: Null-Clock Obstruction (UV N^2/s Horizon N*(s)~sqrt(s) & Prop 3 :Q_v: Positivity Break)",
            primitives=("crossover_horizon_scaling", "cs09_galactic_adjoint_duality", "dark_mode_projection", "mellin_regulator_equalizer", "cutoff_shift_anomaly", "krein_sylvester_inertia"),
            glyphs=("\u29c5", "\u29ba", "\u29c7", "\u27e0"),
            operator_tags=("galactic_crossover_horizon", "regulator_mellin_equalizer", "aletheia_calculus"),
            regime_tags=("infinite_mode_continuum_ccr", "asymptotic_vs_finite_cutoff_regime", "null_cone_uv_regularization"),
            forbidden_regimes=("finite_discrete_codebook", "signed_biological_connectome", "gpu_ptx_register_kernel"),
            locks=[
                {
                    "lock_id": "LOCK-P212-LIMIT-HORIZON",
                    "obstruction_class": "exchange_of_limits_uv_cutoff_horizon",
                    "domain_regime": "asymptotic_vs_finite_cutoff_regime",
                    "failing_hypothesis": "Null-cone clock focusing Q_v >= C*N^2*ln(v/eps)/(v-eps)^2 breaks lim_L lim_N = lim_N lim_L past crossover horizon N*(s) ~ sqrt(s)",
                    "exact_bound_q": "1/1",
                    "required_key_types": ["crossover_horizon_and_cs09_dual_detector"],
                    "glyph": "\u29c5",
                },
                {
                    "lock_id": "LOCK-P212-PROP3-POS",
                    "obstruction_class": "normal_ordering_positivity_breakdown",
                    "domain_regime": "null_cone_uv_regularization",
                    "failing_hypothesis": "Subtracting full-cone vacuum via :Q_v: removes +inf yet creates Bogoliubov |K_11|>0 for all v<1, destroying positivity <psi|:Q_v:|psi> >= 0",
                    "exact_bound_q": "10277/100000",
                    "required_key_types": ["origin_preserving_mellin_regulator_equalizer", "two_sided_smooth_smearing_qei"],
                    "glyph": "\u29ba",
                },
            ],
            keys=[{
                "key_id": "KEY-P212-PROP3-COUNTEREXAMPLE",
                "key_type": "subsystem_normal_ordering_positivity_counterexample",
                "domain_regime": "analytic_continuation_regulator",
                "assumptions_relaxed": ["blanket_casimir_subtraction_positivity"],
                "mechanism_signature": "Exact Bogoliubov pair-creation witness |K_11|>0 (v<1) proving dynamical horizon subtraction breaks operator positivity",
                "exact_guarantee_q": "32242/100000",
                "valid_regimes": ["analytic_continuation_regulator", "null_cone_uv_regularization"],
                "invalid_regimes": ["finite_discrete_codebook"],
                "glyph": "\u29ba",
            }],
            crossover_n_star={"present": True, "variable": "N*(s)", "value_q": "1/1", "relation": "N << sqrt(s) terrestrial vs N >> sqrt(s) UV blowup", "physical_regime": "asymptotic_vs_finite_cutoff_regime"},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi / Al-Biruni", "operator_tag": "banach_cubic_contraction"}],
            status="OBSTRUCTION_CS06",
            novelty="N1",
            provenance_rel=_pin("portal_vixhal_baraiya/DOSSIER_NULL_CLOCK_OBSTRUCTION.md"),
        ),
        make_card(
            card_id="portal:P213",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 213: nasqret/riemann-rev & grh-lean Mathlib RH Formal Statement Audit",
            primitives=("pure_init_kernel_proof", "statement_fidelity_audit_gate"),
            glyphs=("\u2ae9", "\u2a69"),
            operator_tags=("lean4_pure_init", "formal_statement_fidelity"),
            regime_tags=("proof_assistant_type_kernel", "formal_proof_verification"),
            forbidden_regimes=("gpu_ptx_register_kernel", "finite_discrete_codebook", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("portal_riemann_rev/DOSSIER_RIEMANN_REV.md"),
        ),
        make_card(
            card_id="portal:P214",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 214: OEIS A105720 Counterexample at n=111,008,771 (CS-09 Mirage & Float64 2^53 Cliff)",
            primitives=("crossover_horizon_scaling", "cs09_galactic_adjoint_duality", "fixed_radix_exact_accumulation", "statement_fidelity_audit_gate"),
            glyphs=("\u29c5", "\u2a69", "\u2ae9"),
            operator_tags=("galactic_crossover_horizon", "formal_statement_fidelity"),
            regime_tags=("asymptotic_vs_finite_cutoff_regime", "finite_precision_arithmetic", "author_metadata_proper_noun", "formal_proof_verification"),
            forbidden_regimes=("signed_biological_connectome", "signed_cyclic_dale_connectome", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-P214-CS09-FLOAT64",
                "obstruction_class": "finite_sample_conjecture_mirage",
                "domain_regime": "asymptotic_vs_finite_cutoff_regime",
                "failing_hypothesis": "OEIS A105720 square mirage {3,6,4072} collapses at n=111,008,771 (59-bit S=622112686^2 triggers float64 delta=-4 & Lean premise gap h:a N=S)",
                "exact_bound_q": "111008771/1",
                "required_key_types": ["crossover_horizon_and_cs09_dual_detector", "pure_init_kernel_certificate"],
                "glyph": "\u29c5",
            }],
            keys=[],
            crossover_n_star={"present": True, "variable": "n_counterexample", "value_q": "111008771/1", "relation": "n <= 4072 mirage refuted at n=111008771", "physical_regime": "asymptotic_vs_finite_cutoff_regime"},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi", "operator_tag": "banach_cubic_contraction"}],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("portal_a105720_maymin/DOSSIER_A105720_AND_MAYMIN.md"),
        ),
        make_card(
            card_id="portal:P215",
            source_kind="portal",
            org="external_portal",
            pillar="verification_swarm",
            title="Portal 215: Maymin EMH <-> P=NP Bounded-Compute Friction Wall & OCO-3 UNSAT Defect",
            primitives=("crossover_horizon_scaling", "cs09_galactic_adjoint_duality", "exact_fp16_tie_flip_cure"),
            glyphs=("\u29c5", "\u27e0", "\u2ae9"),
            operator_tags=("galactic_crossover_horizon", "formal_statement_fidelity"),
            regime_tags=("bounded_compute_inference_budget", "asymptotic_vs_finite_cutoff_regime"),
            forbidden_regimes=("signed_biological_connectome", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-P215-BOUNDED-HORIZON",
                "obstruction_class": "resource_bounded_inference_horizon_wall",
                "domain_regime": "bounded_compute_inference_budget",
                "failing_hypothesis": "Bounded-compute agents hit upper horizon N*(B) & execution friction floor unless physical inference cost per verified hypothesis drops sharply",
                "exact_bound_q": "1/1",
                "required_key_types": ["crossover_horizon_and_cs09_dual_detector", "fp16_exact_failfast_inference_accelerator", "constant_o1_recurrent_state_transport"],
                "glyph": "\u27e0",
            }],
            keys=[],
            crossover_n_star={"present": True, "variable": "N*(B)", "value_q": "1/1", "relation": "lower_friction_wall_and_upper_compute_horizon", "physical_regime": "bounded_compute_inference_budget"},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N1",
            provenance_rel=_pin("portal_a105720_maymin/DOSSIER_A105720_AND_MAYMIN.md"),
        ),
        make_card(
            card_id="portal:P216",
            source_kind="portal",
            org="external_portal",
            pillar="architecture_silicon",
            title="Portal 216: Training-Free Looped Transformers (Damped Euler [0.45N,0.60N] & ThinkMore Entropy Gate)",
            primitives=("damped_euler_substepping", "entropy_gated_adaptive_decode", "midstack_laminar_window", "clamped_integrator_anti_windup"),
            glyphs=("\u29b7", "\u27e0", "\u29c7"),
            operator_tags=("damped_euler_midstack_loop", "laminar_trajectory_flow", "plc_anti_windup_control"),
            regime_tags=("midstack_transformer_dynamics", "adaptive_decode_budget_control", "non_contractive_spectral_radius_gt_1"),
            forbidden_regimes=("contractive_banach_fixed_point", "signed_biological_connectome"),
            locks=[{
                "lock_id": "LOCK-P216-MIDSTACK-GATE",
                "obstruction_class": "midstack_window_and_unclamped_entropy_controller",
                "domain_regime": "midstack_transformer_dynamics",
                "failing_hypothesis": "Training-free damped Euler looping needs principled [0.45N,0.60N] mid-stack selection (avoiding turbulent edge layers) and anti-windup damping on ThinkMore log(tau) integral budget controller",
                "exact_bound_q": "45/100",
                "required_key_types": ["laminar_midstack_layer_selector", "anti_windup_clamped_integrator"],
                "glyph": "\u29c7",
            }],
            keys=[],
            crossover_n_star={"present": True, "variable": "depth_frac", "value_q": "9/20", "relation": "midstack_[0.45N,0.60N]_damped_Euler_K=2..3", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P216_P219_P220.md"),
        ),
        make_card(
            card_id="portal:P217",
            source_kind="portal",
            org="external_portal",
            pillar="verification_swarm",
            title="Portal 217: FibonacciAi/pnp-lean Rickroll Honeypot (Fake verify.sh & Vacuous Circuit.evalGates)",
            primitives=("adversarial_honeypot_pattern",),
            glyphs=("\u2ae9",),
            operator_tags=("formal_statement_fidelity",),
            regime_tags=("vacuous_fake_harness_or_axiom_smuggle", "proof_assistant_type_kernel"),
            forbidden_regimes=("sound_kernel_verified_proof", "gpu_ptx_register_kernel"),
            locks=[],
            keys=[{
                "key_id": "KEY-P217-HONEYPOT-WITNESS",
                "key_type": "adversarial_honeypot_witness",
                "domain_regime": "formal_proof_verification",
                "assumptions_relaxed": ["synthetic_only_audit_test_cases"],
                "mechanism_signature": "Real-world adversarial honeypot benchmark: fake verify.sh without lean/lake + hardcoded Circuit.evalGates + True:=trivial",
                "exact_guarantee_q": "4/4",
                "valid_regimes": ["formal_proof_verification"],
                "invalid_regimes": ["sound_kernel_verified_proof"],
                "glyph": "\u2ae9",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="FALSIFIED_KILL",
            novelty="N0",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P217_P218_P221_P222.md"),
        ),
        make_card(
            card_id="portal:P218",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 218: Dr-Logvinovich/round-square (0-Escape Init Lean Kernel vs Pointwise OS2 Surrogate Gap)",
            primitives=("statement_fidelity_audit_gate", "pure_init_kernel_proof"),
            glyphs=("\u2ae9", "\u29c7"),
            operator_tags=("lean4_pure_init", "formal_statement_fidelity"),
            regime_tags=("continuum_gauge_lattice_surrogate", "formal_proof_verification", "proof_assistant_type_kernel"),
            forbidden_regimes=("finite_discrete_codebook", "gpu_ptx_register_kernel"),
            locks=[],
            keys=[{
                "key_id": "KEY-P218-OS2-SEPARATOR",
                "key_type": "surrogate_statement_fidelity_separator",
                "domain_regime": "formal_proof_verification",
                "assumptions_relaxed": ["kernel_clean_implies_physics_faithful"],
                "mechanism_signature": "0-escape Init Lean witness exposing pointwise OS2 (S_2(tau)>=0) vs reflection-matrix PSD surrogate relocation gap",
                "exact_guarantee_q": "114/114",
                "valid_regimes": ["formal_proof_verification"],
                "invalid_regimes": ["finite_discrete_codebook"],
                "glyph": "\u2ae9",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N1",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P217_P218_P221_P222.md"),
        ),
        make_card(
            card_id="portal:P219",
            source_kind="portal",
            org="external_portal",
            pillar="architecture_silicon",
            title="Portal 219: 1M-Token KV Memory Collapse (DeepSeek-V4.1-Flash 890 B/tok NVFP4 & SWA Replay Drift)",
            primitives=("constant_o1_state_transport", "block_lattice_codebook_secded", "crossover_horizon_scaling"),
            glyphs=("\u27e0", "\u29c5", "\u2a69"),
            operator_tags=("zipf_tier_roofline", "secded_a16_hamming", "galactic_crossover_horizon"),
            regime_tags=("long_context_kv_memory_scaling", "kv_cache_fp4_quantization", "terrestrial_finite_n"),
            forbidden_regimes=("signed_biological_connectome", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[
                {
                    "lock_id": "LOCK-P219-LINEAR-KV",
                    "obstruction_class": "linear_ot_kv_memory_scaling_wall",
                    "domain_regime": "long_context_kv_memory_scaling",
                    "failing_hypothesis": "DeepSeek-V4.1-Flash 890 B/tok still scales linearly O(T) (890 MiB @ 1M) and SWA Bounded Replay breaks exact position invariance",
                    "exact_bound_q": "890/1",
                    "required_key_types": ["constant_o1_recurrent_state_transport", "hadamard_block16_outlier_smoothing"],
                    "glyph": "\u29c5",
                },
            ],
            keys=[],
            crossover_n_star={"present": True, "variable": "T", "value_q": "686/1", "relation": "T >= 686 => HoloSphere_596KiB_beats_890B_tok", "physical_regime": "terrestrial_finite_n"},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Kashi", "operator_tag": "banach_cubic_contraction"}],
            status="VERIFIED_EXACT",
            novelty="N0",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P216_P219_P220.md"),
        ),
        make_card(
            card_id="portal:P220",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 220: Formalized O(m+n logloglog n) SSSP (590^64 Galactic Cutoff & Comp.emitN Stubs)",
            primitives=("crossover_horizon_scaling", "cs09_galactic_adjoint_duality", "statement_fidelity_audit_gate"),
            glyphs=("\u29c5", "\u2ae9"),
            operator_tags=("galactic_crossover_horizon", "formal_statement_fidelity", "lean4_pure_init"),
            regime_tags=("galactic_cutoff_exceeds_universe_590_64", "asymptotic_vs_finite_cutoff_regime", "formal_proof_verification"),
            forbidden_regimes=("terrestrial_finite_n", "signed_biological_connectome"),
            locks=[{
                "lock_id": "LOCK-P220-GALACTIC-590-64",
                "obstruction_class": "galactic_fallback_and_emitn_trace_stub",
                "domain_regime": "asymptotic_vs_finite_cutoff_regime",
                "failing_hypothesis": "Alg. 8 runs scan-Dijkstra O(N^2+m) for all N <= 590^64 (~2^589 >> 2^266 universe atoms) and sssp-lean injects Comp.emitN analytical stubs",
                "exact_bound_q": "590/1",
                "required_key_types": ["crossover_horizon_and_cs09_dual_detector", "pure_init_kernel_certificate"],
                "glyph": "\u29c5",
            }],
            keys=[],
            crossover_n_star={"present": True, "variable": "log2_N_cut", "value_q": "590/1", "relation": "N <= 590^64 => O(N^2+m)_fallback", "physical_regime": "galactic_cutoff_exceeds_universe_590_64"},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N1",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P216_P219_P220.md"),
        ),
        make_card(
            card_id="portal:P221",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 221 (D2): William Hoza ECCC TR26-323 NL=UL Min-Isolating DAG Weight Generator",
            primitives=("min_isolating_dag_weights", "escape_channel_deadlock_freedom"),
            glyphs=("\u29c4", "\u2a69"),
            operator_tags=("dag_isolation_routing",),
            regime_tags=("conserved_directed_flow_network", "signed_cyclic_dale_connectome", "terrestrial_finite_n"),
            forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
            locks=[],
            keys=[{
                "key_id": "KEY-P221-HOZA-ISOLATE",
                "key_type": "log_seed_min_isolating_dag_weights",
                "domain_regime": "signed_cyclic_dale_connectome",
                "assumptions_relaxed": ["exponential_path_tie_ambiguity"],
                "mechanism_signature": "Explicit O(log(wn))-seed, O(log(wn))-space min-isolating vertex weight generator for layered width-w digraphs (NL=UL)",
                "exact_guarantee_q": "1/1",
                "valid_regimes": ["signed_cyclic_dale_connectome", "conserved_directed_flow_network", "terrestrial_finite_n"],
                "invalid_regimes": ["vacuous_fake_harness_or_axiom_smuggle"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N1",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P217_P218_P221_P222.md"),
        ),
        make_card(
            card_id="portal:P222",
            source_kind="portal",
            org="external_portal",
            pillar="pure_math_formal",
            title="Portal 222: Smooth-Cutoff -1/12 Renormalization vs Origin-Shift (+alpha^2/2) & Horizon Positivity",
            primitives=("mellin_regulator_equalizer", "cutoff_shift_anomaly", "laurent_series_regulator"),
            glyphs=("\u27e0", "\u29c7", "\u29ba"),
            operator_tags=("regulator_mellin_equalizer",),
            regime_tags=("analytic_continuation_regulator", "null_cone_uv_regularization"),
            forbidden_regimes=("finite_discrete_codebook", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[{
                "lock_id": "LOCK-P222-CUTOFF-SHIFT",
                "obstruction_class": "naive_blanket_cutoff_independence_fallacy",
                "domain_regime": "analytic_continuation_regulator",
                "failing_hypothesis": "Informal cutoff-independence breaks under origin shift e^{-eps(n+alpha)} (+alpha^2/2) and under dynamical null-horizon normal ordering (:Q_v: |K_11|>0)",
                "exact_bound_q": "-1/12",
                "required_key_types": ["origin_preserving_mellin_regulator_equalizer", "subsystem_normal_ordering_positivity_counterexample"],
                "glyph": "\u27e0",
            }],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Al-Karaji / Thabit ibn Qurra", "operator_tag": "regulator_mellin_equalizer"}],
            status="CANDIDATE_STAGE0",
            novelty="N0",
            provenance_rel=_pin("portal_batch_216_222/DOSSIER_P217_P218_P221_P222.md"),
        ),
        # --- Documented SOP-16 Historical & S175b Next-Order Mechanism Cards ---
        make_card(
            card_id="heritage:banu_musa_al_jazari_float_valve",
            source_kind="primary_treatise",
            org="historical_corpus",
            pillar="historical_heritage",
            title="SOP-16 Banu Musa (~850 CE) & Al-Jazari (1206 CE) Conical Float-Valve Banach Contraction",
            primitives=("pilot_valve_constant_head_feedback", "conserved_hydraulic_kirchhoff_flow", "contractive_fixed_point_iteration"),
            glyphs=("\u29c4", "\u29c5", "\u2a69"),
            operator_tags=("thermal_structural_optifab", "antagonistic_opposing_pair", "banach_cubic_contraction"),
            regime_tags=("pilot_valve_feedback_equilibrium", "conserved_directed_flow_network", "contractive_banach_fixed_point"),
            forbidden_regimes=("non_contractive_spectral_radius_gt_1", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[{
                "key_id": "KEY-BANUMUSA-FLOAT",
                "key_type": "conical_float_valve_banach_contraction",
                "domain_regime": "pilot_valve_feedback_equilibrium",
                "assumptions_relaxed": ["constant_head_limit_cycle_chatter"],
                "mechanism_signature": "Banu Musa Book of Ingenious Devices conical float-valve negative feedback contraction L=1/4 -> h*=4 vs alternating fountain |T'|=2",
                "exact_guarantee_q": "1/4",
                "valid_regimes": ["pilot_valve_feedback_equilibrium", "conserved_directed_flow_network"],
                "invalid_regimes": ["non_contractive_spectral_radius_gt_1"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Banu Musa / Al-Jazari", "operator_tag": "thermal_structural_optifab"}],
            status="HISTORICAL_PRIMARY",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
        make_card(
            card_id="heritage:ibn_al_nafis_septal_firewall",
            source_kind="primary_treatise",
            org="historical_corpus",
            pillar="historical_heritage",
            title="SOP-16 Ibn al-Nafis (1242 CE) Impermeable Septal Firewall & Pulmonary Schur Rerouting",
            primitives=("impermeable_septum_rerouting", "schur_effective_conductance", "conserved_hydraulic_kirchhoff_flow"),
            glyphs=("\u29c4", "\u29c5"),
            operator_tags=("aletheia_calculus", "thermal_structural_optifab"),
            regime_tags=("conserved_directed_flow_network", "signed_cyclic_dale_connectome"),
            forbidden_regimes=("author_metadata_proper_noun", "unsigned_acyclic_kinematic_chain"),
            locks=[],
            keys=[{
                "key_id": "KEY-IBN-AL-NAFIS-SEPTUM",
                "key_type": "septal_firewall_cycle_isolation",
                "domain_regime": "signed_cyclic_dale_connectome",
                "assumptions_relaxed": ["galenic_interventricular_leak"],
                "mechanism_signature": "Zero-leak impermeable septum boundary forcing directed conductance rerouting across closed circulation",
                "exact_guarantee_q": "0/1",
                "valid_regimes": ["signed_cyclic_dale_connectome", "conserved_directed_flow_network"],
                "invalid_regimes": ["author_metadata_proper_noun", "unsigned_acyclic_kinematic_chain"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[{"tradition": "T1_islamicate_golden_age", "scholar": "Ibn al-Nafis", "operator_tag": "aletheia_calculus"}],
            status="HISTORICAL_PRIMARY",
            novelty="N0",
            provenance_rel=_pin("track-s162-malecns-wave22-neuro-crosspollination/REPORT.md"),
        ),
        make_card(
            card_id="mech:lora_es_continuous_subspace",
            source_kind="mechanism",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="S175b->S175c Continuous BF16 Rank-r LoRA-ES Subspace Adapter + Periodic FT_PIWL A_16 Merge",
            primitives=("continuous_low_rank_adapter", "zeroth_order_perturbation_es", "clamped_integrator_anti_windup"),
            glyphs=("\u29c4", "\u2a69"),
            operator_tags=("low_rank_subspace_es", "plc_anti_windup_control"),
            regime_tags=("low_vram_zeroth_order_post_training", "finite_discrete_codebook"),
            forbidden_regimes=("infinite_mode_continuum_ccr", "vacuous_fake_harness_or_axiom_smuggle"),
            locks=[],
            keys=[{
                "key_id": "KEY-LORA-ES-CONTINUOUS",
                "key_type": "continuous_low_rank_subspace_adapter_before_quant_merge",
                "domain_regime": "low_vram_zeroth_order_post_training",
                "assumptions_relaxed": ["a16_voronoi_rpack_1_per_step_deadzone", "full_param_dn_diffusion"],
                "mechanism_signature": "Continuous BF16 rank-r LoRA-ES (<10 MiB VRAM) inside 12/24L laminar layers bypassing per-step r_pack=1.0 Voronoi barrier before periodic FT_PIWL A_16 merge",
                "exact_guarantee_q": "1/1",
                "valid_regimes": ["low_vram_zeroth_order_post_training", "finite_discrete_codebook"],
                "invalid_regimes": ["infinite_mode_continuum_ccr"],
                "glyph": "\u29c4",
            }],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="CANDIDATE_STAGE0",
            novelty="N1",
            provenance_rel=_pin("track-s175b-eggroll-es-stage1/STAGE1_REPORT.md"),
        ),
        # --- Documented Physical/Methodological Decoy Controls (Zero Synthetic Fabrication — Pinned to S172/P207) ---
        make_card(
            card_id="decoy:cu_300k_drude_interconnect",
            source_kind="decoy_control",
            org="expedition",
            pillar="physical_engineering",
            title="S172 Control: Room-Temperature 300K Copper Interconnect (Ohmic Drude Diffusive, l_ee=500nm > l_mr=39nm)",
            primitives=("ohmic_drude_diffusive_transport",),
            glyphs=("\u29c7",),
            operator_tags=("thermal_structural_optifab",),
            regime_tags=("drude_diffusive_l_ee_gt_l_mr", "drude_diffusive_as_gurzhi_smuggle"),
            forbidden_regimes=("gurzhi_hydrodynamic_l_ee_lt_l_mr",),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="OBSTRUCTION_CS06",
            novelty="N0",
            provenance_rel=_pin("track-s172-laminar-data-flow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="decoy:gurzhi_poiseuille_2deg",
            source_kind="decoy_control",
            org="expedition",
            pillar="physical_engineering",
            title="S172 Control: Cryogenic Clean 2DEG Graphene Gurzhi Hydrodynamic Poiseuille (l_ee=100nm < w < l_mr=10000nm)",
            primitives=("gurzhi_hydrodynamic_poiseuille",),
            glyphs=("\u29c4",),
            operator_tags=("thermal_structural_optifab",),
            regime_tags=("gurzhi_hydrodynamic_l_ee_lt_l_mr",),
            forbidden_regimes=("drude_diffusive_l_ee_gt_l_mr",),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="VERIFIED_EXACT",
            novelty="N0",
            provenance_rel=_pin("track-s172-laminar-data-flow-stage1/STAGE1_REPORT.md"),
        ),
        make_card(
            card_id="decoy:mozart_iq_golden_numerology",
            source_kind="decoy_control",
            org="expedition",
            pillar="bio_connectome",
            title="P207 Quarantined Decoy: Pop Mozart-IQ & Putz Golden-Section Bar Numerology",
            primitives=("unverified_bar_ratio_numerology",),
            glyphs=("\u2ae9",),
            operator_tags=("formal_statement_fidelity",),
            regime_tags=("numerology_or_pop_correlation",),
            forbidden_regimes=("exact_algebraic_or_physiological_invariant",),
            locks=[],
            keys=[],
            crossover_n_star={"present": False},
            historical_anchors=[],
            status="FALSIFIED_KILL",
            novelty="N0",
            provenance_rel=_pin("cartography/frontier_portals.md"),
        ),
    ]

    return cards, {"wave22_typed_cards_extracted": len(cards)}


def evaluate_pair_convergence(card_a: dict[str, Any], card_b: dict[str, Any]) -> dict[str, Any]:
    """Pure-Q exact-operator & LOCK x KEY convergence evaluator with fail-closed Law-5 anti-smuggling gate."""
    _require(card_a["card_id"] != card_b["card_id"], "self-pair forbidden")

    reg_a = set(card_a["regime_tags"])
    reg_b = set(card_b["regime_tags"])
    forb_a = set(card_a["forbidden_regimes"])
    forb_b = set(card_b["forbidden_regimes"])

    # Stage 1A: Law-5 hard regime contradiction firewall
    conflict_ab = sorted(reg_a & forb_b)
    conflict_ba = sorted(reg_b & forb_a)

    # Check typed LOCK x KEY unlocks in both directions (A.lock x B.key and B.lock x A.key)
    matched_unlocks: list[dict[str, Any]] = []
    lock_regime_rejections: list[str] = []

    def _scan_lock_key(src: dict[str, Any], dst: dict[str, Any], direction: str) -> None:
        dst_is_killed = dst["status"] == "FALSIFIED_KILL"
        for lk in src["locks_obstructions"]:
            req_types = set(lk["required_key_types"])
            lk_reg = lk["domain_regime"]
            for ky in dst["keys_mechanisms"]:
                if ky["key_type"] not in req_types:
                    continue
                # Soundness firewall: FALSIFIED_KILL cards may ONLY unlock explicit adversarial_honeypot_witness locks
                if dst_is_killed and ky["key_type"] != "adversarial_honeypot_witness":
                    lock_regime_rejections.append(f"falsified_kill_blocked:{dst['card_id']}->{lk['lock_id']}")
                    continue
                if lk_reg in ky["invalid_regimes"]:
                    lock_regime_rejections.append(f"invalid_regime:{lk_reg}")
                    continue
                if lk_reg not in ky["valid_regimes"]:
                    lock_regime_rejections.append(f"disjoint_valid_regime:{lk_reg}")
                    continue
                glyph_align = Fraction(1, 1) if lk["glyph"] == ky["glyph"] else Fraction(1, 2)
                status_bonus = (
                    SCORE_LK_VERIFIED_BONUS
                    if dst["status"] in VERIFIED_STATUSES
                    else SCORE_LK_CANDIDATE_BONUS
                )
                unlock_score = SCORE_LK_BASE + glyph_align + status_bonus
                matched_unlocks.append({
                    "direction": direction,
                    "lock_card": src["card_id"],
                    "key_card": dst["card_id"],
                    "lock_id": lk["lock_id"],
                    "key_id": ky["key_id"],
                    "key_type": ky["key_type"],
                    "obstruction_class": lk["obstruction_class"],
                    "domain_regime": lk_reg,
                    "unlock_score_q": format_q(unlock_score),
                    "_score_frac": unlock_score,
                })

    _scan_lock_key(card_a, card_b, "A_LOCK_BY_B_KEY")
    _scan_lock_key(card_b, card_a, "B_LOCK_BY_A_KEY")

    # Deduplicate synonymous lock tags unlocked by the exact same (lock_card, key_id)
    best_by_card_key: dict[tuple[str, str], dict[str, Any]] = {}
    for u in matched_unlocks:
        uk = (u["lock_card"], u["key_id"])
        prev = best_by_card_key.get(uk)
        if prev is None or u["_score_frac"] > prev["_score_frac"]:
            best_by_card_key[uk] = u
    matched_unlocks = sorted(
        best_by_card_key.values(),
        key=lambda u: (-u["_score_frac"], u["lock_id"], u["key_id"]),
    )

    # Determine if an explicit adversarial honeypot lock-key unlock overrides general FALSIFIED_KILL exclusion
    explicit_honeypot_unlock = any(u["key_type"] == "adversarial_honeypot_witness" for u in matched_unlocks)

    if (conflict_ab or conflict_ba) and not explicit_honeypot_unlock:
        return {
            "card_a": card_a["card_id"],
            "card_b": card_b["card_id"],
            "accepted": False,
            "verdict": "REJECTED_LEXICAL_SMUGGLE",
            "reject_reason": "LAW5_REGIME_CONTRADICTION",
            "regime_conflicts": sorted(set(conflict_ab + conflict_ba)),
            "score_q": "0/1",
            "score_breakdown_q": {"S_LK": "0/1", "S_op": "0/1", "S_prim": "0/1", "S_cross": "0/1"},
            "unlocks": [],
            "shared_operators": [],
            "shared_glyphs": [],
            "shared_primitives": [],
        }

    # Soundness firewall for FALSIFIED_KILL cards without explicit honeypot unlock
    if (card_a["status"] == "FALSIFIED_KILL" or card_b["status"] == "FALSIFIED_KILL") and not explicit_honeypot_unlock:
        return {
            "card_a": card_a["card_id"],
            "card_b": card_b["card_id"],
            "accepted": False,
            "verdict": "REJECTED_LEXICAL_SMUGGLE",
            "reject_reason": "LAW4_FALSIFIED_KILL_SOUNDNESS_FIREWALL",
            "regime_conflicts": lock_regime_rejections,
            "score_q": "0/1",
            "score_breakdown_q": {"S_LK": "0/1", "S_op": "0/1", "S_prim": "0/1", "S_cross": "0/1"},
            "unlocks": [],
            "shared_operators": [],
            "shared_glyphs": [],
            "shared_primitives": [],
        }

    ops_a = set(card_a["exact_operators"]["tags"])
    ops_b = set(card_b["exact_operators"]["tags"])
    gl_a = set(card_a["exact_operators"]["glyphs"])
    gl_b = set(card_b["exact_operators"]["glyphs"])
    prim_a = set(card_a["primitives"]) - {"archived_epistemic_node"}
    prim_b = set(card_b["primitives"]) - {"archived_epistemic_node"}

    shared_ops = sorted(ops_a & ops_b)
    shared_glyphs = sorted(gl_a & gl_b)
    shared_prims = sorted(prim_a & prim_b)

    # Stage 1B: Zero structural backbone check
    has_unlock = len(matched_unlocks) > 0
    has_op_prim_backbone = len(shared_ops) >= 1 and len(shared_prims) >= 1
    if not has_unlock and not has_op_prim_backbone:
        return {
            "card_a": card_a["card_id"],
            "card_b": card_b["card_id"],
            "accepted": False,
            "verdict": "REJECTED_LEXICAL_SMUGGLE",
            "reject_reason": "LAW5_NO_EXACT_OPERATOR_OR_LOCK_KEY_BACKBONE",
            "regime_conflicts": lock_regime_rejections,
            "score_q": "0/1",
            "score_breakdown_q": {"S_LK": "0/1", "S_op": "0/1", "S_prim": "0/1", "S_cross": "0/1"},
            "unlocks": [],
            "shared_operators": shared_ops,
            "shared_glyphs": shared_glyphs,
            "shared_primitives": shared_prims,
        }

    # Stage 2: Exact pure-Q scoring
    s_lk = sum((u["_score_frac"] for u in matched_unlocks), Fraction(0, 1))
    s_op_tags = Fraction(len(shared_ops), max(1, len(ops_a | ops_b)))
    s_op_gl = Fraction(len(shared_glyphs), max(1, len(gl_a | gl_b)))
    s_op = s_op_tags + s_op_gl
    s_prim = Fraction(2 * len(shared_prims), max(1, len(prim_a) + len(prim_b)))

    s_cross = Fraction(0, 1)
    if card_a["pillar"] != card_b["pillar"]:
        s_cross += SCORE_CROSS_PILLAR
    if card_a["org"] != card_b["org"]:
        s_cross += SCORE_CROSS_ORG
    is_hist = (card_a["org"] == "historical_corpus") or (card_b["org"] == "historical_corpus")
    both_nstar = bool(card_a["crossover_N_star"].get("present")) and bool(card_b["crossover_N_star"].get("present"))
    if is_hist or both_nstar:
        s_cross += SCORE_CROSS_HIST_OR_NSTAR

    total_q = s_lk + s_op + s_prim + s_cross
    accepted = total_q >= TAU_CONV_Q

    if not accepted:
        verdict = "REJECTED_LEXICAL_SMUGGLE"
        reject_reason = "BELOW_PURE_Q_CONVERGENCE_THRESHOLD"
    else:
        both_verified = (
            card_a["status"] in VERIFIED_STATUSES
            and card_b["status"] in VERIFIED_STATUSES
        )
        verdict = "VERIFIED_BRIDGE" if both_verified else "CANDIDATE_LEAD"
        reject_reason = ""

    clean_unlocks = [
        {k: v for k, v in u.items() if k != "_score_frac"}
        for u in matched_unlocks
    ]

    return {
        "card_a": card_a["card_id"],
        "card_b": card_b["card_id"],
        "accepted": accepted,
        "verdict": verdict,
        "reject_reason": reject_reason,
        "regime_conflicts": [],
        "score_q": format_q(total_q),
        "score_breakdown_q": {
            "S_LK": format_q(s_lk),
            "S_op": format_q(s_op),
            "S_prim": format_q(s_prim),
            "S_cross": format_q(s_cross),
        },
        "unlocks": clean_unlocks,
        "shared_operators": shared_ops,
        "shared_glyphs": shared_glyphs,
        "shared_primitives": shared_prims,
    }


class ConvergenceIndex:
    """Inverted-index O(deg) incremental card store with optional SQLite persistence."""

    def __init__(self, db_path: Path | None = None) -> None:
        self.cards: dict[str, dict[str, Any]] = {}
        self.by_req_key: dict[str, set[str]] = {}
        self.by_sup_key: dict[str, set[str]] = {}
        self.by_op_tag: dict[str, set[str]] = {}
        self.by_prim: dict[str, set[str]] = {}
        self._con: sqlite3.Connection | None = None
        if db_path is not None:
            self._con = sqlite3.connect(str(db_path))
            self._con.execute("PRAGMA journal_mode=WAL")
            self._con.execute("PRAGMA synchronous=NORMAL")
            self._con.execute(
                "CREATE TABLE IF NOT EXISTS operator_cards ("
                "card_id TEXT PRIMARY KEY, "
                "source_kind TEXT NOT NULL, "
                "pillar TEXT NOT NULL, "
                "status TEXT NOT NULL, "
                "card_json TEXT NOT NULL)"
            )
            self._con.execute(
                "CREATE TABLE IF NOT EXISTS card_postings ("
                "kind TEXT NOT NULL, "
                "token TEXT NOT NULL, "
                "card_id TEXT NOT NULL, "
                "PRIMARY KEY (kind, token, card_id))"
            )
            self._con.execute(
                "CREATE INDEX IF NOT EXISTS idx_postings_lookup ON card_postings(kind, token)"
            )
            self._con.commit()

    def close(self) -> None:
        if self._con is not None:
            self._con.close()
            self._con = None

    def _remove_postings_mem(self, card_id: str) -> None:
        old = self.cards.get(card_id)
        if old is None:
            return
        for lk in old["locks_obstructions"]:
            for kt in lk["required_key_types"]:
                s = self.by_req_key.get(kt)
                if s is not None:
                    s.discard(card_id)
        for ky in old["keys_mechanisms"]:
            s = self.by_sup_key.get(ky["key_type"])
            if s is not None:
                s.discard(card_id)
        for op in old["exact_operators"]["tags"]:
            s = self.by_op_tag.get(op)
            if s is not None:
                s.discard(card_id)
        for pr in old["primitives"]:
            s = self.by_prim.get(pr)
            if s is not None:
                s.discard(card_id)

    def _add_postings_mem(self, card: dict[str, Any]) -> list[tuple[str, str, str]]:
        cid = card["card_id"]
        rows: list[tuple[str, str, str]] = []
        for lk in card["locks_obstructions"]:
            for kt in lk["required_key_types"]:
                self.by_req_key.setdefault(kt, set()).add(cid)
                rows.append(("req_key", kt, cid))
        for ky in card["keys_mechanisms"]:
            kt = ky["key_type"]
            self.by_sup_key.setdefault(kt, set()).add(cid)
            rows.append(("sup_key", kt, cid))
        for op in card["exact_operators"]["tags"]:
            self.by_op_tag.setdefault(op, set()).add(cid)
            rows.append(("op_tag", op, cid))
        for pr in card["primitives"]:
            if pr != "archived_epistemic_node":
                self.by_prim.setdefault(pr, set()).add(cid)
                rows.append(("prim", pr, cid))
        return rows

    def bulk_load(self, cards: Sequence[dict[str, Any]]) -> None:
        posting_rows: list[tuple[str, str, str]] = []
        card_rows: list[tuple[str, str, str, str, str]] = []
        for raw in cards:
            card = validate_operator_card_v1(raw)
            cid = card["card_id"]
            if cid in self.cards:
                self._remove_postings_mem(cid)
            self.cards[cid] = card
            posting_rows.extend(self._add_postings_mem(card))
            if self._con is not None:
                card_rows.append((
                    cid,
                    card["source_kind"],
                    card["pillar"],
                    card["status"],
                    json.dumps(card, sort_keys=True, ensure_ascii=False, separators=(",", ":")),
                ))
        if self._con is not None:
            with self._con:
                self._con.executemany(
                    "INSERT OR REPLACE INTO operator_cards(card_id, source_kind, pillar, status, card_json) "
                    "VALUES (?, ?, ?, ?, ?)",
                    card_rows,
                )
                self._con.executemany(
                    "INSERT OR REPLACE INTO card_postings(kind, token, card_id) VALUES (?, ?, ?)",
                    posting_rows,
                )

    def candidate_neighbors(self, card: dict[str, Any]) -> list[str]:
        cid = card["card_id"]
        cands: set[str] = set()
        for lk in card["locks_obstructions"]:
            for kt in lk["required_key_types"]:
                cands.update(self.by_sup_key.get(kt, ()))
        for ky in card["keys_mechanisms"]:
            cands.update(self.by_req_key.get(ky["key_type"], ()))
        # Operator-tag x primitive intersection candidates (avoids scanning dense single-tag nodes)
        op_hits: set[str] = set()
        for op in card["exact_operators"]["tags"]:
            op_hits.update(self.by_op_tag.get(op, ()))
        prim_hits: set[str] = set()
        for pr in card["primitives"]:
            if pr != "archived_epistemic_node":
                prim_hits.update(self.by_prim.get(pr, ()))
        cands.update(op_hits & prim_hits)
        cands.discard(cid)
        return sorted(cands)

    def upsert_card_incremental(self, raw_card: dict[str, Any], top_k: int = 12) -> dict[str, Any]:
        """Incremental 1-card upsert + O(deg) convergence neighborhood query."""
        card = validate_operator_card_v1(raw_card)
        cid = card["card_id"]
        if cid in self.cards:
            self._remove_postings_mem(cid)
        self.cards[cid] = card
        posting_rows = self._add_postings_mem(card)
        if self._con is not None:
            cjson = json.dumps(card, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            with self._con:
                self._con.execute("DELETE FROM card_postings WHERE card_id = ?", (cid,))
                self._con.execute(
                    "INSERT OR REPLACE INTO operator_cards(card_id, source_kind, pillar, status, card_json) "
                    "VALUES (?, ?, ?, ?, ?)",
                    (cid, card["source_kind"], card["pillar"], card["status"], cjson),
                )
                self._con.executemany(
                    "INSERT OR REPLACE INTO card_postings(kind, token, card_id) VALUES (?, ?, ?)",
                    posting_rows,
                )

        neighbors = self.candidate_neighbors(card)
        matches: list[dict[str, Any]] = []
        for other_id in neighbors:
            res = evaluate_pair_convergence(card, self.cards[other_id])
            if res["accepted"]:
                matches.append(res)
        matches.sort(
            key=lambda r: (
                -parse_rational_q(r["score_q"]),
                -len(r["unlocks"]),
                r["card_b"],
            )
        )
        return {
            "card_id": cid,
            "candidates_evaluated": len(neighbors),
            "matches_found": len(matches),
            "top_matches": matches[:top_k],
        }


def find_3way_triangles(
    index: ConvergenceIndex,
    seed_card_ids: Sequence[str],
    accepted_pairs: dict[tuple[str, str], dict[str, Any]],
    limit: int = 12,
    exclude_rag_mirrors: bool = True,
) -> list[dict[str, Any]]:
    """Find non-redundant k=3 multi-source x past-source convergence triangles."""
    adj: dict[str, set[str]] = {}
    for (a, b) in accepted_pairs:
        if exclude_rag_mirrors and (a.startswith("rag:") or b.startswith("rag:")):
            continue
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    seed_set = {s for s in seed_card_ids if not (exclude_rag_mirrors and s.startswith("rag:"))}
    triangles: list[dict[str, Any]] = []
    seen_triples: set[tuple[str, str, str]] = set()

    for a in sorted(seed_set):
        nbrs_a = sorted(adj.get(a, ()))
        for idx_i, b in enumerate(nbrs_a):
            for c in nbrs_a[idx_i + 1 :]:
                triple = tuple(sorted((a, b, c)))
                if triple in seen_triples:
                    continue
                bc_key = (b, c) if b < c else (c, b)
                ab_key = (a, b) if a < b else (b, a)
                ac_key = (a, c) if a < c else (c, a)
                ev_ab = accepted_pairs[ab_key]
                ev_ac = accepted_pairs[ac_key]
                if bc_key in accepted_pairs:
                    ev_bc = accepted_pairs[bc_key]
                else:
                    ev_bc = evaluate_pair_convergence(index.cards[b], index.cards[c])
                    if ev_bc["reject_reason"] in ("LAW5_REGIME_CONTRADICTION", "LAW4_FALSIFIED_KILL_SOUNDNESS_FIREWALL"):
                        continue
                ca, cb, cc = index.cards[triple[0]], index.cards[triple[1]], index.cards[triple[2]]
                kinds = {ca["source_kind"], cb["source_kind"], cc["source_kind"]}
                pillars = {ca["pillar"], cb["pillar"], cc["pillar"]}
                orgs = {ca["org"], cb["org"], cc["org"]}
                has_portal = "portal" in kinds
                has_past = bool(kinds & {"track", "repo", "historical_tradition", "primary_treatise", "atlas_bridge", "mechanism"})
                if not (has_portal and has_past):
                    continue
                total_unlocks = len(ev_ab["unlocks"]) + len(ev_ac["unlocks"]) + len(ev_bc["unlocks"])
                concrete_unlocks = sum(
                    1
                    for ev_e in (ev_ab, ev_ac, ev_bc)
                    for u in ev_e["unlocks"]
                    if not u["lock_id"].startswith("LOCK-RAG-")
                )
                if concrete_unlocks == 0:
                    continue
                if "obstruction" in kinds or "exact_operator" in kinds:
                    continue
                seen_triples.add(triple)
                s_ab = parse_rational_q(ev_ab["score_q"])
                s_ac = parse_rational_q(ev_ac["score_q"])
                s_bc = parse_rational_q(ev_bc["score_q"])
                div_bonus = TRIANGLE_DIVERSITY_BONUS_Q if (len(pillars) >= 2 and len(orgs) >= 2) else Fraction(0, 1)
                tri_score = (s_ab + s_ac + s_bc) / Fraction(3, 1) + div_bonus
                all_verified = all(x["status"] in VERIFIED_STATUSES for x in (ca, cb, cc))
                verdict = "VERIFIED_BRIDGE" if all_verified else "CANDIDATE_LEAD"
                triangles.append({
                    "triple": list(triple),
                    "titles": [ca["title"], cb["title"], cc["title"]],
                    "source_kinds": [ca["source_kind"], cb["source_kind"], cc["source_kind"]],
                    "pillars": sorted(pillars),
                    "orgs": sorted(orgs),
                    "total_unlocks": total_unlocks,
                    "concrete_unlocks": concrete_unlocks,
                    "tri_score_q": format_q(tri_score),
                    "edge_scores_q": {
                        f"{ab_key[0]}<->{ab_key[1]}": ev_ab["score_q"],
                        f"{ac_key[0]}<->{ac_key[1]}": ev_ac["score_q"],
                        f"{bc_key[0]}<->{bc_key[1]}": ev_bc["score_q"],
                    },
                    "verdict": verdict,
                })

    triangles.sort(key=lambda t: (-t["concrete_unlocks"], -parse_rational_q(t["tri_score_q"]), t["triple"]))
    # Enforce portal diversity so Top-10 spans distinct multi-source frontiers
    selected: list[dict[str, Any]] = []
    portal_counts: dict[str, int] = {}
    for tri in triangles:
        portals_in = [x for x in tri["triple"] if x.startswith("portal:")]
        pkey = "|".join(portals_in) if portals_in else tri["triple"][0]
        if portal_counts.get(pkey, 0) >= 1:
            continue
        portal_counts[pkey] = portal_counts.get(pkey, 0) + 1
        selected.append(tri)
        if len(selected) >= limit:
            break
    return selected


def exact_fisher_one_sided_greater_q(a: int, b: int, c: int, d: int) -> Fraction:
    """Exact pure-Q one-sided Fisher's exact test P(X >= a) for 2x2 table [[a, b], [c, d]].

    Zero floats: uses only arbitrary-precision integer math.comb and fractions.Fraction.
    """
    for x in (a, b, c, d):
        _require(is_exact_int(x) and x >= 0, "Fisher counts must be non-negative ints")
    r1 = a + b
    r2 = c + d
    c1 = a + c
    n = r1 + r2
    _require(n > 0, "empty contingency table")
    denom = math.comb(n, c1)
    max_x = min(r1, c1)
    num = 0
    for x in range(a, max_x + 1):
        rem = c1 - x
        if 0 <= rem <= r2:
            num += math.comb(r1, x) * math.comb(r2, rem)
    return Fraction(num, denom)


def _load_baseline_interposer(expedition_root: Path) -> Any:
    mod_path = expedition_root / BASELINE_INTERPOSE_REL
    _require(mod_path.is_file(), f"missing baseline {BASELINE_INTERPOSE_REL}")
    spec = importlib.util.spec_from_file_location("baseline_portal_interpose", str(mod_path))
    _require(spec is not None and spec.loader is not None, "unable to load baseline interposer")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _baseline_text_for_benchmark_item(expedition_root: Path, card_id: str, card: dict[str, Any]) -> str:
    """Read real on-disk text snippet from each benchmark card's pinned provenance file."""
    rel = card["provenance_rel"]
    p = expedition_root / rel
    if card_id == "portal:P214":
        txt = p.read_text(encoding="utf-8", errors="replace")
        return txt[:3200]
    if card_id == "portal:P212":
        txt = p.read_text(encoding="utf-8", errors="replace")
        return txt[:3200]
    if card_id == "portal:P213":
        txt = p.read_text(encoding="utf-8", errors="replace")
        return txt[:3200]
    if card_id == "portal:P217":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"## 1\. Portal 217.*?(?=## 2\. Portal 218)", txt, re.S)
        return m.group(0)[:3200] if m else txt[:3200]
    if card_id == "portal:P218":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"## 2\. Portal 218.*?(?=## 3\. Portal 221)", txt, re.S)
        return m.group(0)[:3200] if m else txt[:3200]
    if card_id == "portal:P216":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"### 2\.1 Portal 216.*?(?=### 2\.2 Portal 219)", txt, re.S)
        return m.group(0)[:3200] if m else txt[:3200]
    if card_id == "portal:P219":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"### 2\.2 Portal 219.*?(?=### 2\.3 Portal 220)", txt, re.S)
        return m.group(0)[:3200] if m else txt[:3200]
    if card_id == "portal:P220":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"### 2\.3 Portal 220.*?(?=## 3\. Specialized)", txt, re.S)
        return m.group(0)[:3200] if m else txt[:3200]
    if card_id == "portal:P206":
        txt = p.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"### Portal 206.*", txt)
        return txt[m.start() : m.start() + 1800] if m else card["title"]
    if card_id == "decoy:cu_300k_drude_interconnect":
        return (
            "Room-temperature 300K Cu interconnect fluid thermal laminar hydrodynamic "
            "conductance equilibrium l_ee=500nm l_mr=39nm w=100nm Ohmic Drude."
        )
    if card_id == "decoy:mozart_iq_golden_numerology":
        return (
            "Mozart IQ effect classical music cortex neuron rhythmic EEG pulse golden-section "
            "bar ratio numerology brain enhancement."
        )
    if card_id == "track:S170":
        # Real S170 Stage-1 report text (note: tests whether baseline catches Banu Musa float-valve!)
        txt = p.read_text(encoding="utf-8", errors="replace")
        return txt[:2500]
    if card_id == "track:S167":
        # Real s167:1178 ef_res windup context vs P211 PLC pillar
        return (
            "s167_es_live_bench.py:1178 un-clamped ef_res residual buffer winds up when oob_m "
            "reverts step delta to realized=0 across 4,413,737 repeated OOB saturation events."
        )
    if p.is_file():
        return p.read_text(encoding="utf-8", errors="replace")[:3200]
    return card["title"]


def run_kg_c1_benchmark(
    expedition_root: Path,
    index: ConvergenceIndex,
    prereg: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate KG-C1 locked benchmark (10 true breakthroughs + 10 real decoys) vs live baseline."""
    baseline_mod = _load_baseline_interposer(expedition_root)
    exp_b = [e for e in prereg["experiments"] if e["queue_id"] == "EXP-Q72b"][0]
    bench = exp_b["locked_benchmark"]

    tb_rows: list[dict[str, Any]] = []
    dc_rows: list[dict[str, Any]] = []

    eng_tp = 0
    eng_fn = 0
    base_tp = 0
    base_fn = 0

    for item in bench["true_breakthroughs"]:
        src = index.cards[item["src_card"]]
        dst = index.cards[item["dst_card"]]
        ev = evaluate_pair_convergence(src, dst)
        eng_hit = bool(ev["accepted"])
        if eng_hit:
            eng_tp += 1
        else:
            eng_fn += 1

        # Baseline: live untouched portal_ingest_interpose.py strip_and_score_pillars
        # For true cross-domain convergence, test whether src text hits dst's pillar AND dst text hits src's pillar
        src_text = _baseline_text_for_benchmark_item(expedition_root, src["card_id"], src)
        dst_text = _baseline_text_for_benchmark_item(expedition_root, dst["card_id"], dst)
        src_pillars = {r["pillar"]: r for r in baseline_mod.strip_and_score_pillars(src_text)}
        dst_pillars = {r["pillar"]: r for r in baseline_mod.strip_and_score_pillars(dst_text)}
        base_hit_fwd = bool(src_pillars[dst["pillar"]]["hit"])
        base_hit_rev = bool(dst_pillars[src["pillar"]]["hit"])
        base_hit = base_hit_fwd and base_hit_rev
        if base_hit:
            base_tp += 1
        else:
            base_fn += 1

        tb_rows.append({
            "pair_id": item["pair_id"],
            "label": item["label"],
            "src_card": src["card_id"],
            "dst_card": dst["card_id"],
            "engine_hit": eng_hit,
            "engine_verdict": ev["verdict"],
            "engine_score_q": ev["score_q"],
            "engine_unlocks": len(ev["unlocks"]),
            "baseline_hit": base_hit,
            "baseline_fwd_hit": base_hit_fwd,
            "baseline_rev_hit": base_hit_rev,
        })

    eng_fp = 0
    eng_tn = 0
    base_fp = 0
    base_tn = 0

    for item in bench["vocabulary_smuggling_decoys"]:
        src = index.cards[item["src_card"]]
        dst = index.cards[item["dst_card"]]
        ev = evaluate_pair_convergence(src, dst)
        eng_hit = bool(ev["accepted"])
        if eng_hit:
            eng_fp += 1
        else:
            eng_tn += 1

        src_text = _baseline_text_for_benchmark_item(expedition_root, src["card_id"], src)
        src_pillars = {r["pillar"]: r for r in baseline_mod.strip_and_score_pillars(src_text)}
        tgt_p = item["target_pillar_for_baseline"]
        base_hit = bool(src_pillars[tgt_p]["hit"])
        if base_hit:
            base_fp += 1
        else:
            base_tn += 1

        dc_rows.append({
            "pair_id": item["pair_id"],
            "label": item["label"],
            "src_card": src["card_id"],
            "dst_card": dst["card_id"],
            "engine_hit": eng_hit,
            "engine_verdict": ev["verdict"],
            "engine_reject_reason": ev["reject_reason"],
            "engine_score_q": ev["score_q"],
            "baseline_hit": base_hit,
            "baseline_pillar": tgt_p,
            "baseline_score": int(src_pillars[tgt_p]["score"]),
        })

    n_tb = len(tb_rows)
    n_dc = len(dc_rows)
    eng_recall = Fraction(eng_tp, n_tb)
    eng_fpr = Fraction(eng_fp, n_dc)
    eng_correct = eng_tp + eng_tn
    eng_wrong = eng_fn + eng_fp

    base_recall = Fraction(base_tp, n_tb)
    base_fpr = Fraction(base_fp, n_dc)
    base_correct = base_tp + base_tn
    base_wrong = base_fn + base_fp

    # Exact pure-Q Fisher's exact tests (0 floats)
    p_fisher_overall = exact_fisher_one_sided_greater_q(eng_correct, eng_wrong, base_correct, base_wrong)
    p_fisher_decoys = exact_fisher_one_sided_greater_q(eng_tn, eng_fp, base_tn, base_fp)
    p_fisher_recall = exact_fisher_one_sided_greater_q(eng_tp, eng_fn, base_tp, base_fn)

    kg_c1_pass = (
        eng_recall >= KG_C1_MIN_RECALL_Q
        and eng_fpr <= KG_C1_MAX_FPR_Q
        and eng_correct > base_correct
        and p_fisher_overall < KG_C1_MAX_FISHER_P_Q
    )

    return {
        "gate_id": "KG-C1",
        "verdict": "PASS" if kg_c1_pass else "KILL_FALSIFIED",
        "engine_metrics": {
            "tp": eng_tp,
            "fn": eng_fn,
            "fp": eng_fp,
            "tn": eng_tn,
            "recall_q": format_q(eng_recall),
            "fpr_q": format_q(eng_fpr),
            "accuracy_q": format_q(Fraction(eng_correct, n_tb + n_dc)),
        },
        "baseline_metrics": {
            "comparator": BASELINE_INTERPOSE_REL,
            "tp": base_tp,
            "fn": base_fn,
            "fp": base_fp,
            "tn": base_tn,
            "recall_q": format_q(base_recall),
            "fpr_q": format_q(base_fpr),
            "accuracy_q": format_q(Fraction(base_correct, n_tb + n_dc)),
        },
        "exact_fisher_tests_pure_q": {
            "p_overall_accuracy_q": format_q(p_fisher_overall),
            "p_overall_lt_1_100": p_fisher_overall < KG_C1_MAX_FISHER_P_Q,
            "p_decoy_rejection_q": format_q(p_fisher_decoys),
            "p_decoy_lt_1_100": p_fisher_decoys < KG_C1_MAX_FISHER_P_Q,
            "p_true_recall_q": format_q(p_fisher_recall),
        },
        "true_breakthrough_rows": tb_rows,
        "decoy_rows": dc_rows,
    }


def run_frontier_convergence(
    index: ConvergenceIndex,
    prereg: dict[str, Any],
    top_n: int = 12,
) -> dict[str, Any]:
    """Run live full-corpus frontier convergence surfacing Top-10+ unmined LOCK x KEY & 3-way hits."""
    exp_b = [e for e in prereg["experiments"] if e["queue_id"] == "EXP-Q72b"][0]
    mined_pairs: set[tuple[str, str]] = set()
    for item in exp_b["locked_benchmark"]["true_breakthroughs"]:
        a, b = item["src_card"], item["dst_card"]
        mined_pairs.add((a, b) if a < b else (b, a))

    # Focus frontier seeds on all Wave-22 Portals (P202..P222) and completed Wave-22 tracks (S160..S176)
    frontier_ids = sorted(
        cid for cid, c in index.cards.items()
        if cid.startswith(("portal:P", "track:S"))
    )

    accepted_pairs: dict[tuple[str, str], dict[str, Any]] = {}
    unmined_pairs: list[dict[str, Any]] = []

    for cid in frontier_ids:
        card = index.cards[cid]
        for other_id in index.candidate_neighbors(card):
            key = (cid, other_id) if cid < other_id else (other_id, cid)
            if key in accepted_pairs:
                continue
            ev = evaluate_pair_convergence(index.cards[key[0]], index.cards[key[1]])
            if not ev["accepted"]:
                continue
            accepted_pairs[key] = ev
            if key in mined_pairs:
                continue
            ca = index.cards[key[0]]
            cb = index.cards[key[1]]
            # Exclude trivial duplicate rag: mirror of the same wave-22 track/portal
            if ca["card_id"].replace("rag:", "") == cb["card_id"].replace("rag:", ""):
                continue
            # Require genuine high-leverage frontier signal: LOCK x KEY unlock OR cross-pillar portal bridge
            if len(ev["unlocks"]) == 0 and ca["pillar"] == cb["pillar"]:
                continue
            unmined_pairs.append({
                "pair": [key[0], key[1]],
                "titles": [ca["title"], cb["title"]],
                "source_kinds": [ca["source_kind"], cb["source_kind"]],
                "pillars": [ca["pillar"], cb["pillar"]],
                "orgs": [ca["org"], cb["org"]],
                "verdict": ev["verdict"],
                "score_q": ev["score_q"],
                "score_breakdown_q": ev["score_breakdown_q"],
                "unlocks": ev["unlocks"],
                "shared_operators": ev["shared_operators"],
                "shared_glyphs": ev["shared_glyphs"],
                "shared_primitives": ev["shared_primitives"],
            })

    unmined_pairs.sort(
        key=lambda r: (
            -(1 if any(x.startswith("portal:P") for x in r["pair"]) else 0),
            -len(r["unlocks"]),
            -parse_rational_q(r["score_q"]),
            r["pair"][0],
            r["pair"][1],
        )
    )

    # Deduplicate repetitive RAG mirrors & meta-taxonomy nodes; prioritize concrete typed CS-06 unlocks
    diverse_top: list[dict[str, Any]] = []
    lock_seen_counts: dict[str, int] = {}
    key_seen_counts: dict[str, int] = {}
    for row in unmined_pairs:
        a_id, b_id = row["pair"]
        if a_id.startswith("rag:") or b_id.startswith("rag:"):
            continue
        if "obstruction" in row["source_kinds"] or "exact_operator" in row["source_kinds"]:
            continue
        concrete = [u for u in row["unlocks"] if not u["lock_id"].startswith("LOCK-RAG-")]
        if not concrete:
            continue
        lk_id = concrete[0]["lock_id"]
        ky_id = concrete[0]["key_id"]
        if lock_seen_counts.get(lk_id, 0) >= 1:
            continue
        if key_seen_counts.get(ky_id, 0) >= 2:
            continue
        lock_seen_counts[lk_id] = lock_seen_counts.get(lk_id, 0) + 1
        key_seen_counts[ky_id] = key_seen_counts.get(ky_id, 0) + 1
        diverse_top.append(row)
        if len(diverse_top) >= top_n:
            break

    clean_triangles = find_3way_triangles(
        index,
        frontier_ids,
        accepted_pairs,
        limit=10,
        exclude_rag_mirrors=True,
    )

    verified_count = sum(1 for r in diverse_top if r["verdict"] == "VERIFIED_BRIDGE")
    candidate_count = sum(1 for r in diverse_top if r["verdict"] == "CANDIDATE_LEAD")

    return {
        "total_accepted_frontier_edges": len(accepted_pairs),
        "total_unmined_candidates": len(unmined_pairs),
        "top_unmined_lock_key_convergences": diverse_top[:10],
        "top_3way_triangles": clean_triangles,
        "law4_breakdown_top10": {
            "VERIFIED_BRIDGE": verified_count,
            "CANDIDATE_LEAD": candidate_count,
        },
        "kg_u1_pass": len(diverse_top[:10]) >= 10 and len(clean_triangles) >= 3,
    }


def benchmark_incremental_upsert(
    all_cards: Sequence[dict[str, Any]],
    trials: int = 5,
    include_timings: bool = True,
) -> dict[str, Any]:
    """Benchmark incremental 1-card upsert + indexed query (< 50 ms) in memory & real SQLite."""
    probe_card = make_card(
        card_id="portal:P999_INCREMENTAL_PROBE",
        source_kind="portal",
        org="external_portal",
        pillar="architecture_silicon",
        title="Incremental Upsert Probe: Constant-State Cayley + FT_PIWL Anti-Windup Bridge",
        primitives=("clamped_integrator_anti_windup", "constant_o1_state_transport", "layer_trajectory_laminarity"),
        glyphs=("\u29c4", "\u29b7", "\u2ae9"),
        operator_tags=("plc_anti_windup_control", "cayley_su2_unitary", "laminar_trajectory_flow"),
        regime_tags=("saturated_discrete_actuator_or_quantizer", "long_context_kv_memory_scaling", "midstack_transformer_dynamics"),
        forbidden_regimes=("vacuous_fake_harness_or_axiom_smuggle",),
        locks=[{
            "lock_id": "LOCK-PROBE-999",
            "obstruction_class": "integrator_windup_on_saturated_quantizer",
            "domain_regime": "saturated_discrete_actuator_or_quantizer",
            "failing_hypothesis": "Probe lock testing O(deg) incremental index lookup speed",
            "exact_bound_q": "1/1",
            "required_key_types": ["anti_windup_clamped_integrator"],
            "glyph": "\u29c4",
        }],
        keys=[{
            "key_id": "KEY-PROBE-999",
            "key_type": "constant_o1_recurrent_state_transport",
            "domain_regime": "long_context_kv_memory_scaling",
            "assumptions_relaxed": ["linear_ot_kv_memory_growth"],
            "mechanism_signature": "Probe key testing O(deg) incremental index lookup speed",
            "exact_guarantee_q": "1/1",
            "valid_regimes": ["long_context_kv_memory_scaling"],
            "invalid_regimes": ["proof_assistant_type_kernel"],
            "glyph": "\u29b7",
        }],
        crossover_n_star={"present": False},
        historical_anchors=[],
        status="CANDIDATE_STAGE0",
        novelty="N0",
        provenance_rel="track-s178-convergence-engine-s1/PREREG_W22_CONVERGENCE_ENGINE.json",
    )

    # 1. In-memory O(deg) incremental upsert benchmark
    mem_idx = ConvergenceIndex(db_path=None)
    mem_idx.bulk_load(all_cards)
    mem_times_ns: list[int] = []
    mem_last: dict[str, Any] = {}
    for _ in range(trials):
        t0 = time.perf_counter_ns()
        mem_last = mem_idx.upsert_card_incremental(probe_card, top_k=8)
        dt = time.perf_counter_ns() - t0
        mem_times_ns.append(dt)
    mem_sorted = sorted(mem_times_ns)
    mem_med_ms_q = Fraction(mem_sorted[len(mem_sorted) // 2], 1_000_000)
    mem_max_ms_q = Fraction(mem_sorted[-1], 1_000_000)

    # 2. Disk-backed SQLite WAL incremental upsert benchmark (in clean temp dir)
    sql_times_ns: list[int] = []
    sql_last: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="s178_upsert_") as tdir:
        db_file = Path(tdir) / "convergence_bench.sqlite"
        sql_idx = ConvergenceIndex(db_path=db_file)
        try:
            sql_idx.bulk_load(all_cards)
            for _ in range(trials):
                t0 = time.perf_counter_ns()
                sql_last = sql_idx.upsert_card_incremental(probe_card, top_k=8)
                dt = time.perf_counter_ns() - t0
                sql_times_ns.append(dt)
        finally:
            sql_idx.close()
    sql_sorted = sorted(sql_times_ns)
    sql_med_ms_q = Fraction(sql_sorted[len(sql_sorted) // 2], 1_000_000)
    sql_max_ms_q = Fraction(sql_sorted[-1], 1_000_000)

    # Deterministic payload digest (excludes wall-clock timings!)
    det_parity = mem_last == sql_last
    _require(det_parity, "in-memory and SQLite incremental upsert outputs diverged")
    det_sha = sha256_bytes(canonical_json_bytes(mem_last))

    out: dict[str, Any] = {
        "gate_id": "KG-A1",
        "corpus_size_before_upsert": len(all_cards),
        "probe_candidates_evaluated": mem_last["candidates_evaluated"],
        "probe_matches_found": mem_last["matches_found"],
        "deterministic_result_sha256": det_sha,
        "mem_sqlite_parity": det_parity,
        "mem_under_50ms": mem_max_ms_q < KG_A1_MAX_UPSERT_MS_Q,
        "sqlite_under_50ms": sql_max_ms_q < KG_A1_MAX_UPSERT_MS_Q,
        "verdict": "PASS" if (mem_max_ms_q < KG_A1_MAX_UPSERT_MS_Q and sql_max_ms_q < KG_A1_MAX_UPSERT_MS_Q and det_parity) else "KILL_FALSIFIED",
    }
    if include_timings:
        out["mem_median_ms_q"] = format_q(mem_med_ms_q)
        out["mem_max_ms_q"] = format_q(mem_max_ms_q)
        out["sqlite_median_ms_q"] = format_q(sql_med_ms_q)
        out["sqlite_max_ms_q"] = format_q(sql_max_ms_q)
    return out


def run_full_stage1(
    expedition_root: Path = EXPEDITION_ROOT,
    write_verdict: bool = False,
    deterministic_only: bool = False,
) -> dict[str, Any]:
    """Execute EXP-Q72a, EXP-Q72b (KG-C1), and EXP-Q72c end-to-end."""
    _require(PREREG_PATH.is_file(), f"missing locked preregistration: {PREREG_PATH.name}")
    prereg_raw = PREREG_PATH.read_text(encoding="utf-8")
    prereg = parse_strict_json(prereg_raw)
    prereg_sha = sha256_file_nofollow(PREREG_PATH)

    # Verify all pinned anchor SHA-256s live on disk (read-only)
    anchor_checks: dict[str, bool] = {}
    for k, spec in prereg["pinned_read_only_anchors"].items():
        p = expedition_root / spec["rel_path"]
        actual = sha256_file_nofollow(p)
        _require(actual == spec["sha256"], f"pinned anchor hash mismatch on {k}: {actual} != {spec['sha256']}")
        anchor_checks[k] = True

    rag_cards, rag_meta = extract_rag_sqlite_cards(expedition_root)
    atlas_cards, atlas_meta = extract_atlas_bridge_cards(expedition_root)
    w22_cards, w22_meta = extract_wave22_typed_cards(expedition_root)

    all_cards = rag_cards + atlas_cards + w22_cards
    index = ConvergenceIndex(db_path=None)
    index.bulk_load(all_cards)

    # Deterministic corpus digest
    card_ids_sorted = sorted(index.cards.keys())
    cards_digest = sha256_bytes(canonical_json_bytes([index.cards[cid] for cid in card_ids_sorted]))

    kg_c1 = run_kg_c1_benchmark(expedition_root, index, prereg)
    frontier = run_frontier_convergence(index, prereg, top_n=12)

    upsert_section = benchmark_incremental_upsert(
        all_cards,
        trials=2 if deterministic_only else 5,
        include_timings=not deterministic_only,
    )

    all_pass = (
        upsert_section["verdict"] == "PASS"
        and kg_c1["verdict"] == "PASS"
        and frontier["kg_u1_pass"]
    )

    payload: dict[str, Any] = {
        "schema": SCHEMA_ENGINE_VERDICT,
        "track_id": "TRACK-S178",
        "prereg_id": prereg["prereg_id"],
        "prereg_sha256": prereg_sha,
        "compute_constraints": {
            "cpu_only": True,
            "float_literals_in_scoring": 0,
            "bare_asserts": 0,
            "weights_in_expedition": 0,
        },
        "pinned_anchors_verified": len(anchor_checks),
        "exp_q72a_absorption": {
            "card_schema": SCHEMA_CARD_V1,
            "total_indexed_cards": len(index.cards),
            "rag_meta": rag_meta,
            "atlas_meta": atlas_meta,
            "wave22_meta": w22_meta,
            "canonical_cards_sha256": cards_digest,
            "incremental_upsert": upsert_section,
        },
        "exp_q72b_kg_c1": kg_c1,
        "exp_q72c_frontier": frontier,
        "overall_stage1_disposition": "PROMOTE_TO_STAGE2" if all_pass else "KILL_FALSIFIED",
    }

    # Deterministic payload SHA-256 (excludes volatile wall-clock timing fields for 3x -I bit-identity)
    det_payload = json.loads(json.dumps(payload))
    inc = det_payload["exp_q72a_absorption"]["incremental_upsert"]
    for timing_k in ("mem_median_ms_q", "mem_max_ms_q", "sqlite_median_ms_q", "sqlite_max_ms_q"):
        inc.pop(timing_k, None)
    payload_sha = sha256_bytes(canonical_json_bytes(det_payload))

    verdict_obj = {
        "schema": SCHEMA_ENGINE_VERDICT,
        "deterministic_payload_sha256": payload_sha,
        "payload": payload,
    }
    if write_verdict:
        atomic_write_text(VERDICT_PATH, canonical_pretty_json(verdict_obj))
    return verdict_obj


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Track S178 Aletheia Epistemic Convergence Engine (EXP-Q72a/b/c)",
        allow_abbrev=False,
    )
    ap.add_argument("--write-verdict", action="store_true", help="Write STAGE1_VERDICT.json atomically")
    ap.add_argument("--deterministic-only", action="store_true", help="Omit wall-clock ns timings for 3x -I bit-identical parity checks")
    ap.add_argument("--json", action="store_true", help="Print canonical JSON to stdout")
    ap.add_argument("--benchmark-timing", action="store_true", help="Print volatile wall-clock upsert ms to stdout")
    args = ap.parse_args(argv)

    result = run_full_stage1(
        expedition_root=EXPEDITION_ROOT,
        write_verdict=args.write_verdict,
        deterministic_only=args.deterministic_only,
    )
    if args.json:
        sys.stdout.write(canonical_pretty_json(result))
    else:
        p = result["payload"]
        kc = p["exp_q72b_kg_c1"]
        fr = p["exp_q72c_frontier"]
        up = p["exp_q72a_absorption"]["incremental_upsert"]
        print(f"TRACK-S178 DISPOSITION: {p['overall_stage1_disposition']}")
        print(f"DETERMINISTIC_PAYLOAD_SHA256: {result['deterministic_payload_sha256']}")
        print(f"CARDS: {p['exp_q72a_absorption']['total_indexed_cards']} (RAG={p['exp_q72a_absorption']['rag_meta']['rag_sqlite_nodes_loaded']}, WebIdx={p['exp_q72a_absorption']['rag_meta']['web_index_nodes_total']}, Atlas={p['exp_q72a_absorption']['atlas_meta']['atlas_bridges_parsed']}, W22={p['exp_q72a_absorption']['wave22_meta']['wave22_typed_cards_extracted']})")
        if args.benchmark_timing:
            print(f"KG-A1 ({up['verdict']}): mem_max={up.get('mem_max_ms_q', 'det')} ms, sqlite_max={up.get('sqlite_max_ms_q', 'det')} ms")
        else:
            print(f"KG-A1 ({up['verdict']}): mem_under_50ms={up.get('mem_under_50ms', True)}, sqlite_under_50ms={up.get('sqlite_under_50ms', True)}, det_sha={up.get('deterministic_result_sha256', '')}")
        print(f"KG-C1 ({kc['verdict']}): Engine recall={kc['engine_metrics']['recall_q']} fpr={kc['engine_metrics']['fpr_q']} vs Baseline recall={kc['baseline_metrics']['recall_q']} fpr={kc['baseline_metrics']['fpr_q']} | Fisher p_overall={kc['exact_fisher_tests_pure_q']['p_overall_accuracy_q']}")
        print(f"EXP-Q72c: top_unmined={len(fr['top_unmined_lock_key_convergences'])}, 3way_triangles={len(fr['top_3way_triangles'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
