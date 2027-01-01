#!/usr/bin/env python3
"""
Track S141: Cross-Org & Historical-Corpus Epistemic Web Index & Automatic
Interposition Engine (`SOP-16` + Continual Hyperspheric Fold `S^3`).

Indexes all 5 public GitHub orgs (`Foundation-0`, `Moissanite-Labs`,
`siliconcordat`, `aska-physical`, `Proven-Commons`), active public open PRs,
expedition tracks (`track-s*`), frontier portals (`cartography/frontier_portals.md`),
primary historical treatise families (`islamic-scientific-heritage-text` directory
metadata only — zero raw dumps, zero host paths), and public `ahrazzle/...`
Hugging Face releases.

Architecture invariants:
  - 100% pure Python 3 stdlib, zero bare `assert`s, zero floats on scoring or
    verification trust paths (`fractions.Fraction` exact rational arithmetic only).
  - Hard fail-closed privacy guard (`PRIVACY_VIOLATION`) rejecting private orgs,
    `private-publish/`, `aletheia-corpus`, host `/home/` paths, and secret tokens.
  - Atomic `flock`-guarded writes and tamper-evident canonical `index_sha256`.
  - Clean `--hyperspheric-fold --json` stage for Continual Hyperspheric Fold
    Pass 54+, plus `--build`, `--verify`, `--interpose`, and `--query`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import errno
import fcntl
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import time
from typing import Any, Iterator, Sequence
import unicodedata


SCHEMA_VERSION = "aletheia.hyperspheric_epistemic_web_index.v1"

ALLOWED_PUBLIC_ORGS: tuple[str, ...] = (
    "Foundation-0",
    "Moissanite-Labs",
    "siliconcordat",
    "aska-physical",
    "Proven-Commons",
    "ahrazzle",
)
ALLOWED_INTERNAL_PROVENANCES: tuple[str, ...] = (
    "expedition",
    "historical_corpus",
    "huggingface_public",
)
ALLOWED_ALL_ORGS: frozenset[str] = frozenset(ALLOWED_PUBLIC_ORGS + ALLOWED_INTERNAL_PROVENANCES)

FORBIDDEN_PRIVATE_ORGS: frozenset[str] = frozenset(("[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]"))
FORBIDDEN_REPO_NAMES: tuple[str, ...] = ("aletheia-corpus",)
FORBIDDEN_PATH_TOKENS: tuple[str, ...] = (
    "private-publish/",
    "private-publish\\",
)
_HOST_PATH_LEAK_RE = re.compile(r"/(?:home|Users)/[A-Za-z0-9._-]+/[A-Za-z0-9._/-]+")
_PRIVATE_PUBLISH_RE = re.compile(r"private-publish[/\\]")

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

VALID_KINDS: frozenset[str] = frozenset((
    "public_repo",
    "open_pr",
    "expedition_track",
    "frontier_portal",
    "historical_treatise",
    "hf_release",
    "theorem_lean",
))

VALID_BRIDGE_CLASSES: frozenset[str] = frozenset((
    "HISTORICAL_INTERPOSITION",
    "CROSS_ORG_EXACT_OP",
    "SHARED_OBSTRUCTION",
    "OPEN_PR_BRIDGE",
))

TOP_CONNECTIONS_LIMIT = 6
PORTAL_FILE_MAX_BYTES = 16 * 1024 * 1024
_RATIONAL_RE = re.compile(r"^-?[0-9]+/[0-9]+$")
_HOST_PATH_SCRUB_RE = re.compile(r"(?:/" + r"home|" + r"/" + r"Users)/[^\s\"'`)\]>]+")
_PRIVATE_DIR_TOKENS: tuple[str, ...] = (
    "private",
    "wc-opti",
    "wc-spec",
    "wc-showcase",
    "halo-private",
    "chabi",
    "meta_private",
    "hold_private_tos",
)
_PRIVATE_PORTAL_LINE_RE = re.compile(
    r"(?:private-publish[/\\]|chabi[/\\]|HOLD_PRIVATE_TOS|meta_private|"
    r"\b(?:wc-opti|wc-spec|wc-showcase|halo-private|halo_hf_space|halo_trajectories|"
    r"halo_3seed_results|modal_run_halo_3seed)\b)",
    re.IGNORECASE,
)

# Top active public repos queried read-only for open PRs (strictly subset of 141 public repos).
DEFAULT_ACTIVE_PR_REPOS: tuple[str, ...] = (
    "Foundation-0/bayt-al-hikma",
    "Foundation-0/fractals",
    "Foundation-0/aletheia",
    "Foundation-0/incentre-lattices",
    "Foundation-0/formal-claims-audit",
    "Foundation-0/math0",
    "Foundation-0/point-charges",
    "Foundation-0/gfq-codes",
    "Foundation-0/f0",
    "Foundation-0/cave-expedition",
    "Moissanite-Labs/holosphere",
    "Moissanite-Labs/holoemit",
    "Moissanite-Labs/silikernels",
    "Moissanite-Labs/silisense",
    "Moissanite-Labs/weft",
    "Moissanite-Labs/siliquant",
    "Moissanite-Labs/siligemma",
    "Moissanite-Labs/silqing",
    "Moissanite-Labs/siliqwen",
    "Moissanite-Labs/silitrain",
    "Moissanite-Labs/silitok",
    "Moissanite-Labs/sililoop",
    "Moissanite-Labs/silistack",
    "Moissanite-Labs/warp-drive",
    "Moissanite-Labs/fractal-neural-synthesis",
    "Moissanite-Labs/abios",
    "siliconcordat/weft",
    "siliconcordat/warp",
    "siliconcordat/mde",
    "siliconcordat/loom",
    "aska-physical/optifab",
    "aska-physical/cfrp-strengthening",
    "Proven-Commons/mcproof",
)

# 24 canonical Law-5 exact-operator fingerprint rules (deterministic, zero language smuggling).
OPERATOR_RULES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("aletheia_calculus", (
        "\u29c4", "\u29c5", "\u29b7", "\u27e0", "\u29c7", "\u29ba", "\u2a69", "\u2ae9",
        "schur complement", "aletheia calculus", "dark-mode", "dark mode", "darboux",
    )),
    ("cayley_su2_unitary", (
        "cayley", "su(2)", "su2", "holonomy", "quaternion", "s^3", "s³", "3-sphere", "hopf",
        "hypersphere", "holosphere", "unitary", "so(8)", "so(k)",
    )),
    ("palindromic_strang_bch", (
        "palindromic", "strang", "bch", "trotter", "symmetric splitting", "symplectic",
    )),
    ("logfree_power_bracket", (
        "no-log", "no log", "no logarithms", "log-free", "logfree", "exponent-bracket",
        "exponent bracket", "power-law", "power law", "magnification", "scale invariance",
        "discrete scale", "self-similar", "fractal dimension", "box-count", "box counter",
        "scaling-check", "across scales", "multiscale", "scale-free", "three-scale",
        "percolation",
    )),
    ("banach_cubic_contraction", (
        "banach", "contraction", "fixed-point", "fixed point", "al-kashi", "al_kashi",
        "kashi", "sin 1", "chord-doubling", "chord doubling", "quadratic",
        "cubic", "micro-step retention", "local continuity", "bifurcation",
        "polymath",
    )),
    ("secded_a16_hamming", (
        "secded", "a_16", "a_{16}", "a16", "hamming", "parity-check", "parity bit",
        "quantiz", "bpw", "int8", "siliquant", "blockh4", "quadlpt", "quadsnake",
        "flash reduction", "razor",
    )),
    ("antagonistic_opposing_pair", (
        "antagonistic", "opposing pair", "dual-pole", "dual pole", "ncap",
        "gait bifurcation", "poloidal", "toroidal", "bingham", "viscoplastic",
    )),
    ("stereographic_weierstrass", (
        "stereographic", "weierstrass", "rational paramet", "pythagorean", "conformal",
    )),
    ("spherical_harmonic_gegenbauer", (
        "spherical harmonic", "gegenbauer", "multipole", "legendre", "zonal",
        "harmonic tripod", "fourier", "chebyshev", "spectral",
    )),
    ("woodbury_rank_update", (
        "woodbury", "rank-1", "rank update", "s_fast", "associative memory", "v_ring",
        "kronecker", "low-rank", "post-standardization rank", "rank ~", "rank (",
        "chunk32", "hmma",
    )),
    ("weft_16b_rollback", (
        "weft", "rollback", "16 b", "16-byte", "merkle", "bounded edit", "self-edit",
        "adaptive model", "weight-space",
    )),
    ("two_clock_witness", (
        "two-clock", "two clock", "pont_beta", "hurst", "cutoff", "witness",
        "decoherence", "readable record", "proper time",
    )),
    ("procedural_boundary_seed", (
        "procedural", "bifurcation boundary", "fractal boundary", "mandelbrot",
        "escape kernel", "coordinate seed", "24-byte", "fractal", "vogel spiral",
        "aperture", "kolmogorov", "shannon entropy", "sierpinski", "∂m",
    )),
    ("zero_spill_sm86_ptx", (
        "sm_86", "sm86", "ptx", "sass", "0 b spill", "zero-spill", "zero spill",
        "cuda", "triton", "warp-shuffle", "silikernels",
    )),
    ("avx512_vnni_l3", (
        "avx-512", "avx512", "vnni", "vbmi", "l3 cache", "cache-resident", "simd",
    )),
    ("lean4_pure_init", (
        "lean 4", "lean4", "pure-init", "pure_init", "0 sorry", "axiom", "mcproof",
        "formal proof", "theorem", "lean-svm",
    )),
    ("zipf_tier_roofline", (
        "zipf", "dram tier", "storage tier", "tiering", "roofline", "moe", "kv cache",
        "offload", "edge microcontroller", "edge device", "edge inference",
        "microcontroller", "bandwidth", "dram",
    )),
    ("host_contention_control", (
        "contention", "sentinel", "governor", "delay-bandwidth", "thermal",
        "throttl", "silisense", "screenpad", "display guard", "exoskeleton",
    )),
    ("arabic_morphology_mesh", (
        "arabic", "bayt al-hikma", "bayt_al_hikma", "bayt-al-hikma", "hikma", "wazn",
        "root-pattern", "openiti", "quranic", "islamic", "heritage", "manazir",
        "qanun", "tibb", "mizan", "tasrif", "hisab", "jabr", "handasa", "kitab",
        "risala", "sharh", "muhitiyya",
    )),
    ("lattice_sphere_packing", (
        "lattice", "sphere packing", "e8", "e_8", "leech", "niemeier", "honeycomb",
        "incentre", "boride", "voronoi", "coprime", "z/9z", "zmod 9", "divisor",
        "amicable", "thabit",
    )),
    ("rigid_polyhedra_geometry", (
        "polyhedr", "rigidity", "maraldi", "geodes", "curvature", "khayyam",
        "quadrilateral", "tusi", "hyperbola", "caustic", "optics", "reflection",
        "rainbow", "farisi", "haytham", "biruni", "geometry", "geometric",
    )),
    ("celestial_astrometry", (
        "astronom", "astrometr", "cosmic", "kepler", "orbit", "solar", "galaxy",
        "exoplanet", "zij", "ephemer", "gravity", "gravitational", "horizon",
        "celestial", "almagest", "hay_a", "kawakib",
    )),
    ("thermal_structural_optifab", (
        "optifab", "datacenter", "cfrp", "truss", "venturi", "darcy", "brinkman",
        "hydrostatic", "alloy", "khazini", "structural", "cooling", "mechanics",
        "chemistry", "medicine", "pulmonary", "nafis", "saydana",
    )),
    ("formal_statement_fidelity", (
        "statement-fidelity", "statement fidelity", "audit-check", "mutation",
        "preregist", "falsifi", "kill gate", "matched control", "null control",
        "ablation", "cross-validation", "10-fold cv", "leak-free", "verifier",
        "certificate", "reproducib", "vacuous case", "second route",
    )),
)

# 10 canonical structural obstruction rules.
OBSTRUCTION_RULES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("catastrophic_cancellation_kappa", (
        "cancellation", "chord-cancellation", "condition number", "conditioning",
        "ill-condition", "post-standardization rank", "rank collapse", "col-spread",
        "kappa", "density-gap", "bits lost",
    )),
    ("non_abelian_anti_homomorphism", (
        "non-abelian", "nonabelian", "commutator", "holonomy", "anti-homomorphism",
        "s_3", "a_5", "order-dependent",
    )),
    ("prose_vs_kernel_gap", (
        "prose-vs-kernel", "prose vs kernel", "w4-obs-2", "w16-obs-2", "bv_decide",
        "native_decide", "unconstrained structure", "constant stub", "statement-fidelity",
        "statement fidelity",
    )),
    ("decoherence_without_record", (
        "decoherence", "readable record", "witness map", "without record",
    )),
    ("orthogonal_shrinkage", (
        "shrinkage", "orthogon", "renorm", "norm collapse", "projection drift",
    )),
    ("float64_mantissa_cliff", (
        "float64", "fp64", "f_64", "ieee-754", "mantissa", "53 significand", "ulp",
        "precision cliff", "bit-collision", "10^8", "magnification",
        "arbitrary-precision", "pure-q", "pure-z/q", "pure-$\\mathbb{q}$",
        "pure-$\\mathbb{z}/\\mathbb{q}$", "zero float", "zero-float",
        "exact integer fraction", "q16.16", "fixed-radix",
    )),
    ("s2_hippopede_curvature", (
        "hippopede", "s^2", "spherical deviation", "gauss-flux", "figure-8", "al-tusi",
        "al_tusi",
    )),
    ("cs08_compute_leakage", (
        "cs-08", "cs08", "equal wall-clock", "equal-wall-clock", "equal budget",
        "equal-budget", "matched-scale", "iteration budget", "compute-scaling",
        "compute leakage", "leak-free", "10-fold cv",
    )),
    ("cs09_attractor_collapse", (
        "cs-09", "cs09", "attractor collapse", "mode collapse", "tangent collapse",
        "avalanche discontinuity",
    )),
    ("uncontrolled_laptop_energy", (
        "uncontrolled laptop", "mj/tok", "laptop energy", "owner energy policy",
        "mobile gpu power",
    )),
)

CANONICAL_OPERATOR_TAGS: frozenset[str] = frozenset(name for name, _ in OPERATOR_RULES)
CANONICAL_OBSTRUCTION_TAGS: frozenset[str] = frozenset(name for name, _ in OBSTRUCTION_RULES)
_OP_INDEX: dict[str, int] = {name: i for i, (name, _) in enumerate(OPERATOR_RULES)}
_OBS_INDEX: dict[str, int] = {name: i for i, (name, _) in enumerate(OBSTRUCTION_RULES)}

# Discipline-to-exact-context enrichment for directory-metadata-only historical treatise index.
_HERITAGE_DISCIPLINE_CONTEXT: dict[str, str] = {
    "01_medicine": "arabic islamic heritage medicine tibb pulmonary physiology",
    "02_astronomy": "arabic islamic heritage astronomy astrometry celestial zij orbit geodesy geometry spherical",
    "03_mathematics": "arabic islamic heritage mathematics algebra geometry arithmetic iterative contraction cubic quadratic chord pure-q divisor lattice",
    "04_optics_mechanics_chemistry": "arabic islamic heritage optics reflection hyperbola rainbow caustic hydrostatic mechanics chemistry alloy geometry",
    "04_physics_optics": "arabic islamic heritage physics optics reflection caustic mechanics geometry",
    "05_natural_history": "arabic islamic heritage natural history taxonomy biology botanical",
    "06_encyclopedias_institutions": "arabic islamic heritage bayt al-hikma encyclopedia classification science",
}


class EpistemicIndexError(ValueError):
    """Fail-closed structured error for the Epistemic Web Indexer."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise EpistemicIndexError(code, message)


def scrub_host_paths(text: str) -> str:
    """Remove any accidental host filesystem prefix before storing summaries."""
    return _HOST_PATH_SCRUB_RE.sub("<local-path>", text)


def scrub_host_paths_in_value(value: Any) -> Any:
    """Recursively scrub strings in JSON-like metadata without changing its shape."""
    if isinstance(value, str):
        return scrub_host_paths(value)
    if isinstance(value, list):
        return [scrub_host_paths_in_value(item) for item in value]
    if isinstance(value, dict):
        return {str(key): scrub_host_paths_in_value(item) for key, item in value.items()}
    return value


def sanitize_portal_text(text: str) -> str:
    """Sanitize full portal body text: scrub host paths and drop private/WC/Meta/chabi/secret lines."""
    scrubbed = scrub_host_paths(text)
    clean_lines: list[str] = []
    for raw_line in scrubbed.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if _PRIVATE_PORTAL_LINE_RE.search(line) or _SECRET_RE.search(line):
            continue
        clean_lines.append(line)
    return "\n".join(clean_lines)


def _sanitize_portal_heading(heading: str) -> str:
    """Sanitize a portal heading while keeping it non-empty and privacy-safe."""
    cleaned = scrub_host_paths(heading.strip())
    cleaned = _PRIVATE_PORTAL_LINE_RE.sub("<redacted>", cleaned)
    cleaned = _SECRET_RE.sub("<redacted>", cleaned)
    return cleaned.strip()


def validate_privacy_guard(node_id: str, org: str, text_fields: Sequence[str]) -> None:
    """Hard fail-closed privacy guard rejecting private orgs, private paths, and secrets."""
    require_ok(isinstance(node_id, str) and len(node_id) > 0, "EMPTY_NODE_ID", "node_id must be non-empty str")
    require_ok(isinstance(org, str) and len(org) > 0, "EMPTY_ORG", "org must be non-empty str")
    require_ok(org.lower() not in FORBIDDEN_PRIVATE_ORGS, "PRIVACY_VIOLATION", f"private org forbidden: {org!r}")
    require_ok(org in ALLOWED_ALL_ORGS, "PRIVACY_VIOLATION", f"org not in public allowlist: {org!r}")
    low_id = node_id.lower()
    require_ok(
        not any(repo in low_id for repo in FORBIDDEN_REPO_NAMES),
        "PRIVACY_VIOLATION",
        f"private repository forbidden: {node_id!r}",
    )
    all_texts = (node_id, org, *[str(x) for x in text_fields])
    require_ok(
        not any(_HOST_PATH_LEAK_RE.search(txt) or _PRIVATE_PUBLISH_RE.search(txt) for txt in all_texts),
        "PRIVACY_VIOLATION",
        f"forbidden host/private path in node {node_id!r}",
    )
    require_ok(
        not any(_SECRET_RE.search(txt) for txt in all_texts),
        "PRIVACY_VIOLATION",
        f"secret token pattern detected in node {node_id!r}",
    )


def extract_fingerprints(text: str) -> tuple[list[str], list[str]]:
    """Deterministically extract canonical Law-5 operator_tags and obstruction_tags."""
    norm = "".join(ch for ch in unicodedata.normalize("NFKD", text) if not unicodedata.combining(ch))
    low = norm.lower()
    ops = [name for name, patterns in OPERATOR_RULES if any(p in low for p in patterns)]
    obs = [name for name, patterns in OBSTRUCTION_RULES if any(p in low for p in patterns)]
    return ops, obs


def parse_rational_str(raw: Any) -> Fraction:
    """Strictly parse canonical 'num/den' rational string with positive denominator."""
    require_ok(isinstance(raw, str) and bool(_RATIONAL_RE.fullmatch(raw)), "INVALID_RATIONAL", f"bad rational: {raw!r}")
    num_s, den_s = raw.split("/")
    den = int(den_s)
    require_ok(den > 0, "ZERO_DENOMINATOR", f"denominator must be > 0 in {raw!r}")
    return Fraction(int(num_s), den)


def format_rational(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def is_historical_node(node: dict[str, Any]) -> bool:
    kind = node.get("kind", "")
    org = node.get("org", "")
    nid = str(node.get("id", "")).lower()
    return (
        kind == "historical_treatise"
        or org == "historical_corpus"
        or "bayt-al-hikma" in nid
        or "heritage" in nid
        or "transhistorical" in nid
        or "al-kashi" in nid
        or "arabic" in nid
    )


def compute_exact_bridge_score(
    ops_a: frozenset[str],
    obs_a: frozenset[str],
    ops_b: frozenset[str],
    obs_b: frozenset[str],
) -> Fraction:
    """Exact pure-Fraction overlap score (zero floats).

    Combines weighted Jaccard precision (3/5 operators + 2/5 obstructions) with
    exact shared multiplicity bonus (s_op + 2*s_obs)/24 so rich multi-operator
    hubs are not penalized relative to single-tag stubs.
    """
    require_ok(
        isinstance(ops_a, frozenset) and isinstance(obs_a, frozenset),
        "INVALID_TAG_SET",
        "left tag sets must be frozenset",
    )
    require_ok(
        isinstance(ops_b, frozenset) and isinstance(obs_b, frozenset),
        "INVALID_TAG_SET",
        "right tag sets must be frozenset",
    )
    s_op = len(ops_a & ops_b)
    s_obs = len(obs_a & obs_b)
    if s_op == 0 and s_obs == 0:
        return Fraction(0, 1)
    u_op = len(ops_a | ops_b)
    u_obs = len(obs_a | obs_b)
    j_op = Fraction(s_op, u_op) if u_op > 0 else Fraction(0, 1)
    j_obs = Fraction(s_obs, u_obs) if u_obs > 0 else Fraction(0, 1)
    return Fraction(3, 5) * j_op + Fraction(2, 5) * j_obs + Fraction(s_op + 2 * s_obs, 24)


def classify_bridge(
    node_a: dict[str, Any],
    node_b: dict[str, Any],
    shared_ops: Sequence[str],
    shared_obs: Sequence[str],
) -> str:
    if is_historical_node(node_a) or is_historical_node(node_b):
        return "HISTORICAL_INTERPOSITION"
    if node_a.get("kind") == "open_pr" or node_b.get("kind") == "open_pr":
        return "OPEN_PR_BRIDGE"
    if len(shared_obs) > 0 and len(shared_obs) >= len(shared_ops):
        return "SHARED_OBSTRUCTION"
    return "CROSS_ORG_EXACT_OP"


def validate_node(node: Any) -> None:
    require_ok(isinstance(node, dict), "INVALID_NODE_TYPE", "node must be dict")
    require_ok(node.get("kind") in VALID_KINDS, "INVALID_NODE_KIND", f"unknown kind {node.get('kind')!r}")
    title = node.get("title")
    require_ok(isinstance(title, str) and len(title) > 0, "EMPTY_NODE_TITLE", "title must be non-empty str")
    summary = node.get("summary", "")
    require_ok(isinstance(summary, str), "INVALID_NODE_SUMMARY", "summary must be str")
    ops = node.get("operator_tags")
    obs = node.get("obstruction_tags")
    require_ok(
        isinstance(ops, list) and all(isinstance(t, str) and t in CANONICAL_OPERATOR_TAGS for t in ops),
        "INVALID_OPERATOR_TAG",
        f"invalid operator_tags on {node.get('id')!r}",
    )
    require_ok(
        isinstance(obs, list) and all(isinstance(t, str) and t in CANONICAL_OBSTRUCTION_TAGS for t in obs),
        "INVALID_OBSTRUCTION_TAG",
        f"invalid obstruction_tags on {node.get('id')!r}",
    )
    meta_text = json.dumps(node.get("meta", {}), sort_keys=True, ensure_ascii=False)
    validate_privacy_guard(
        str(node.get("id", "")),
        str(node.get("org", "")),
        (title, summary, str(node.get("url", "")), meta_text),
    )


def compute_index_sha256(doc: dict[str, Any]) -> str:
    body = {k: v for k, v in doc.items() if k != "index_sha256"}
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(canonical).hexdigest()


def build_web_index(
    raw_nodes: Sequence[dict[str, Any]],
    *,
    built_utc: str | None = None,
) -> dict[str, Any]:
    """Validate all nodes, compute exact pure-Fraction bidirectional web hits, and seal SHA-256."""
    require_ok(len(raw_nodes) > 0, "EMPTY_INPUT_NODES", "at least one node is required")
    seen_ids: set[str] = set()
    nodes: list[dict[str, Any]] = []
    for raw in raw_nodes:
        validate_node(raw)
        nid = str(raw["id"])
        require_ok(nid not in seen_ids, "DUPLICATE_NODE_ID", f"duplicate node id {nid!r}")
        seen_ids.add(nid)
        node = {
            "id": nid,
            "kind": raw["kind"],
            "org": raw["org"],
            "title": raw["title"],
            "summary": raw.get("summary", ""),
            "url": raw.get("url", ""),
            "operator_tags": sorted(set(raw["operator_tags"])),
            "obstruction_tags": sorted(set(raw["obstruction_tags"])),
        }
        if "meta" in raw and isinstance(raw["meta"], dict):
            node["meta"] = scrub_host_paths_in_value(raw["meta"])
        nodes.append(node)

    nodes.sort(key=lambda n: n["id"])
    n_count = len(nodes)

    op_masks = [sum(1 << _OP_INDEX[t] for t in n["operator_tags"]) for n in nodes]
    obs_masks = [sum(1 << _OBS_INDEX[t] for t in n["obstruction_tags"]) for n in nodes]
    op_sets = [frozenset(n["operator_tags"]) for n in nodes]
    obs_sets = [frozenset(n["obstruction_tags"]) for n in nodes]
    hist_flags = [is_historical_node(n) for n in nodes]

    web_hits = [0] * n_count
    cross_org_hits = [0] * n_count
    hist_hits = [0] * n_count
    top_lists: list[list[tuple[Fraction, str, dict[str, Any]]]] = [[] for _ in range(n_count)]

    # Exact Fraction cache keyed by (s_op, u_op, s_obs, u_obs) for sub-second O(N^2) web build.
    score_cache: dict[tuple[int, int, int, int], Fraction] = {}
    op_lens = [len(s) for s in op_sets]
    obs_lens = [len(s) for s in obs_sets]

    total_cross_org_edges = 0
    total_historical_edges = 0
    org_pair_counts: dict[str, int] = {}

    for i in range(n_count):
        om_i = op_masks[i]
        xm_i = obs_masks[i]
        if (om_i | xm_i) == 0:
            continue
        org_i = nodes[i]["org"]
        kind_i = nodes[i]["kind"]
        ol_i = op_lens[i]
        xl_i = obs_lens[i]
        hf_i = hist_flags[i]
        for j in range(i + 1, n_count):
            org_j = nodes[j]["org"]
            kind_j = nodes[j]["kind"]
            if org_i == org_j and kind_i == kind_j:
                continue
            s_op = (om_i & op_masks[j]).bit_count()
            s_obs = (xm_i & obs_masks[j]).bit_count()
            if (s_op | s_obs) == 0:
                continue
            u_op = ol_i + op_lens[j] - s_op
            u_obs = xl_i + obs_lens[j] - s_obs
            ckey = (s_op, u_op, s_obs, u_obs)
            score = score_cache.get(ckey)
            if score is None:
                score = compute_exact_bridge_score(op_sets[i], obs_sets[i], op_sets[j], obs_sets[j])
                score_cache[ckey] = score

            web_hits[i] += 1
            web_hits[j] += 1
            diff_org = org_i != org_j
            if diff_org:
                cross_org_hits[i] += 1
                cross_org_hits[j] += 1
                total_cross_org_edges += 1
                pair_key = " <-> ".join(sorted((org_i, org_j)))
                org_pair_counts[pair_key] = org_pair_counts.get(pair_key, 0) + 1
            if hist_flags[j]:
                hist_hits[i] += 1
            if hf_i:
                hist_hits[j] += 1
            if hf_i or hist_flags[j]:
                total_historical_edges += 1

            # Maintain bounded top-6 per endpoint cheaply.
            score_s = format_rational(score)
            for src, dst in ((i, j), (j, i)):
                bucket = top_lists[src]
                if len(bucket) < TOP_CONNECTIONS_LIMIT or score > bucket[-1][0] or (
                    score == bucket[-1][0] and nodes[dst]["id"] < bucket[-1][1]
                ):
                    shared_ops = sorted(op_sets[src] & op_sets[dst])
                    shared_obs = sorted(obs_sets[src] & obs_sets[dst])
                    bclass = classify_bridge(nodes[src], nodes[dst], shared_ops, shared_obs)
                    conn = {
                        "target_id": nodes[dst]["id"],
                        "target_kind": nodes[dst]["kind"],
                        "target_org": nodes[dst]["org"],
                        "score_q": score_s,
                        "shared_operators": shared_ops,
                        "shared_obstructions": shared_obs,
                        "bridge_class": bclass,
                    }
                    bucket.append((score, nodes[dst]["id"], conn))
                    bucket.sort(key=lambda item: (-item[0], item[1]))
                    if len(bucket) > TOP_CONNECTIONS_LIMIT:
                        del bucket[TOP_CONNECTIONS_LIMIT:]

    kind_counts: dict[str, int] = {}
    org_counts: dict[str, int] = {}
    for idx, node in enumerate(nodes):
        node["web_hit_count"] = web_hits[idx]
        node["cross_org_hit_count"] = cross_org_hits[idx]
        node["historical_hit_count"] = hist_hits[idx]
        node["top_connections"] = [item[2] for item in top_lists[idx]]
        kind_counts[node["kind"]] = kind_counts.get(node["kind"], 0) + 1
        org_counts[node["org"]] = org_counts.get(node["org"], 0) + 1

    doc: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "built_utc": built_utc or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "public_orgs": list(ALLOWED_PUBLIC_ORGS),
        "operator_taxonomy_count": len(OPERATOR_RULES),
        "obstruction_taxonomy_count": len(OBSTRUCTION_RULES),
        "node_count": n_count,
        "kind_counts": dict(sorted(kind_counts.items())),
        "org_counts": dict(sorted(org_counts.items())),
        "total_cross_org_edges": total_cross_org_edges,
        "total_historical_edges": total_historical_edges,
        "cross_org_bridge_matrix": dict(sorted(org_pair_counts.items())),
        "nodes": nodes,
    }
    doc["index_sha256"] = compute_index_sha256(doc)
    return doc


def verify_index_dict(doc: Any) -> dict[str, Any]:
    """Fail-closed R1-R5 verifier checking schema, SHA-256, privacy, and exact Fraction scores."""
    require_ok(isinstance(doc, dict), "INVALID_INDEX_TYPE", "index payload must be dict")
    require_ok(
        doc.get("schema_version") == SCHEMA_VERSION,
        "INVALID_SCHEMA_VERSION",
        f"expected schema_version {SCHEMA_VERSION!r}, got {doc.get('schema_version')!r}",
    )
    sha = doc.get("index_sha256")
    require_ok(isinstance(sha, str) and len(sha) == 64, "INVALID_SHA256_FORMAT", "index_sha256 must be 64-hex str")
    recomputed_sha = compute_index_sha256(doc)
    require_ok(recomputed_sha == sha, "SHA256_MISMATCH", f"expected {sha}, recomputed {recomputed_sha}")

    nodes = doc.get("nodes")
    require_ok(isinstance(nodes, list) and len(nodes) > 0, "EMPTY_INDEX", "index nodes list must be non-empty")
    require_ok(doc.get("node_count") == len(nodes), "NODE_COUNT_MISMATCH", "node_count != len(nodes)")

    node_by_id: dict[str, dict[str, Any]] = {}
    for node in nodes:
        validate_node(node)
        nid = node["id"]
        require_ok(nid not in node_by_id, "DUPLICATE_NODE_ID", f"duplicate id {nid!r}")
        node_by_id[nid] = node

    total_conns = 0
    for node in nodes:
        wh = node.get("web_hit_count")
        coh = node.get("cross_org_hit_count")
        hh = node.get("historical_hit_count")
        require_ok(type(wh) is int and wh >= 0, "INVALID_HIT_COUNT", f"bad web_hit_count on {node['id']}")
        require_ok(type(coh) is int and 0 <= coh <= wh, "INVALID_HIT_COUNT", f"bad cross_org_hit_count on {node['id']}")
        require_ok(type(hh) is int and 0 <= hh <= wh, "INVALID_HIT_COUNT", f"bad historical_hit_count on {node['id']}")

        conns = node.get("top_connections")
        require_ok(
            isinstance(conns, list) and len(conns) <= TOP_CONNECTIONS_LIMIT,
            "INVALID_TOP_CONNECTIONS",
            f"bad top_connections length on {node['id']}",
        )
        ops_a = frozenset(node["operator_tags"])
        obs_a = frozenset(node["obstruction_tags"])
        prev_key: tuple[Fraction, str] | None = None
        for conn in conns:
            require_ok(isinstance(conn, dict), "INVALID_CONNECTION", "connection must be dict")
            tid = conn.get("target_id")
            require_ok(isinstance(tid, str) and tid in node_by_id, "DANGLING_TARGET", f"unknown target_id {tid!r}")
            require_ok(tid != node["id"], "SELF_CONNECTION", f"self loop on {tid!r}")
            require_ok(
                conn.get("bridge_class") in VALID_BRIDGE_CLASSES,
                "INVALID_BRIDGE_CLASS",
                f"bad bridge_class {conn.get('bridge_class')!r}",
            )
            score_q = parse_rational_str(conn.get("score_q"))
            tgt = node_by_id[tid]
            expected_score = compute_exact_bridge_score(
                ops_a, obs_a, frozenset(tgt["operator_tags"]), frozenset(tgt["obstruction_tags"])
            )
            require_ok(score_q > 0 and score_q == expected_score, "SCORE_MISMATCH", f"score mismatch {node['id']}->{tid}")
            cur_key = (score_q, tid)
            if prev_key is not None:
                require_ok(
                    cur_key[0] < prev_key[0] or (cur_key[0] == prev_key[0] and cur_key[1] > prev_key[1]),
                    "UNSORTED_CONNECTIONS",
                    f"top_connections unsorted on {node['id']}",
                )
            prev_key = cur_key
            total_conns += 1

    return {
        "verified": True,
        "schema_version": SCHEMA_VERSION,
        "index_sha256": sha,
        "node_count": len(nodes),
        "connections_verified": total_conns,
        "total_cross_org_edges": doc.get("total_cross_org_edges", 0),
        "total_historical_edges": doc.get("total_historical_edges", 0),
    }


def interpose_against_index(
    doc: dict[str, Any],
    *,
    title: str,
    text: str,
    top_k: int = 8,
) -> dict[str, Any]:
    """Score an incoming portal/text against the full epistemic web (SOP-16) using pure Fraction math."""
    require_ok(isinstance(title, str) and len(title.strip()) > 0, "EMPTY_INTERPOSE_TITLE", "title must be non-empty")
    require_ok(isinstance(text, str) and len(text.strip()) > 0, "EMPTY_INTERPOSE_TEXT", "text must be non-empty")
    require_ok(type(top_k) is int and top_k >= 1, "INVALID_TOP_K", "top_k must be int >= 1")

    combined = f"{title}\n{text}"
    q_ops_list, q_obs_list = extract_fingerprints(combined)
    q_ops = frozenset(q_ops_list)
    q_obs = frozenset(q_obs_list)

    buckets: dict[str, list[tuple[Fraction, str, dict[str, Any]]]] = {
        "historical_corpus_hits": [],
        "cross_org_repo_hits": [],
        "open_pr_hits": [],
        "expedition_track_hits": [],
        "frontier_portal_hits": [],
        "hf_release_hits": [],
        "theorem_lean_hits": [],
    }
    obstruction_warnings: list[tuple[Fraction, str, dict[str, Any]]] = []

    for node in doc.get("nodes", ()):
        n_ops = frozenset(node["operator_tags"])
        n_obs = frozenset(node["obstruction_tags"])
        score = compute_exact_bridge_score(q_ops, q_obs, n_ops, n_obs)
        if score <= 0:
            continue
        shared_ops = sorted(q_ops & n_ops)
        shared_obs = sorted(q_obs & n_obs)
        hit = {
            "id": node["id"],
            "kind": node["kind"],
            "org": node["org"],
            "title": node["title"],
            "score_q": format_rational(score),
            "shared_operators": shared_ops,
            "shared_obstructions": shared_obs,
            "web_hit_count": node.get("web_hit_count", 0),
        }
        kind = node["kind"]
        if is_historical_node(node):
            buckets["historical_corpus_hits"].append((score, node["id"], hit))
        if kind == "public_repo":
            buckets["cross_org_repo_hits"].append((score, node["id"], hit))
        elif kind == "open_pr":
            buckets["open_pr_hits"].append((score, node["id"], hit))
        elif kind == "expedition_track":
            buckets["expedition_track_hits"].append((score, node["id"], hit))
        elif kind == "frontier_portal":
            buckets["frontier_portal_hits"].append((score, node["id"], hit))
        elif kind == "hf_release":
            buckets["hf_release_hits"].append((score, node["id"], hit))
        elif kind == "theorem_lean":
            buckets["theorem_lean_hits"].append((score, node["id"], hit))

        if shared_obs:
            obstruction_warnings.append((
                score,
                node["id"],
                {
                    "id": node["id"],
                    "kind": kind,
                    "org": node["org"],
                    "score_q": format_rational(score),
                    "shared_obstructions": shared_obs,
                },
            ))

    ranked: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "query_title": scrub_host_paths(title.strip()),
        "extracted_operators": q_ops_list,
        "extracted_obstructions": q_obs_list,
    }
    for bname, items in buckets.items():
        items.sort(key=lambda x: (-x[0], x[1]))
        ranked[bname] = [x[2] for x in items[:top_k]]
    obstruction_warnings.sort(key=lambda x: (-x[0], x[1]))
    ranked["obstruction_warnings"] = [x[2] for x in obstruction_warnings[:top_k]]
    return ranked


def query_index(doc: dict[str, Any], term: str, *, top_k: int = 20) -> dict[str, Any]:
    """Query indexed nodes by exact operator/obstruction tag or case-insensitive substring."""
    require_ok(isinstance(term, str) and len(term.strip()) > 0, "EMPTY_QUERY", "query term must be non-empty")
    require_ok(type(top_k) is int and top_k >= 1, "INVALID_TOP_K", "top_k must be int >= 1")
    low = term.strip().lower()
    matches: list[dict[str, Any]] = []
    for node in doc.get("nodes", ()):
        if (
            low in node["operator_tags"]
            or low in node["obstruction_tags"]
            or low in node["id"].lower()
            or low in node["title"].lower()
            or low in node.get("summary", "").lower()
        ):
            matches.append({
                "id": node["id"],
                "kind": node["kind"],
                "org": node["org"],
                "title": node["title"],
                "web_hit_count": node.get("web_hit_count", 0),
                "cross_org_hit_count": node.get("cross_org_hit_count", 0),
                "historical_hit_count": node.get("historical_hit_count", 0),
                "operator_tags": node["operator_tags"],
                "obstruction_tags": node["obstruction_tags"],
            })
    matches.sort(key=lambda m: (-m["web_hit_count"], m["id"]))
    return {
        "schema_version": SCHEMA_VERSION,
        "query": term.strip(),
        "total_matches": len(matches),
        "matches": matches[:top_k],
    }


def build_hyperspheric_summary(doc: dict[str, Any]) -> dict[str, Any]:
    """Compute the Hyperspheric Cross-Org Holonomy Summary for Continual Fold Pass 54+."""
    nodes = doc.get("nodes", ())
    top_hubs = sorted(nodes, key=lambda n: (-n.get("web_hit_count", 0), n["id"]))[:10]
    top_public_hubs = sorted(
        (n for n in nodes if n["kind"] == "public_repo"),
        key=lambda n: (-n.get("cross_org_hit_count", 0), -n.get("web_hit_count", 0), n["id"]),
    )[:10]

    cross_bridges: list[tuple[Fraction, str, dict[str, Any]]] = []
    hist_bridges: list[tuple[Fraction, str, dict[str, Any]]] = []
    seen_pairs: set[tuple[str, str]] = set()
    for node in nodes:
        for conn in node.get("top_connections", ()):
            pair = (min(node["id"], conn["target_id"]), max(node["id"], conn["target_id"]))
            if pair in seen_pairs:
                continue
            seen_pairs.add(pair)
            sc = parse_rational_str(conn["score_q"])
            entry = {
                "source_id": node["id"],
                "source_org": node["org"],
                "target_id": conn["target_id"],
                "target_org": conn["target_org"],
                "score_q": conn["score_q"],
                "bridge_class": conn["bridge_class"],
                "shared_operators": conn["shared_operators"],
                "shared_obstructions": conn["shared_obstructions"],
            }
            if conn["bridge_class"] == "HISTORICAL_INTERPOSITION":
                hist_bridges.append((sc, f"{pair[0]}|{pair[1]}", entry))
            elif node["org"] != conn["target_org"]:
                cross_bridges.append((sc, f"{pair[0]}|{pair[1]}", entry))

    cross_bridges.sort(key=lambda x: (-x[0], x[1]))
    hist_bridges.sort(key=lambda x: (-x[0], x[1]))
    return {
        "schema_version": SCHEMA_VERSION,
        "index_sha256": doc["index_sha256"],
        "node_count": doc["node_count"],
        "kind_counts": doc["kind_counts"],
        "org_counts": doc["org_counts"],
        "total_cross_org_edges": doc["total_cross_org_edges"],
        "total_historical_edges": doc["total_historical_edges"],
        "top_10_epistemic_hubs": [
            {
                "id": n["id"],
                "kind": n["kind"],
                "org": n["org"],
                "web_hit_count": n["web_hit_count"],
                "cross_org_hit_count": n["cross_org_hit_count"],
                "historical_hit_count": n["historical_hit_count"],
            }
            for n in top_hubs
        ],
        "top_10_public_repo_hubs": [
            {
                "id": n["id"],
                "org": n["org"],
                "cross_org_hit_count": n["cross_org_hit_count"],
                "web_hit_count": n["web_hit_count"],
                "historical_hit_count": n["historical_hit_count"],
            }
            for n in top_public_hubs
        ],
        "top_cross_org_bridges": [x[2] for x in cross_bridges[:12]],
        "top_historical_interpositions": [x[2] for x in hist_bridges[:12]],
    }


def render_index_markdown(doc: dict[str, Any]) -> str:
    """Render concise human-readable cartography/EPISTEMIC_WEB_INDEX.md (zero host paths)."""
    summary = build_hyperspheric_summary(doc)
    lines: list[str] = [
        "# Aletheia Hyperspheric Epistemic Web Index (`S^3` Cross-Org & Historical Interposition)",
        "",
        f"- **Schema Version:** `{doc['schema_version']}`",
        f"- **Canonical Index SHA-256:** `{doc['index_sha256']}`",
        f"- **Built (UTC):** `{doc['built_utc']}`",
        f"- **Total Indexed Public Nodes:** `{doc['node_count']}` (`{doc['operator_taxonomy_count']}` Law-5 operators, `{doc['obstruction_taxonomy_count']}` obstructions)",
        f"- **Total Cross-Org Bridges:** `{doc['total_cross_org_edges']}` | **Total Historical Interpositions (`SOP-16`):** `{doc['total_historical_edges']}`",
        "",
        "## Node Breakdown by Kind & Organization",
        "",
        "| Kind | Count |",
        "|---|---:|",
    ]
    for kind, cnt in sorted(doc["kind_counts"].items()):
        lines.append(f"| `{kind}` | `{cnt}` |")

    lines.extend(["", "| Organization / Provenance | Count |", "|---|---:|"])
    for org, cnt in sorted(doc["org_counts"].items()):
        lines.append(f"| `{org}` | `{cnt}` |")

    lines.extend([
        "",
        "## Cross-Org Bridge Matrix (Exact Non-Zero Rational Overlap Pairs)",
        "",
        "| Org / Provenance Pair | Exact Bridge Count |",
        "|---|---:|",
    ])
    for pair, cnt in sorted(doc["cross_org_bridge_matrix"].items(), key=lambda kv: (-kv[1], kv[0]))[:20]:
        lines.append(f"| `{pair}` | `{cnt}` |")

    lines.extend([
        "",
        "## Top 10 Public Repo Epistemic Hubs Across All 5 Orgs",
        "",
        "| Repo | Org | Cross-Org Hits | Total Web Hits | Historical Hits |",
        "|---|---|---:|---:|---:|",
    ])
    for hub in summary["top_10_public_repo_hubs"]:
        lines.append(
            f"| `{hub['id']}` | `{hub['org']}` | `{hub['cross_org_hit_count']}` | "
            f"`{hub['web_hit_count']}` | `{hub['historical_hit_count']}` |"
        )

    lines.extend([
        "",
        "## Top 10 Overall Epistemic Hubs",
        "",
        "| Node ID | Kind | Org | Total Web Hits | Cross-Org Hits | Historical Hits |",
        "|---|---|---|---:|---:|---:|",
    ])
    for hub in summary["top_10_epistemic_hubs"]:
        lines.append(
            f"| `{hub['id']}` | `{hub['kind']}` | `{hub['org']}` | "
            f"`{hub['web_hit_count']}` | `{hub['cross_org_hit_count']}` | `{hub['historical_hit_count']}` |"
        )

    lines.extend([
        "",
        "## Top Cross-Org Exact-Operator Bridges",
        "",
        "| Source | Target | Exact `Q` Score | Class | Shared Operators / Obstructions |",
        "|---|---|---|---|---|",
    ])
    for br in summary["top_cross_org_bridges"]:
        tags = ", ".join(br["shared_operators"][:4] + br["shared_obstructions"][:2])
        lines.append(
            f"| `{br['source_id']}` | `{br['target_id']}` | `{br['score_q']}` | `{br['bridge_class']}` | `{tags}` |"
        )

    lines.extend([
        "",
        "## Top Historical-Corpus Interpositions (`SOP-16`)",
        "",
        "Exact-`Q` operator overlap: $S_{\\mathbb{Q}}(A,B) = \\frac{3}{5}J(\\mathcal{O}_A,\\mathcal{O}_B) + \\frac{2}{5}J(\\mathcal{B}_A,\\mathcal{B}_B) + \\frac{s_{\\mathrm{op}} + 2s_{\\mathrm{obs}}}{24} \\in \\mathbb{Q}$ (`0` float heuristics).",
        "",
        "| Source | Target | Exact `Q` Score | Shared Operators / Obstructions |",
        "|---|---|---|---|",
    ])
    for br in summary["top_historical_interpositions"]:
        tags = ", ".join(br["shared_operators"][:4] + br["shared_obstructions"][:2])
        lines.append(f"| `{br['source_id']}` | `{br['target_id']}` | `{br['score_q']}` | `{tags}` |")

    return "\n".join(lines) + "\n"


def _read_text_bounded(path: Path, max_bytes: int = 4096) -> str:
    try:
        with path.open("rb") as fh:
            return fh.read(max_bytes).decode("utf-8", errors="replace")
    except OSError:
        return ""


def _local_public_readme_enrichment(expedition_root: Path) -> dict[str, str]:
    """Read public README prefixes from local public publish mirrors (strictly excluding private repos)."""
    pub_dir = expedition_root / "publish"
    out: dict[str, str] = {}
    if not pub_dir.is_dir():
        return out
    for child in sorted(pub_dir.iterdir()):
        if not child.is_dir():
            continue
        name = child.name.lower()
        if any(f in name for f in FORBIDDEN_REPO_NAMES) or any(tok in name for tok in _PRIVATE_DIR_TOKENS):
            continue
        readme = child / "README.md"
        if not readme.is_file():
            continue
        snippet = scrub_host_paths(_read_text_bounded(readme, 18000))
        if not snippet:
            continue
        # Map exact dir name and base repo prefix (e.g., bayt-al-hikma-heritage-capture -> bayt-al-hikma).
        keys = [name]
        for base in (
            "bayt-al-hikma", "fractals", "holosphere", "aletheia", "silikernels",
            "silisense", "weft", "siliquant", "incentre-lattices", "optifab",
            "point-charges", "math0", "gfq-codes", "formal-claims-audit",
            "cave-expedition", "mcproof", "cfrp-strengthening",
        ):
            if name == base or name.startswith(base + "-"):
                keys.append(base)
        for k in keys:
            prev = out.get(k, "")
            if len(prev) < 24000:
                out[k] = (prev + "\n" + snippet).strip()
    return out


def _ingest_public_repos(expedition_root: Path) -> tuple[list[dict[str, Any]], set[str]]:
    notes_dir = expedition_root / "notes" / "epistemic_web_index_2026_11_26"
    enrich = _local_public_readme_enrichment(expedition_root)
    nodes: list[dict[str, Any]] = []
    public_full_names: set[str] = set()

    for jsonl_path in sorted(notes_dir.glob("org_*_public.jsonl")):
        for line in _read_text_bounded(jsonl_path, 262144).splitlines():
            s = line.strip()
            if not s:
                continue
            row = json.loads(s)
            full_name = str(row["full_name"])
            org = str(row["org"])
            repo_name = str(row["name"])
            desc = scrub_host_paths(str(row.get("description") or ""))
            extra = enrich.get(repo_name.lower(), "")
            corpus_text = f"{full_name} {repo_name} {desc}\n{extra}"
            ops, obs = extract_fingerprints(corpus_text)
            public_full_names.add(full_name)
            nodes.append({
                "id": f"repo:{full_name}",
                "kind": "public_repo",
                "org": org,
                "title": full_name,
                "summary": (desc or f"Public repository {full_name}")[:240],
                "url": f"https://github.com/{full_name}",
                "operator_tags": ops,
                "obstruction_tags": obs,
                "meta": {
                    "license": str(row.get("license") or ""),
                    "open_issues": int(row.get("open_issues") or 0),
                    "stars": int(row.get("stars") or 0),
                    "updated_at": str(row.get("updated_at") or ""),
                },
            })
    return nodes, public_full_names


def _fetch_one_repo_prs(full_name: str) -> list[dict[str, Any]]:
    try:
        proc = subprocess.run(
            ["gh", "api", f"repos/{full_name}/pulls?state=open&per_page=15"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            return []
        data = json.loads(proc.stdout)
        return data if isinstance(data, list) else []
    except (OSError, subprocess.TimeoutExpired, ValueError):
        return []


def _ingest_open_prs(
    public_full_names: set[str],
    *,
    fetch_live: bool,
    prs_json_path: Path | None = None,
) -> list[dict[str, Any]]:
    pr_rows: list[tuple[str, dict[str, Any]]] = []
    if prs_json_path is not None and prs_json_path.is_file():
        loaded = json.loads(prs_json_path.read_text(encoding="utf-8"))
        for item in loaded if isinstance(loaded, list) else []:
            fn = str(item.get("repo", ""))
            if fn in public_full_names:
                pr_rows.append((fn, item))
    elif fetch_live and shutil.which("gh") is not None:
        targets = [r for r in DEFAULT_ACTIVE_PR_REPOS if r in public_full_names]
        with ThreadPoolExecutor(max_workers=8) as pool:
            futs = {pool.submit(_fetch_one_repo_prs, fn): fn for fn in targets}
            for fut in as_completed(futs):
                fn = futs[fut]
                for pr in fut.result():
                    pr_rows.append((fn, pr))

    nodes: list[dict[str, Any]] = []
    seen_pr_ids: set[str] = set()
    for fn, pr in sorted(pr_rows, key=lambda x: (x[0], int(x[1].get("number") or 0))):
        num = int(pr.get("number") or 0)
        if num <= 0:
            continue
        pid = f"pr:{fn}#{num}"
        if pid in seen_pr_ids:
            continue
        seen_pr_ids.add(pid)
        org = fn.split("/", 1)[0]
        title = scrub_host_paths(str(pr.get("title") or f"PR #{num}"))
        branch = scrub_host_paths(str((pr.get("head") or {}).get("ref") or pr.get("branch") or ""))
        body = scrub_host_paths(str(pr.get("body") or ""))[:6000]
        ops, obs = extract_fingerprints(f"{fn} #{num} {branch} {title}\n{body}")
        nodes.append({
            "id": pid,
            "kind": "open_pr",
            "org": org,
            "title": f"{fn}#{num}: {title}"[:180],
            "summary": f"[{branch}] {title}"[:240],
            "url": f"https://github.com/{fn}/pull/{num}",
            "operator_tags": ops,
            "obstruction_tags": obs,
            "meta": {"repo": fn, "number": num, "branch": branch},
        })
    return nodes


def _ingest_expedition_tracks(expedition_root: Path) -> list[dict[str, Any]]:
    nodes: list[dict[str, Any]] = []
    for child in sorted(expedition_root.glob("track-s*")):
        if not child.is_dir():
            continue
        tname = child.name
        low_tname = tname.lower()
        if any(tok in low_tname for tok in _PRIVATE_DIR_TOKENS):
            continue
        report_files = sorted(child.glob("REPORT*.md"))
        text_sample = ""
        if report_files:
            text_sample = _read_text_bounded(report_files[0], 12000)
        else:
            code_files = sorted(list(child.glob("*.py")) + list(child.glob("*.lean")) + list(child.glob("*.md")))
            if code_files:
                text_sample = _read_text_bounded(code_files[0], 6000)
        clean_sample = scrub_host_paths(text_sample)
        first_heading = ""
        for ln in clean_sample.splitlines():
            st = ln.strip().lstrip("#").strip()
            if len(st) >= 8 and not st.startswith('"""') and not st.startswith("#!"):
                first_heading = st[:160]
                break
        title = first_heading or tname
        ops, obs = extract_fingerprints(f"{tname} {title}\n{clean_sample}")
        nodes.append({
            "id": f"track:{tname}",
            "kind": "expedition_track",
            "org": "expedition",
            "title": title,
            "summary": f"{tname}: {title}"[:240],
            "url": "",
            "operator_tags": ops,
            "obstruction_tags": obs,
        })
    return nodes


def _recent_portal_token(label: str) -> str:
    ids = re.findall(r"LPI-\d+[A-Za-z]?|P-\d+[A-Za-z]?", label, re.IGNORECASE)
    if ids:
        return "-".join(ids)
    slug = re.sub(r"[^A-Za-z0-9._-]+", "-", label).strip("-").lower()
    return slug[:72] or "entry"


def _ingest_frontier_portals(expedition_root: Path) -> list[dict[str, Any]]:
    portal_file = expedition_root / "cartography" / "frontier_portals.md"
    if not portal_file.is_file():
        return []
    raw = _read_text_bounded(portal_file, PORTAL_FILE_MAX_BYTES)
    nodes: list[dict[str, Any]] = []
    sec_re = re.compile(r"^(#{2,3})\s+((?:Portal(?:s)?\s+\d+|P\d+)[^\n]*)$", re.MULTILINE)
    matches = list(sec_re.finditer(raw))
    seen_ids: set[str] = set()
    for idx, m in enumerate(matches):
        heading = _sanitize_portal_heading(m.group(2))
        body_start = m.end()
        body_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
        body = sanitize_portal_text(raw[body_start:body_end])
        summary_text = f"{heading}\n{body}".strip() if body else heading
        num_m = re.search(r"(?:Portal(?:s)?\s+|P)(\d+)", heading)
        pnum = int(num_m.group(1)) if num_m else (idx + 1)
        pid = f"portal:P{pnum:03d}"
        if pid in seen_ids:
            pid = f"portal:P{pnum:03d}_{idx}"
        seen_ids.add(pid)
        ops, obs = extract_fingerprints(summary_text)
        nodes.append({
            "id": pid,
            "kind": "frontier_portal",
            "org": "expedition",
            "title": heading[:180],
            "summary": summary_text,
            "url": "",
            "operator_tags": ops,
            "obstruction_tags": obs,
        })

    # Preserve every legacy node above, then add Dec 26+ sections and bullet entries
    # that do not use the legacy Portal/P<number> heading format.
    recent_re = re.compile(
        r"(?:\bLPI-\d+[A-Za-z]?\b|\bP-\d+[A-Za-z]?\b|\bPortal\s+Batch\b|\bNYE\b|"
        r"2026-12-(?:2[6-9]|3[01])|2027-01-01|\bDec(?:ember)?\s+(?:2[6-9]|3[01])\b)",
        re.IGNORECASE,
    )
    lines = raw.splitlines(keepends=True)
    headings: list[tuple[int, int, str, bool]] = []
    recent_bullets: list[tuple[int, int, str]] = []
    offset = 0
    for line in lines:
        stripped = line.strip()
        heading_m = re.match(r"^#{2,3}\s+(.+)$", stripped)
        if heading_m is not None:
            label = heading_m.group(1).strip()
            legacy = re.match(r"^(?:Portal(?:s)?\s+\d+|P\d+)\b", label) is not None
            headings.append((offset, offset + len(line), label, bool(recent_re.search(label)) and not legacy))
        bullet_m = re.match(r"^- \*\*`?(.+)$", stripped)
        if bullet_m is not None and recent_re.search(stripped):
            recent_bullets.append((offset, offset + len(line), bullet_m.group(1).strip()))
        offset += len(line)

    def _append_recent(label: str, body_raw: str, source_line: int) -> None:
        heading = _sanitize_portal_heading(re.sub(r"[`*_]+", "", label)).strip()
        if not heading:
            return
        body = sanitize_portal_text(body_raw)
        summary_text = f"{heading}\n{body}".strip() if body else heading
        base_id = f"portal:recent:{_recent_portal_token(label)}"
        pid = base_id
        suffix = 2
        while pid in seen_ids:
            pid = f"{base_id}_{suffix}"
            suffix += 1
        seen_ids.add(pid)
        ops, obs = extract_fingerprints(summary_text)
        nodes.append({
            "id": pid,
            "kind": "frontier_portal",
            "org": "expedition",
            "title": heading[:180],
            "summary": summary_text,
            "url": "",
            "operator_tags": ops,
            "obstruction_tags": obs,
            "meta": {"source": "cartography/frontier_portals.md", "source_line": source_line},
        })

    for idx, (start, end, label, is_recent) in enumerate(headings):
        if not is_recent:
            continue
        body_end = headings[idx + 1][0] if idx + 1 < len(headings) else len(raw)
        _append_recent(label, raw[end:body_end], raw.count("\n", 0, start) + 1)
    for idx, (start, end, label) in enumerate(recent_bullets):
        next_start = recent_bullets[idx + 1][0] if idx + 1 < len(recent_bullets) else len(raw)
        next_heading = next((h[0] for h in headings if h[0] > start), len(raw))
        body_end = min(next_start, next_heading)
        _append_recent(label, raw[end:body_end], raw.count("\n", 0, start) + 1)
    return nodes


def _leading_lpi_ids(label: str) -> list[str]:
    trimmed = label.lstrip("`*_ ")
    match = re.match(r"`?(LPI-\d+[A-Za-z]?(?:\s*/\s*`?LPI-\d+[A-Za-z]?`?)*)", trimmed)
    if match is None:
        return []
    ids = re.findall(r"LPI-\d+[A-Za-z]?", match.group(1))
    return [lpi_id for lpi_id in ids if int(re.match(r"LPI-(\d+)", lpi_id).group(1)) >= 350]


def _ingest_pi_idea_threads(expedition_root: Path) -> list[dict[str, Any]]:
    """Ingest LPI-350+ heading and bold-bullet threads, including lettered sub-refs."""
    ledger_path = expedition_root / "cartography" / "PI_IDEAS_LEDGER.md"
    if not ledger_path.is_file():
        return []
    raw = _read_text_bounded(ledger_path, PORTAL_FILE_MAX_BYTES)
    segments: dict[str, list[str]] = {}
    titles: dict[str, str] = {}
    current_ids: list[str] = []
    current_title = ""
    current_lines: list[str] = []

    def _flush() -> None:
        if not current_ids:
            return
        text = "\n".join([current_title, *current_lines]).strip()[:32000]
        clean = sanitize_portal_text(text)
        for lpi_id in current_ids:
            segments.setdefault(lpi_id, []).append(clean)
            titles.setdefault(lpi_id, _sanitize_portal_heading(re.sub(r"[`*_]+", "", current_title)))

    for line in raw.splitlines():
        stripped = line.strip()
        heading_m = re.match(r"^#{2,6}\s+(.+)$", stripped)
        bullet_m = re.match(r"^- \*\*`?(.+)$", stripped)
        label = heading_m.group(1) if heading_m is not None else (bullet_m.group(1) if bullet_m is not None else "")
        ids = _leading_lpi_ids(label) if label else []
        if ids:
            _flush()
            current_ids = ids
            current_title = label.strip()
            current_lines = []
        elif heading_m is not None:
            _flush()
            current_ids = []
            current_title = ""
            current_lines = []
        elif current_ids:
            current_lines.append(line)
    _flush()

    nodes: list[dict[str, Any]] = []
    for lpi_id in sorted(segments, key=lambda x: (int(re.match(r"LPI-(\d+)", x).group(1)), x)):
        title = titles.get(lpi_id) or lpi_id
        summary = "\n\n".join(part for part in segments[lpi_id] if part).strip()[:48000]
        ops, obs = extract_fingerprints(f"{title}\n{summary}")
        nodes.append({
            "id": f"lpi:{lpi_id}",
            "kind": "expedition_track",
            "org": "expedition",
            "title": title[:180],
            "summary": summary or title,
            "url": "",
            "operator_tags": ops,
            "obstruction_tags": obs,
            "meta": {"source": "cartography/PI_IDEAS_LEDGER.md", "lpi_id": lpi_id},
        })
    return nodes


_LEAN_SKIP_DIRS: frozenset[str] = frozenset((
    ".git", ".work", ".build", ".lean4-packages", ".lake", ".runs", "build", "node_modules",
    "clones", "raw", "raw_t0", "repos", "sources", "t0_sources", "extraction", "extracted",
    "unpack", "tmp", "temp", "archive", "archive_test", "research", "work", "dev", "old",
    "solved-conjectures", "sparse_repo", "repo_math", "formal-conjectures", "lean-formalizations",
    "fluid_lean", "navier-stokes", "euler-blowup", "boussinesq-blowup", "conjectures",
))
_LEAN_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s(:{\[]+)",
    re.MULTILINE,
)


def _is_standalone_lean_path(relative: Path) -> bool:
    parts = relative.parts
    if len(parts) == 2:
        return True
    if len(parts) > 4:
        return False
    parent = parts[-2].lower()
    grandparent = parts[-3].lower() if len(parts) >= 3 else ""
    return (
        parent in {"lean", "lean4", "singlefile", "live", "deliverable"}
        or grandparent == "deliverable"
        or parent.startswith("pr_")
    )


def _lean_module_name(relative: Path) -> str:
    parts = list(relative.parts)
    parts[-1] = Path(parts[-1]).stem
    lowered = [part.lower() for part in parts]
    for marker in ("lean4", "lean", "singlefile"):
        if marker in lowered:
            idx = len(lowered) - 1 - lowered[::-1].index(marker)
            return ".".join(parts[idx + 1:])
    return parts[-1]


def _ingest_standalone_lean(expedition_root: Path) -> list[dict[str, Any]]:
    """Index unique, theorem-bearing standalone modules; never index generated data trees."""
    scratch_root = expedition_root / "scratch" / "sprint_dec24"
    if not scratch_root.is_dir():
        return []
    unique: dict[str, dict[str, Any]] = {}
    for base, dirs, files in os.walk(scratch_root):
        dirs[:] = sorted(
            d for d in dirs
            if not d.startswith(".")
            and d.lower() not in _LEAN_SKIP_DIRS
            and not d.lower().startswith("generated")
        )
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(base) / filename
            relative = path.relative_to(scratch_root)
            if not _is_standalone_lean_path(relative):
                continue
            if "data" in path.stem.lower() or path.stem.lower() == "states":
                continue
            try:
                if path.stat().st_size > 8 * 1024 * 1024:
                    continue
                raw = path.read_bytes()
            except OSError:
                continue
            text = raw.decode("utf-8", errors="replace")
            declarations = list(_LEAN_DECL_RE.finditer(text))
            if not declarations:
                continue
            digest = hashlib.sha256(raw).hexdigest()
            source_path = f"scratch/sprint_dec24/{relative.as_posix()}"
            if digest in unique:
                duplicates = unique[digest].setdefault("meta", {}).setdefault("duplicate_paths", [])
                duplicates.append(source_path)
                continue
            module = _lean_module_name(relative)
            theorem_count = sum(1 for m in declarations if m.group(1) == "theorem")
            lemma_count = len(declarations) - theorem_count
            names = [m.group(2) for m in declarations[:12]]
            title = f"{module} ({len(declarations)} theorem/lemma declarations)"
            summary = (
                f"Standalone Lean module `{module}`: {theorem_count} theorems and {lemma_count} lemmas. "
                f"Source: `{source_path}`. Declarations: {', '.join(names)}."
            )
            sample = scrub_host_paths(text[:131072] + "\n" + text[-16384:])
            ops, obs = extract_fingerprints(f"{title}\n{summary}\n{sample}")
            unique[digest] = {
                "id": f"lean:scratch/sprint_dec24/{relative.as_posix()}",
                "kind": "theorem_lean",
                "org": "expedition",
                "title": title[:180],
                "summary": sanitize_portal_text(summary),
                "url": "",
                "operator_tags": ops,
                "obstruction_tags": obs,
                "meta": {
                    "source_path": source_path,
                    "module": module,
                    "theorem_count": theorem_count,
                    "lemma_count": lemma_count,
                    "declaration_count": len(declarations),
                    "content_sha256": digest,
                },
            }
    return [unique[digest] for digest in sorted(unique, key=lambda d: unique[d]["id"])]


def _ingest_historical_treatises(corpus_root: Path) -> list[dict[str, Any]]:
    """Ingest directory metadata ONLY (discipline/author/treatise) — zero raw dumps, zero host paths."""
    if not corpus_root.is_dir():
        return []
    nodes: list[dict[str, Any]] = []
    for disc_dir in sorted(corpus_root.iterdir()):
        if not disc_dir.is_dir() or disc_dir.name.startswith("."):
            continue
        disc = disc_dir.name
        disc_ctx = _HERITAGE_DISCIPLINE_CONTEXT.get(disc, "arabic islamic heritage treatise")
        for author_dir in sorted(disc_dir.iterdir()):
            if not author_dir.is_dir() or author_dir.name.startswith("."):
                continue
            author = author_dir.name
            treatises = [t for t in sorted(author_dir.iterdir()) if t.is_dir() and not t.name.startswith(".")]
            if not treatises:
                tid = f"heritage:{disc}/{author}"
                readable = f"{disc} / {author}".replace("_", " ")
                ops, obs = extract_fingerprints(f"{readable} {disc_ctx}")
                nodes.append({
                    "id": tid,
                    "kind": "historical_treatise",
                    "org": "historical_corpus",
                    "title": readable[:180],
                    "summary": f"Primary historical treatise family: {readable}"[:240],
                    "url": "https://huggingface.co/datasets/hozifa1/islamic-scientific-heritage",
                    "operator_tags": ops,
                    "obstruction_tags": obs,
                    "meta": {"discipline": disc, "author": author},
                })
                continue
            for t_dir in treatises:
                treatise = t_dir.name
                tid = f"heritage:{disc}/{author}/{treatise}"
                readable = f"{author}: {treatise} ({disc})".replace("_", " ")
                ops, obs = extract_fingerprints(f"{readable} {disc_ctx}")
                nodes.append({
                    "id": tid,
                    "kind": "historical_treatise",
                    "org": "historical_corpus",
                    "title": readable[:180],
                    "summary": f"Primary historical treatise metadata: {readable}"[:240],
                    "url": "https://huggingface.co/datasets/hozifa1/islamic-scientific-heritage",
                    "operator_tags": ops,
                    "obstruction_tags": obs,
                    "meta": {"discipline": disc, "author": author, "treatise": treatise},
                })
    return nodes


def _ingest_hf_releases(expedition_root: Path) -> list[dict[str, Any]]:
    ledger_path = expedition_root / "cartography" / "VALUE_CAPTURE_LEDGER.json"
    if not ledger_path.is_file():
        return []
    try:
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    hf_map = ledger.get("hf_artifacts", {})
    nodes: list[dict[str, Any]] = []
    seen_hf: set[str] = set()

    def _add_hf(hf_slug: str, title: str, notes: str, url: str) -> None:
        nid = f"hf:{hf_slug}"
        if nid in seen_hf:
            return
        seen_hf.add(nid)
        clean_notes = scrub_host_paths(notes)
        ops, obs = extract_fingerprints(f"{hf_slug} {title} {clean_notes}")
        nodes.append({
            "id": nid,
            "kind": "hf_release",
            "org": "huggingface_public",
            "title": title[:180],
            "summary": clean_notes[:240] or title[:240],
            "url": url,
            "operator_tags": ops,
            "obstruction_tags": obs,
        })

    for key, entry in sorted(hf_map.items()):
        if not isinstance(entry, dict) or entry.get("status") != "SHIPPED_HF":
            continue
        url = str(entry.get("url_or_ref") or "")
        notes = str(entry.get("notes") or "")
        if "ahrazzle/" not in url and "ahrazzle/" not in notes:
            continue
        if key == "aletheia-specialists":
            _add_hf(
                "datasets/ahrazzle/aletheia-specialists-s95-datasets",
                "ahrazzle/aletheia-specialists-s95-datasets",
                notes,
                "https://huggingface.co/datasets/ahrazzle/aletheia-specialists-s95-datasets",
            )
            for role in ("scribe", "weaver", "prover"):
                slug = f"ahrazzle/aletheia-{role}-0.5b"
                _add_hf(slug, slug, f"Aletheia specialist micro-model ({role}): {notes}", f"https://huggingface.co/{slug}")
        else:
            slug = f"ahrazzle/{key}"
            m_slug = re.search(r"huggingface\.co/((?:datasets/)?ahrazzle/[^\s]+)", url)
            if m_slug:
                slug = m_slug.group(1)
            _add_hf(slug, slug, notes, url)
    return nodes


def collect_all_nodes(
    expedition_root: Path,
    corpus_root: Path,
    *,
    fetch_live_prs: bool = True,
    prs_json_path: Path | None = None,
) -> list[dict[str, Any]]:
    repos, public_names = _ingest_public_repos(expedition_root)
    prs = _ingest_open_prs(public_names, fetch_live=fetch_live_prs, prs_json_path=prs_json_path)
    tracks = _ingest_expedition_tracks(expedition_root)
    portals = _ingest_frontier_portals(expedition_root)
    lpi_threads = _ingest_pi_idea_threads(expedition_root)
    lean_nodes = _ingest_standalone_lean(expedition_root)
    treatises = _ingest_historical_treatises(corpus_root)
    hf_nodes = _ingest_hf_releases(expedition_root)
    return repos + prs + tracks + portals + lpi_threads + lean_nodes + treatises + hf_nodes


@contextmanager
def _index_flock(cartography_dir: Path) -> Iterator[None]:
    cartography_dir.mkdir(parents=True, exist_ok=True)
    lock_path = cartography_dir / ".epistemic_web_index.lock"
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        finally:
            os.close(fd)


def _atomic_write_text(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.{os.getpid()}.{secrets.token_hex(6)}.tmp"
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    closed = False
    try:
        raw = content.encode("utf-8")
        view = memoryview(raw)
        pos = 0
        while pos < len(view):
            n = os.write(fd, view[pos:])
            require_ok(n > 0, "SHORT_WRITE", "atomic write returned 0 bytes")
            pos += n
        os.fsync(fd)
        os.close(fd)
        closed = True
        os.replace(str(tmp), str(path))
        dir_fd = os.open(str(path.parent), os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(dir_fd)
        finally:
            os.close(dir_fd)
    except Exception:
        if not closed:
            os.close(fd)
        try:
            tmp.unlink()
        except OSError:
            pass
        raise


def verify_index_file(index_json_path: Path) -> dict[str, Any]:
    require_ok(index_json_path.is_file(), "INDEX_NOT_FOUND", f"index file missing: {index_json_path.name}")
    raw = index_json_path.read_text(encoding="utf-8")
    require_ok(
        not (_HOST_PATH_LEAK_RE.search(raw) or _PRIVATE_PUBLISH_RE.search(raw)),
        "PRIVACY_VIOLATION",
        "forbidden host/private path token found in index JSON",
    )
    doc = json.loads(raw)
    return verify_index_dict(doc)


def write_and_verify_index(
    doc: dict[str, Any],
    *,
    index_json_path: Path,
    index_md_path: Path,
) -> dict[str, Any]:
    """Flock-safe atomic write of JSON + MD followed by fail-closed disk verification."""
    md_text = render_index_markdown(doc)
    require_ok(
        not (_HOST_PATH_LEAK_RE.search(md_text) or _PRIVATE_PUBLISH_RE.search(md_text)),
        "PRIVACY_VIOLATION",
        "forbidden host/private path token found in rendered markdown",
    )
    json_text = json.dumps(doc, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    with _index_flock(index_json_path.parent):
        _atomic_write_text(index_json_path, json_text)
        _atomic_write_text(index_md_path, md_text)
        return verify_index_file(index_json_path)


def main(argv: Sequence[str] | None = None) -> int:
    default_exp_root = Path(__file__).resolve().parent.parent
    default_corpus_root = Path.home() / "hf-datasets" / "islamic-scientific-heritage-text"

    parser = argparse.ArgumentParser(description="Aletheia Hyperspheric Epistemic Web Index & Interposition Engine")
    parser.add_argument("--build", action="store_true", help="Build EPISTEMIC_WEB_INDEX.json & .md")
    parser.add_argument("--verify", action="store_true", help="Fail-closed R1-R5 verify EPISTEMIC_WEB_INDEX.json")
    parser.add_argument("--hyperspheric-fold", action="store_true", help="Flock-safe build + verify + holonomy summary")
    parser.add_argument("--interpose", action="store_true", help="Interpose incoming portal/text against full web")
    parser.add_argument("--query", default=None, help="Query indexed nodes by operator/obstruction tag or term")
    parser.add_argument("--title", default="", help="Title for --interpose")
    parser.add_argument("--text", default="", help="Inline text for --interpose")
    parser.add_argument("--file", default=None, help="Read text from file for --interpose")
    parser.add_argument("--top-k", type=int, default=8, help="Max hits per bucket (default 8)")
    parser.add_argument("--no-gh", action="store_true", help="Skip live gh api open-PR fetch")
    parser.add_argument("--prs-json", default=None, help="Optional offline PR snapshot JSON")
    parser.add_argument("--expedition-root", default=str(default_exp_root))
    parser.add_argument("--corpus-root", default=str(default_corpus_root))
    parser.add_argument("--index-json", default=None)
    parser.add_argument("--index-md", default=None)
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    args = parser.parse_args(argv)

    exp_root = Path(args.expedition_root)
    corpus_root = Path(args.corpus_root)
    idx_json = Path(args.index_json) if args.index_json else (exp_root / "cartography" / "EPISTEMIC_WEB_INDEX.json")
    idx_md = Path(args.index_md) if args.index_md else (exp_root / "cartography" / "EPISTEMIC_WEB_INDEX.md")
    prs_path = Path(args.prs_json) if args.prs_json else None

    try:
        require_ok(
            args.build or args.verify or args.hyperspheric_fold or args.interpose or (args.query is not None),
            "NO_ACTION_SPECIFIED",
            "specify one of --build, --verify, --hyperspheric-fold, --interpose, or --query",
        )
        result: dict[str, Any] = {}
        if args.hyperspheric_fold or args.build:
            raw_nodes = collect_all_nodes(
                exp_root,
                corpus_root,
                fetch_live_prs=not args.no_gh,
                prs_json_path=prs_path,
            )
            doc = build_web_index(raw_nodes)
            ver = write_and_verify_index(doc, index_json_path=idx_json, index_md_path=idx_md)
            if args.hyperspheric_fold:
                result = {"verification": ver, "hyperspheric_summary": build_hyperspheric_summary(doc)}
            else:
                result = ver
        elif args.verify:
            result = verify_index_file(idx_json)
        elif args.interpose:
            ver = verify_index_file(idx_json)
            doc = json.loads(idx_json.read_text(encoding="utf-8"))
            in_text = args.text
            in_title = args.title
            if args.file:
                fpath = Path(args.file)
                require_ok(fpath.is_file(), "INTERPOSE_FILE_NOT_FOUND", f"file not found: {fpath.name}")
                in_text = (in_text + "\n" + fpath.read_text(encoding="utf-8", errors="replace")).strip()
                if not in_title:
                    in_title = fpath.name
            result = interpose_against_index(doc, title=in_title, text=in_text, top_k=args.top_k)
            result["index_sha256"] = ver["index_sha256"]
        else:
            verify_index_file(idx_json)
            doc = json.loads(idx_json.read_text(encoding="utf-8"))
            result = query_index(doc, str(args.query), top_k=args.top_k)
    except EpistemicIndexError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2

    sys.stdout.write(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
