#!/usr/bin/env python3
"""
Track S146 (`EXP-Q36a`, `PREREG-W19` Phase II):
2-Stage Hybrid Local RAG Graph + Cheap Local Embedding Engine + Law-5 Anti-Smuggle Gate.

Builds a deterministic typed heterogeneous epistemic graph (`G = (V, E)`) in pure-stdlib
SQLite (`cartography/epistemic_rag.sqlite`) directly atop `cartography/EPISTEMIC_WEB_INDEX.json`
plus the `T1-T7` verified global historical traditions (`PREREG-W18`/`PREREG-W19`), `30` canonical
Law-5 `exact_operator` nodes, `13` canonical `obstruction` nodes, and verified pure-`Init`
`Lean 4.36.0` theorem bundles.

Three-stage architecture:
  - Stage 1 (100% pure Python 3 stdlib, 0 GPU, <200 ms): SQLite `FTS5` BM25 + typed
    Law-5 operator graph + exact fixed-point rational (`Fraction`) 2-hop Personalized PageRank.
  - Stage 2 (100% local cheap dense embeddings, $0 cloud API): optional `--dense-backend`
    (`multilingual-e5-small`, `qwen2.5-0.5b`, `smollm2-360m`) quantized to compact `int16`
    unit vectors in SQLite, fused with FTS5 + 2-hop PPR via exact `Fraction` Reciprocal Rank
    Fusion (RRF). Core `--verify`, `--mode stage1`, and cached-vector scoring require zero
    third-party imports.
  - Stage 3 (`ANTI_SMUGGLE_GATE` — Law 5): fail-closed classifier tagging every hit
    `EXACT_OPERATOR_VERIFIED`, `CANDIDATE_NEEDS_OPERATOR_PROOF`, or `REJECTED_LEXICAL_SMUGGLE`.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import fcntl
from fractions import Fraction
import hashlib
import importlib
import json
from operator import mul
import os
from pathlib import Path
import re
import secrets
import sqlite3
import struct
import sys
import time
from typing import Any, Iterator, Sequence
import unicodedata


SCHEMA_VERSION = "aletheia.epistemic_rag_graph.v1"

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
    "law5_taxonomy",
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

_HOST_PATH_SCRUB_RE = re.compile(r"(?:/" + r"home|" + r"/" + r"Users)/[^\s\"'`)\]>]+")
_RATIONAL_RE = re.compile(r"^-?[0-9]+/[0-9]+$")
_PR_PARENT_RE = re.compile(r"^pr:([^#]+)#")
_FTS_TOKEN_RE = re.compile(r"[0-9A-Za-z\u00C0-\u024F\u0370-\u03FF\u0600-\u06FF\u0900-\u097F\u4E00-\u9FFF]+")

VALID_NODE_TYPES: frozenset[str] = frozenset((
    "repo",
    "pr",
    "track",
    "portal",
    "historical_tradition",
    "primary_treatise",
    "exact_operator",
    "obstruction",
    "theorem_lean",
    "hf_artifact",
))

VALID_EDGE_TYPES: frozenset[str] = frozenset((
    "PROVES_OPERATOR",
    "SHARES_EXACT_INVARIANT",
    "OBSTRUCTS",
    "INTERPOSES_WITH",
    "CITES_PRIMARY",
    "FORKS_OR_DEPENDS",
))

VALID_GATE_LABELS: frozenset[str] = frozenset((
    "EXACT_OPERATOR_VERIFIED",
    "CANDIDATE_NEEDS_OPERATOR_PROOF",
    "REJECTED_LEXICAL_SMUGGLE",
))

VALID_MODES: frozenset[str] = frozenset(("hybrid", "stage1", "bm25", "dense"))

KIND_TO_NODE_TYPE: dict[str, str] = {
    "public_repo": "repo",
    "open_pr": "pr",
    "expedition_track": "track",
    "frontier_portal": "portal",
    "historical_treatise": "primary_treatise",
    "hf_release": "hf_artifact",
    "theorem_lean": "theorem_lean",
}

DENSE_BACKEND_MODELS: dict[str, str] = {
    "multilingual-e5-small": "intfloat/multilingual-e5-small",
    "qwen2.5-0.5b": "Qwen/Qwen2.5-0.5B",
    "smollm2-360m": "HuggingFaceTB/SmolLM2-360M",
}

PPR_SCALE = 1_000_000
I16_SCALE = 16384
RRF_K = 20

# 30 canonical Law-5 exact operators (24 from S141 + 6 global PREREG-W18/W19 operators).
# Tuple: (slug, symbol, title, summary, patterns)
OPERATOR_CATALOG: tuple[tuple[str, str, str, str, tuple[str, ...]], ...] = (
    (
        "aletheia_calculus", "⧄", "Schur Complement & Aletheia Calculus (⧄/⧅/⦷)",
        "Block elimination Schur pushforward, hydraulic/graph effective conductance reduction, Darboux dark-mode diagnostics.",
        ("\u29c4", "\u29c5", "\u29b7", "\u27e0", "\u29c7", "\u29ba", "\u2a69", "\u2ae9",
         "schur complement", "block elimination", "aletheia calculus", "dark-mode", "darboux",
         "effective conductance", "conductancia efectiva", "laplacian minor", "septal-wall",
         "readable-record break", "pressure-settling", "hydraulic conductance", "aqueduct",
         "inverted siphon", "petra siq", "pont du gard"),
    ),
    (
        "cayley_su2_unitary", "SU(2)", "Rational Cayley SU(2) Unitary Holonomy (S^3)",
        "SFU-free rational Cayley map into unit quaternions SU(2) ~= S^3, Hopf residual, associative prefix holonomy.",
        ("cayley", "su(2)", "su2", "holonomy", "quaternion", "s^3", "3-sphere", "hopf",
         "hypersphere", "holosphere", "unitary", "so(8)", "so(k)", "spinor", "norm-preserving rotation",
         "unit-norm four-component", "path-ordered product"),
    ),
    (
        "palindromic_strang_bch", "BCH", "Palindromic Strang-BCH Symmetric Splitting",
        "Time-reversible symmetric splitting eliminating leading commutator drift in non-Abelian transport.",
        ("palindromic", "strang", "bch", "trotter", "symmetric splitting", "symplectic",
         "baker-campbell-hausdorff", "even-order commutator"),
    ),
    (
        "logfree_power_bracket", "p/q", "Log-Free Exact Integer Power Bracket",
        "Deciding power-law exponent brackets (y_b/y_a)^q >= (x_b/x_a)^p via exact integer powers without logarithms.",
        ("no-log", "no log", "no logarithms", "log-free", "logfree", "exponent-bracket",
         "exponent bracket", "power-law", "power law", "magnification", "scale invariance",
         "discrete scale", "self-similar", "fractal dimension", "box-count", "scaling-check",
         "across scales", "multiscale", "scale-free", "three-scale", "percolation",
         "cmppower", "without logarithms", "53-tet", "53-tooth", "r^53", "integer power inequality",
         "multiplicative farkas", "equal-step subdivision", "octave ratio"),
    ),
    (
        "banach_cubic_contraction", "T(x)", "Banach Cubic Contraction & Rationalized Chord Iteration",
        "Contractive fixed-point iteration (Al-Kashi sin 1 deg, L=1/625) and conjugate rationalization eliminating subtraction loss.",
        ("banach", "contraction", "fixed-point", "fixed point", "al-kashi", "al_kashi",
         "kashi", "sin 1", "chord-doubling", "chord doubling", "quadratic", "cubic",
         "micro-step retention", "local continuity", "bifurcation", "polymath",
         "half-chord", "denominator rationalization", "استخراج الاوتار", "مفتاح الحساب", "وتر"),
    ),
    (
        "secded_a16_hamming", "GF(2)", "GF(2) SECDED / A_16 Hamming & Bamana/Ifa Parity Algebra",
        "Binary linear-code parity check syndromes ([16,11,4] A_16, Bamana GF(2)^4 XOR checksum, Ifa 2^8 Odu hypercube).",
        ("secded", "a_16", "a_{16}", "a16", "hamming", "parity-check", "parity bit",
         "quantiz", "bpw", "int8", "siliquant", "blockh4", "quadlpt", "quadsnake",
         "flash reduction", "razor", "gf(2)", "bamana", "yoruba ifa", "odu hypercube",
         "xor checksum", "even-weight", "syndrome", "four-bit binary parity", "recursive xor"),
    ),
    (
        "antagonistic_opposing_pair", "⧅", "Antagonistic Opposing-Pair Curl & Drift Cancellation",
        "Counter-rotating opposing pairs (Al-Tusi couple, Rat NCAP, Dougong friction hysteresis, rocking stability) annihilating curl.",
        ("antagonistic", "opposing pair", "dual-pole", "dual pole", "ncap",
         "gait bifurcation", "poloidal", "toroidal", "bingham", "viscoplastic",
         "counter-rotating", "curl annihilation", "dougong", "friction-hysteresis",
         "dry-stone rocking", "hysteresis deadband", "float-valve", "al-jazari",
         "التذكرة", "طوسي", "斗拱"),
    ),
    (
        "stereographic_weierstrass", "S^2->R^2", "Stereographic Rational Parametrization (Isti'ab / Weierstrass)",
        "Exact rational stereographic projection (Al-Biruni Isti'ab, Pythagorean circle map) avoiding transcendental trig calls.",
        ("stereographic", "weierstrass", "rational paramet", "pythagorean", "conformal",
         "isti'ab", "istiab", "astrolabe projection", "zero-trig", "circle projection",
         "الاستيعاب"),
    ),
    (
        "spherical_harmonic_gegenbauer", "Y_lm", "Spherical Harmonic & Gegenbauer Spectral Basis",
        "Orthogonal zonal harmonics, Chebyshev/Fourier spectral bases, and multipole decompositions.",
        ("spherical harmonic", "gegenbauer", "multipole", "legendre", "zonal",
         "harmonic tripod", "fourier", "chebyshev", "spectral"),
    ),
    (
        "woodbury_rank_update", "S_fast", "Woodbury Low-Rank Associative Memory Update",
        "O(1) Woodbury rank-update associative state (HoloSphere S_fast + V_ring, Chunk32, HMMA).",
        ("woodbury", "rank-1", "rank update", "s_fast", "associative memory", "v_ring",
         "kronecker", "low-rank", "post-standardization rank", "rank ~", "rank (",
         "chunk32", "hmma"),
    ),
    (
        "weft_16b_rollback", "Weft16", "Bounded 16-Byte Merkle Weight-Space Rollback",
        "Exact 16-byte state snapshot rollback ensuring zero drift on rejected adaptive steps.",
        ("weft", "rollback", "16 b", "16-byte", "merkle", "bounded edit", "self-edit",
         "adaptive model", "weight-space"),
    ),
    (
        "two_clock_witness", "W=t1/t2", "Two-Clock Witness & Multi-Period Phase Ratio",
        "Decoherence witness ratio, modular resonance clocks, and readable-record separation.",
        ("two-clock", "two clock", "pont_beta", "hurst", "cutoff", "witness",
         "decoherence", "readable record", "proper time", "phase-locking", "eclipse-node"),
    ),
    (
        "procedural_boundary_seed", "∂M", "Procedural Coordinate Seed & Boundary Escape Kernel",
        "Constant-storage procedural weights derived from complex quadratic escape boundary dynamics.",
        ("procedural", "bifurcation boundary", "fractal boundary", "mandelbrot",
         "escape kernel", "coordinate seed", "24-byte", "fractal", "vogel spiral",
         "aperture", "kolmogorov", "shannon entropy", "sierpinski", "∂m"),
    ),
    (
        "zero_spill_sm86_ptx", "sm_86", "Zero-Spill Ampere sm_86 PTX Register Kernel",
        "Bare-metal CUDA/PTX/Triton register-resident warp-shuffle kernels with 0 B local spills.",
        ("sm_86", "sm86", "ptx", "sass", "0 b spill", "zero-spill", "zero spill",
         "cuda", "triton", "warp-shuffle", "silikernels"),
    ),
    (
        "avx512_vnni_l3", "AVX512", "AVX-512 VNNI L3 Cache-Resident SIMD",
        "Cache-resident integer vector kernels on AVX-512 VNNI/VBMI CPU pipelines.",
        ("avx-512", "avx512", "vnni", "vbmi", "l3 cache", "cache-resident", "simd"),
    ),
    (
        "lean4_pure_init", "Lean4", "Pure-Init Lean 4.36.0 Machine-Checked Proofs",
        "Zero-Mathlib, zero-sorry, zero-Classical.choice mechanized theorems verified under Lean 4.36.0.",
        ("lean 4", "lean4", "pure-init", "pure_init", "0 sorry", "axiom", "mcproof",
         "formal proof", "theorem", "lean-svm", "leanchecker"),
    ),
    (
        "zipf_tier_roofline", "Zipf", "Zipf Memory Tiering & Bandwidth Roofline",
        "Zipf-skewed hot/cold parameter tiering, KV-cache offload, and memory-bandwidth roofline models.",
        ("zipf", "dram tier", "storage tier", "tiering", "roofline", "moe", "kv cache",
         "offload", "edge microcontroller", "edge device", "edge inference",
         "microcontroller", "bandwidth", "dram"),
    ),
    (
        "host_contention_control", "Gov", "Delay-Bandwidth Host Contention & Thermal Governor",
        "Thermal stability, throttle-stall avoidance, hysteresis display guard, and contention sentinel.",
        ("contention", "sentinel", "governor", "delay-bandwidth", "thermal",
         "throttl", "silisense", "screenpad", "display guard", "exoskeleton"),
    ),
    (
        "arabic_morphology_mesh", "Hikma", "Classical Arabic Morphological Root-Pattern & Heritage Mesh",
        "Exact rational Arabic root-wazn topology and cryptographically pinned primary heritage manuscripts.",
        ("arabic", "bayt al-hikma", "bayt_al_hikma", "bayt-al-hikma", "hikma", "wazn",
         "root-pattern", "openiti", "quranic", "islamic", "heritage", "manazir",
         "qanun", "tibb", "mizan", "tasrif", "hisab", "jabr", "handasa", "kitab",
         "risala", "sharh", "muhitiyya", "بيت الحكمة", "المناظر", "القانون", "الجبر"),
    ),
    (
        "lattice_sphere_packing", "E_8", "Lattice Sphere Packing, Coprime Residues & Divisors",
        "E_8, Leech, Niemeier, Z/9Z coprime residues, incentre lattices, and divisor-sum identities.",
        ("lattice", "sphere packing", "e8", "e_8", "leech", "niemeier", "honeycomb",
         "incentre", "boride", "voronoi", "coprime", "z/9z", "zmod 9", "divisor",
         "amicable", "thabit"),
    ),
    (
        "rigid_polyhedra_geometry", "Geom", "Rigid Polyhedra, Conic Tangency & Caustic Optics",
        "Khayyam quadrilateral curvature trichotomy, Ibn al-Haytham reflection, Al-Farisi rainbow caustics, frustum/seked ratios.",
        ("polyhedr", "rigidity", "maraldi", "geodes", "curvature", "khayyam",
         "quadrilateral", "tusi", "hyperbola", "caustic", "optics", "reflection",
         "rainbow", "farisi", "haytham", "biruni", "geometry", "geometric",
         "frustum", "seked", "rhind", "unit fraction", "egyptian fraction", "moscow papyrus"),
    ),
    (
        "celestial_astrometry", "Zij", "Celestial Astrometry & Epicyclic Gear Harmonics",
        "Keplerian orbits, Zij ephemerides, Ibn al-Shatir 17/13 lunar epicycle, Antikythera 254/19 & 223/19 gear trains.",
        ("astronom", "astrometr", "cosmic", "kepler", "orbit", "solar", "galaxy",
         "exoplanet", "zij", "ephemer", "gravity", "gravitational", "horizon",
         "celestial", "almagest", "hay_a", "kawakib", "antikythera", "metonic", "saros",
         "epicyclic", "shatir", "254/19", "223/19", "17/13", "synodic"),
    ),
    (
        "thermal_structural_optifab", "Flow", "Hydraulic, Thermal & Structural Conductance Mechanics",
        "Datacenter cooling, CFRP trusses, Machu Picchu hydraulic-jump stepped dissipation, hydrostatic balance, pulmonary transit.",
        ("optifab", "datacenter", "cfrp", "truss", "venturi", "darcy", "brinkman",
         "hydrostatic", "alloy", "khazini", "structural", "cooling", "mechanics",
         "chemistry", "medicine", "pulmonary", "nafis", "saydana", "froude",
         "hydraulic-jump", "stepped dissipation", "canal network", "floodplain",
         "terrazas hidraulicas", "canales de inundacion", "disipacion de flujo"),
    ),
    (
        "formal_statement_fidelity", "R5", "Formal Statement Fidelity, Mutation & Preregistered Audits",
        "Fail-closed R5 mutation testing, preregistered kill gates, matched controls, and statement-fidelity auditing.",
        ("statement-fidelity", "statement fidelity", "audit-check", "mutation",
         "preregist", "falsifi", "kill gate", "matched control", "null control",
         "ablation", "cross-validation", "10-fold cv", "leak-free", "verifier",
         "certificate", "reproducib", "vacuous case", "second route"),
    ),
    # 6 newly formalized global PREREG-W18/W19 exact operators
    (
        "pingala_binary_hypercube", "FWHT", "Pingala Binary/Gray Prosodic Hypercube & O(log n) Squaring",
        "Exact nasta/uddista rank-to-binary-vector bijection, Meru-prastara binomial weights, and binary exponentiation matching FWHT_256.",
        ("pingala", "chandas", "nasta", "uddista", "meru-prastara", "dvir-ardha",
         "prosodic", "binary hypercube", "fwht", "walsh-hadamard", "gray code",
         "syllable weight", "laghu", "guru", "binary exponentiation", "rank-to-bitvector",
         "पिङ्गल", "छन्दःशास्त्र", "नष्ट", "उद्दिष्ट"),
    ),
    (
        "panini_c1p_partition", "C1P", "Panini 14-Sivasutra Consecutive-Ones Partition (Minimal Sufficient)",
        "Exact lossless contiguous-interval (C1P) compression over 43 pratyahara phoneme classes matching epsilon-machine minimal sufficient partition.",
        ("panini", "astadhyayi", "sivasutra", "shivasutra", "pratyahara",
         "consecutive-ones", "c1p", "contiguous-interval", "contiguous interval",
         "minimal sufficient partition", "epsilon-machine", "double-h", "phoneme class",
         "zero-defect coarse-graining", "पाणिनि", "शिवसूत्र", "प्रत्याहार"),
    ),
    (
        "madhava_rational_remainder", "R_k(n)", "Madhava/Kerala Rational Remainder Acceleration (O(1/n^7))",
        "Pure-Q alternating-series rational remainder corrections R_1, R_2, R_3 telescoping 1/n^3, 1/n^5, 1/n^7 errors for pi/4.",
        ("madhava", "kerala", "antya-samskara", "yukti", "tantrasangraha",
         "rational remainder", "alternating-series", "alternating series",
         "telescoping cancellation", "4n^2+1", "4n^3+5n", "leibniz", "stieltjes-hankel",
         "continued fraction", "355/113", "zu chongzhi", "hurwitz", "माधव", "अन्त्यसंस्कार",
         "祖冲之", "密率"),
    ),
    (
        "fangcheng_noncoprime_crt", "CRT", "Fangcheng Fraction-Free Elimination & Non-Coprime Multi-Clock CRT",
        "Nine Chapters integer Gaussian elimination, Qin Jiushao Dayan non-coprime modular CRT, and Maya 260/365/584 cycle synchronization.",
        ("fangcheng", "jiuzhang", "nine chapters", "bareiss", "fraction-free",
         "qin jiushao", "dayan", "chinese remainder", "non-coprime", "modular reconstruction",
         "tzolkin", "haab", "calendar round", "dresden codex", "37960", "18980", "11960",
         "multi-clock", "lcm(", "modular congruences", "counting-rod", "sincronizacion modular",
         "260 365", "九章算术", "方程", "大衍"),
    ),
    (
        "sona_eulerian_mirror_curve", "gcd=1", "Chokwe Sona Mirror-Curve Eulerian Torus-Knot Theorem",
        "Exact geometric reflection on (m,n) dot-lattice grids proving loop_count(m,n) == gcd(m,n) and single-stroke Eulerian closure iff coprime.",
        ("chokwe", "chokwe sona", "lusona", "sona sand", "sona mirror", "mirror-curve",
         "mirror curve", "dot-lattice", "single-stroke", "eulerian", "torus-knot",
         "loop_count", "gcd(m,n)", "bouncing across", "continuous closed path",
         "reflection grid", "sand drawing"),
    ),
    (
        "khipu_tree_checksum_chirality", "Khipu", "Andean Khipu Hierarchical Tree-Sum & S/Z Chirality Parity",
        "Non-prose topological knotted-cord hierarchical additive checksums and S/Z ply/knot chirality parity verified vs permutation nulls.",
        ("khipu", "quipu", "knotted-cord", "knotted cord", "chirality", "ply",
         "tree-sum", "hierarchical checksum", "pendant cord", "subsidiary cord",
         "topological cord", "andean", "urton", "upano", "casarabe", "machu picchu",
         "cuerdas anudadas", "paridad de torsion"),
    ),
)

# 13 canonical structural obstructions (10 from S141 + 3 W18/W19 global obstructions).
OBSTRUCTION_CATALOG: tuple[tuple[str, str, str, tuple[str, ...]], ...] = (
    (
        "catastrophic_cancellation_kappa", "Catastrophic Subtractive Cancellation (kappa_sub)",
        "Subtractive precision loss kappa_sub = x/(1-x), Al-Kashi 2k+2 bit wall, Al-Biruni 215989/11, and rank collapse.",
        ("cancellation", "chord-cancellation", "condition number", "conditioning",
         "ill-condition", "post-standardization rank", "rank collapse", "col-spread",
         "kappa", "density-gap", "bits lost", "subtractive loss", "subtraction loss",
         "bit loss", "215989/11"),
    ),
    (
        "non_abelian_anti_homomorphism", "Non-Abelian Anti-Homomorphism & Commutator Obstruction",
        "Order-dependent non-Abelian group composition (SU(2), S_3, A_5) defeating Abelian linear/softmax closures.",
        ("non-abelian", "nonabelian", "commutator", "holonomy", "anti-homomorphism",
         "s_3", "a_5", "order-dependent", "non-commutative"),
    ),
    (
        "prose_vs_kernel_gap", "Prose-vs-Kernel Formal Verification Gap (W4-OBS-2/W16-OBS-2)",
        "Constant stubs, unconstrained structure defaults, or opaque bv_decide/native_decide diverging from prose claims.",
        ("prose-vs-kernel", "prose vs kernel", "w4-obs-2", "w16-obs-2", "bv_decide",
         "native_decide", "unconstrained structure", "constant stub", "statement-fidelity"),
    ),
    (
        "decoherence_without_record", "Decoherence Without Readable Record",
        "Environmental phase loss without orthogonal readable/redundant record witnesses.",
        ("decoherence", "readable record", "witness map", "without record"),
    ),
    (
        "orthogonal_shrinkage", "Orthogonal Projection Shrinkage & Norm Collapse",
        "Iterative projection drift eroding unit-sphere norm or orthogonality.",
        ("shrinkage", "orthogon", "renorm", "norm collapse", "projection drift"),
    ),
    (
        "float64_mantissa_cliff", "IEEE-754 Float64 53-Bit Mantissa Exhaustion Cliff",
        "Precision cliff beyond 53 significand bits requiring exact rational Q or integer arithmetic.",
        ("float64", "fp64", "f_64", "ieee-754", "mantissa", "53 significand", "ulp",
         "precision cliff", "bit-collision", "10^8", "magnification",
         "arbitrary-precision", "pure-q", "pure-z/q", "zero float", "zero-float",
         "exact integer fraction", "q16.16", "fixed-radix"),
    ),
    (
        "s2_hippopede_curvature", "Spherical S^2 Hippopede Curvature Defect",
        "Transverse figure-8 deviation O(alpha^3) when lifting planar Al-Tusi cancellation onto curved S^2 or SU(2).",
        ("hippopede", "s^2", "spherical deviation", "gauss-flux", "figure-8", "al-tusi",
         "al_tusi", "spinor-hippopede"),
    ),
    (
        "cs08_compute_leakage", "CS-08 Compute-Scaling & CV Leakage Obstruction",
        "Unmatched iteration/FLOP budgets or train-test fold leakage inflating baseline comparisons.",
        ("cs-08", "cs08", "equal wall-clock", "equal-wall-clock", "equal budget",
         "equal-budget", "matched-scale", "iteration budget", "compute-scaling",
         "compute leakage", "leak-free", "10-fold cv"),
    ),
    (
        "cs09_attractor_collapse", "CS-09 Attractor / Mode Collapse & Avalanche Discontinuity",
        "Tangent collapse, mode collapse, or PRNG avalanche discontinuity breaking local continuity.",
        ("cs-09", "cs09", "attractor collapse", "mode collapse", "tangent collapse",
         "avalanche discontinuity"),
    ),
    (
        "uncontrolled_laptop_energy", "Uncontrolled Mobile GPU Energy Measurement Policy",
        "Standing policy banning uncontrolled laptop mJ/tok or W claims without controlled bench isolation.",
        ("uncontrolled laptop", "mj/tok", "laptop energy", "owner energy policy",
         "mobile gpu power"),
    ),
    (
        "tucker_c1p_obstruction", "Tucker Matrix Forbidden-Submatrix C1P Obstruction",
        "Non-contiguous hypergraph families requiring element duplication (e.g., Panini double-h) when C1P fails.",
        ("tucker", "c1p obstruction", "forbidden submatrix", "double-h", "non-contiguous",
         "interval failure"),
    ),
    (
        "coprime_loop_fragmentation", "Non-Coprime Loop Fragmentation (gcd(m,n) > 1)",
        "Mirror-curve and periodic fold fragmentation into gcd(m,n) disconnected cycles whenever dimensions share a factor.",
        ("gcd(m,n) > 1", "loop fragmentation", "disconnected cycles", "non-coprime grid",
         "sheaf h^1", "winding obstruction"),
    ),
    (
        "diophantine_prime_incommensurability", "Diophantine Prime-Lattice Incommensurability",
        "Exact impossibility of matching prime ratios with equal-step powers (r^53 != 2^k, 11-limit >7c floor, Hurwitz bound).",
        ("incommensurab", "11-limit", "prime obstruction", "r^53", "diophantine",
         "hurwitz floor", "rational approximation floor", "cannot hit exact octave",
         "prime-lattice"),
    ),
)

CANONICAL_OPERATOR_TAGS: frozenset[str] = frozenset(row[0] for row in OPERATOR_CATALOG)
CANONICAL_OBSTRUCTION_TAGS: frozenset[str] = frozenset(row[0] for row in OBSTRUCTION_CATALOG)
_OP_PATTERNS: tuple[tuple[str, tuple[str, ...]], ...] = tuple((r[0], r[4]) for r in OPERATOR_CATALOG)
_OBS_PATTERNS: tuple[tuple[str, tuple[str, ...]], ...] = tuple((r[0], r[3]) for r in OBSTRUCTION_CATALOG)

# 7 Verified Global Historical Traditions (PREREG-W19 Phase I T1-T7).
GLOBAL_HISTORICAL_TRADITIONS: tuple[dict[str, Any], ...] = (
    {
        "id": "tradition:T1_islamicate_golden_age",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T1 Islamicate Golden Age Exact Operators (Bayt al-Hikma / Al-Kashi / Al-Biruni / Al-Tusi / Al-Farabi / Ibn al-Nafis)",
        "summary": (
            "Primary Arabic mathematical engines: Al-Biruni Isti'ab stereographic projection and kappa_sub=215989/11; "
            "Al-Kashi sin(1 deg) L=1/625 Banach cubic contraction and rationalized chord-doubling avoiding 2k+2 bit cancellation; "
            "Al-Tusi opposing-pair curl annihilation and S^2 Spinor-Hippopede C_3=(0,1/3,1/6,0); "
            "Al-Farabi 53-TET vs 11-limit prime incommensurability; Ibn al-Nafis Schur complement readable-record rerouting; "
            "Al-Jazari float-valve feedback; Ibn al-Shatir 17/13 lunar epicycle. "
            "استخراج الأوتار وتربيع القوس والاسطرلاب وتذكرة الطوسي ومفتاح الحساب للكاشي والزيج."
        ),
        "url": "https://github.com/Foundation-0/bayt-al-hikma",
        "operator_tags": [
            "aletheia_calculus", "antagonistic_opposing_pair", "arabic_morphology_mesh",
            "banach_cubic_contraction", "celestial_astrometry", "logfree_power_bracket",
            "rigid_polyhedra_geometry", "stereographic_weierstrass", "thermal_structural_optifab",
        ],
        "obstruction_tags": [
            "catastrophic_cancellation_kappa", "diophantine_prime_incommensurability",
            "float64_mantissa_cliff", "s2_hippopede_curvature",
        ],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/bayt-al-hikma",
            "track:track-s89-islamic-heritage-corpus-atlas",
            "track:track-s90-heritage-exact-operators-lean4",
            "track:track-s138-heritage-fractals-interposition",
            "pr:Foundation-0/fractals#58",
        ],
    },
    {
        "id": "tradition:T2_andean_amazonian_nonprose",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T2 Andean Khipu Knotted-Cord Checksums & Amazonian Upano/Casarabe Canal Networks",
        "summary": (
            "Non-prose archaeological knotted-cord hierarchical tree-sum checksums and Urton S/Z ply/knot chirality parity "
            "(khipulab/open-khipu-repository, MIT); Machu Picchu Froude hydraulic-jump stepped dissipation and dry-stone rocking "
            "stability; Amazonian Upano Valley and Casarabe radial-ring floodplain canal percolation and Laplacian Schur conductance."
        ),
        "url": "https://github.com/khipulab/open-khipu-repository",
        "operator_tags": [
            "aletheia_calculus", "antagonistic_opposing_pair",
            "khipu_tree_checksum_chirality", "thermal_structural_optifab",
        ],
        "obstruction_tags": ["cs08_compute_leakage"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:aska-physical/optifab",
            "repo:Foundation-0/cave-expedition",
            "track:track-s142-andean-khipu-and-amazonian-networks",
        ],
    },
    {
        "id": "tradition:T3_south_asian_prosody_grammar_kerala",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T3 South Asian Pingala Binary Hypercube, Panini 14-Sivasutra C1P & Madhava Kerala O(1/n^7) Remainder",
        "summary": (
            "Pingala Chandasastra exact nasta/uddista rank-to-binary-meter bijection, Meru-prastara binomial weights, "
            "and O(log n) binary exponentiation (dvir-ardha) isomorphic to FWHT_256 hypercube indexing; "
            "Panini Astadhyayi 14 Sivasutras Consecutive-Ones Property (C1P) minimal lossless contiguous-interval partition "
            "over 43 pratyahara classes with double-h Tucker obstruction; Madhava/Kerala Yuktibhasa antya-samskara rational "
            "remainder accelerators R_1=1/(4n), R_2=n/(4n^2+1), R_3=(n^2+1)/(4n^3+5n) cutting alternating-series pi/4 error to O(1/n^7). "
            "पिङ्गल छन्दःशास्त्र नष्ट उद्दिष्ट पाणिनि शिवसूत्र प्रत्याहार माधव अन्त्यसंस्कार."
        ),
        "url": "https://github.com/Foundation-0/continuum",
        "operator_tags": [
            "madhava_rational_remainder", "panini_c1p_partition", "pingala_binary_hypercube",
        ],
        "obstruction_tags": ["float64_mantissa_cliff", "tucker_c1p_obstruction"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/continuum",
            "repo:Moissanite-Labs/holosphere",
            "repo:Foundation-0/cave-expedition",
        ],
    },
    {
        "id": "tradition:T4_east_asian_fangcheng_crt_dougong",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T4 East Asian Fangcheng Fraction-Free Elimination, Qin Jiushao Non-Coprime CRT, Zu Chongzhi 355/113 & Dougong",
        "summary": (
            "Jiuzhang Suanshu (Nine Chapters) fangcheng fraction-free integer Gaussian elimination; "
            "Qin Jiushao Shushu Jiuzhang Dayan non-coprime Chinese Remainder Theorem modular consistency and reconstruction; "
            "Zu Chongzhi 355/113 Hurwitz continued-fraction optimality; Yingzao Fashi Dougong timber bracket Coulomb "
            "friction-hysteresis seismic energy dissipation. 九章算术 方程 秦九韶 大衍求一术 祖冲之 密率 斗拱."
        ),
        "url": "https://github.com/Foundation-0/cave-expedition",
        "operator_tags": [
            "antagonistic_opposing_pair", "fangcheng_noncoprime_crt",
            "madhava_rational_remainder", "thermal_structural_optifab",
        ],
        "obstruction_tags": ["diophantine_prime_incommensurability", "float64_mantissa_cliff"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/cave-expedition",
            "repo:Foundation-0/math0",
            "track:track-s144-eastasia-egypt-maya-operators",
        ],
    },
    {
        "id": "tradition:T5_ancient_egypt_unit_fractions_frustum",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T5 Ancient Egyptian Rhind 2/n Unit Fractions, Moscow Papyrus Exact Frustum & Seked 14/11 Slope",
        "summary": (
            "Rhind Mathematical Papyrus 2/n odd unit-fraction table strictly beating greedy Sylvester expansion on max-denominator "
            "and term-count norms; Moscow Mathematical Papyrus Problem 14 exact rational square frustum volume V=(h/3)(a^2+ab+b^2); "
            "Old Kingdom seked 5.5 palms/cubit (14/11) rational slope ratio rejecting base-10 pi numerology."
        ),
        "url": "https://github.com/Foundation-0/cave-expedition",
        "operator_tags": ["madhava_rational_remainder", "rigid_polyhedra_geometry"],
        "obstruction_tags": ["diophantine_prime_incommensurability", "float64_mantissa_cliff"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/cave-expedition",
            "track:track-s144-eastasia-egypt-maya-operators",
        ],
    },
    {
        "id": "tradition:T6_mesoamerican_multiclock_synchronizers",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T6 Mesoamerican Maya Multi-Clock Modular Synchronizers (260/365/584) & Dresden Eclipse Resonance",
        "summary": (
            "Maya Tzolk'in (260), Haab' (365), Calendar Round (18,980), Venus Synodic (584), and lcm(260,365,584)=37,960 "
            "multi-clock modular phase-locking; Dresden Codex eclipse-warning rational resonance 11,960/405 = 2392/81 "
            "unified with Qin Jiushao non-coprime CRT and two-clock discrete modular flow."
        ),
        "url": "https://github.com/Foundation-0/continuum",
        "operator_tags": ["celestial_astrometry", "fangcheng_noncoprime_crt", "two_clock_witness"],
        "obstruction_tags": ["diophantine_prime_incommensurability"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/continuum",
            "repo:Foundation-0/fractals",
            "track:track-s144-eastasia-egypt-maya-operators",
        ],
    },
    {
        "id": "tradition:T7_mediterranean_african_gears_sona_gf2",
        "node_type": "historical_tradition",
        "org": "historical_corpus",
        "title": "T7 Antikythera Gears, Petra/Roman Schur Hydraulics, Chokwe Sona Mirror-Curves & Bamana/Ifa GF(2) Parity",
        "summary": (
            "Antikythera Mechanism exact rational epicyclic gear ratios (Metonic 254/19, Saros 223/19, 53-tooth pin-and-slot lunar anomaly); "
            "Petra Siq 4% gravity conduit, Pont du Gard 1/4000 grade, and Lyon Gier 123m inverted siphon Schur-complement hydraulic conductance; "
            "Chokwe Sona sand drawings proving loop_count(m,n)==gcd(m,n) single-stroke Eulerian closure iff coprime; "
            "West African Bamana GF(2)^4 even-weight recursive XOR parity judge and Yoruba Ifa 2^8=256 Odu hypercube isomorphic to A_16 SECDED and FWHT_256."
        ),
        "url": "https://github.com/Foundation-0/cave-expedition",
        "operator_tags": [
            "aletheia_calculus", "celestial_astrometry", "logfree_power_bracket",
            "pingala_binary_hypercube", "secded_a16_hamming", "sona_eulerian_mirror_curve",
            "thermal_structural_optifab",
        ],
        "obstruction_tags": ["coprime_loop_fragmentation", "diophantine_prime_incommensurability"],
        "is_verified_cert": 1,
        "bridge_targets": [
            "repo:Foundation-0/cave-expedition",
            "repo:aska-physical/optifab",
            "repo:Moissanite-Labs/holosphere",
            "pr:Foundation-0/fractals#58",
        ],
    },
)

VERIFIED_LEAN_BUNDLES: tuple[dict[str, Any], ...] = (
    {
        "id": "lean:track-s90/HeritageExactOperators.lean",
        "node_type": "theorem_lean",
        "org": "expedition",
        "title": "Track S90 HeritageExactOperators.lean (20/20 Pure-Init Lean 4.36.0 Theorems)",
        "summary": (
            "20/20 pure-Init Lean 4.36.0 theorems (0 Mathlib, 0 sorry, 0 Classical.choice): Al-Tusi curl annihilation, "
            "S^2 hippopede deviation, Al-Kashi 4*B^2*(2D-s)<2D chord-cancellation wall, Khayyam mod-2/mod-8 cubic irreducibility, "
            "Al-Farisi rainbow order gap, Al-Biruni 1/theta pole, Thabit divisor identity, Al-Khazini density-gap blow-up, Ibn al-Nafis 2x2 Laplacian minor."
        ),
        "url": "https://github.com/Foundation-0/bayt-al-hikma",
        "operator_tags": [
            "aletheia_calculus", "antagonistic_opposing_pair", "arabic_morphology_mesh",
            "banach_cubic_contraction", "lean4_pure_init", "rigid_polyhedra_geometry",
        ],
        "obstruction_tags": [
            "catastrophic_cancellation_kappa", "float64_mantissa_cliff", "s2_hippopede_curvature",
        ],
        "is_verified_cert": 1,
        "cites": ["track:track-s90-heritage-exact-operators-lean4", "tradition:T1_islamicate_golden_age"],
    },
    {
        "id": "lean:holosphere/HoloSphereInvariants.lean",
        "node_type": "theorem_lean",
        "org": "Moissanite-Labs",
        "title": "HoloSphere Pure-Init Lean 4.36.0 Suite (51/51 Public Theorems Across 5 Modules)",
        "summary": (
            "51/51 pure-Init Lean 4.36.0 theorems covering SU(2) quaternion associativity, Euler 4-square norm conservation, "
            "SFU-free rational Cayley acute pole safety, Chunk32 Woodbury, [16,11,4] A_16 SECDED, 2I Spinor-Barrington, and Krein-Holonomy bridges."
        ),
        "url": "https://github.com/Moissanite-Labs/holosphere",
        "operator_tags": [
            "cayley_su2_unitary", "lean4_pure_init", "secded_a16_hamming",
            "weft_16b_rollback", "woodbury_rank_update", "zero_spill_sm86_ptx",
        ],
        "obstruction_tags": ["non_abelian_anti_homomorphism", "float64_mantissa_cliff"],
        "is_verified_cert": 1,
        "cites": ["repo:Moissanite-Labs/holosphere"],
    },
    {
        "id": "lean:track-s135/lean_fns_clean.lean",
        "node_type": "theorem_lean",
        "org": "expedition",
        "title": "Track S135 Clean-Room Pure-Init Lean 4.36.0 FNS & ZMod 9 Suite (18/18 Theorems)",
        "summary": (
            "18/18 pure-Init Lean 4.36.0 theorems (13/18 zero-axiom [], leanchecker --fresh EC=0) proving Q16.16 escape overflow "
            "safety, Z/9Z ideal closure, and A_8^3 / A_16 lattice bridge while exposing W16-OBS-2 unconstrained-struct stubs."
        ),
        "url": "",
        "operator_tags": [
            "formal_statement_fidelity", "lattice_sphere_packing", "lean4_pure_init",
            "procedural_boundary_seed", "secded_a16_hamming",
        ],
        "obstruction_tags": ["float64_mantissa_cliff", "prose_vs_kernel_gap"],
        "is_verified_cert": 1,
        "cites": ["track:track-s135-pcworm-lean-and-memory-audit"],
    },
)

# Stage-3 Law-5 Anti-Smuggling patterns (principled, bounded-window, zero benchmark hardcoding).
_NEGATION_SPAN_RE = re.compile(
    r"\b(?:do\s+not|does\s+not|did\s+not|cannot|can\s+not|never|not\s+an?\s+|rejecting|falsified|fails?\s+to|rather\s+than)\b",
    re.IGNORECASE,
)

_BASE10_NUMEROLOGY_RE = re.compile(
    r"(?:"
    r"pyramid[^.\n;]{0,120}(?:speed of light|299792|golden ratio|phi\s*=\s*1\.618|base[- ]?10\s+pi|decimal\s+digits?\s+of\s+pi)"
    r"|(?:gematria|numerolog|sacred\s+digits?|secret\s+code\s+in\s+base[- ]?10|hidden\s+decimal)"
    r"|metric\s+meters?\s+encoded\s+in\s+(?:ancient|cubit|pyramid)"
    r"|(?:latitude|perimeter)[^.\n;]{0,100}(?:matches|equals)\s+(?:speed of light|pi\s+to\s+\d+\s+decimals)"
    r")",
    re.IGNORECASE,
)

_VAGUE_METAPHOR_RE = re.compile(
    r"(?:"
    r"cosmic\s+harmon|quantum\s+conscious|vibrational\s+reson|sacred\s+geometr|"
    r"golden\s+energy\s+flow|mystical\s+fractal|holistic\s+symmetr|spiritual\s+frequenc|"
    r"universal\s+vibration|energetic\s+alignment|zinc\s+spark\s+ignition|enteric\s+gut\s+reflex|"
    r"cosmic\s+web\s+consciousness|akashic|astral\s+reson|aura\s+frequency|chakra\s+harmonics|"
    r"mind[- ]?universe\s+duality|morphic\s+reson|metaphysical\s+echo"
    r")",
    re.IGNORECASE,
)

_ALGEBRAIC_CONFLICT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "CONFLICT_ABELIAN_SU2",
        re.compile(
            r"\b(?:su\(2\)|quaternion|spinor)\b[^.\n;]{0,80}(?<!non-)(?<!non )(?:commutative|abelian\s+group|order[- ]?independent|pq\s*=\s*qp)"
            r"|(?<!non-)(?<!non )\b(?:commutative|abelian\s+group)\b[^.\n;]{0,60}\b(?:su\(2\)|quaternion\s+multiplication)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_EXACT_OCTAVE_PRIME_TET",
        re.compile(
            r"(?:53[- ]?tet|equal\s+temperament)[^.\n;]{0,100}(?:hits?\s+exact\s+rational|exact\s+11[- ]?limit|zero\s+comma\s+error|exact\s+3/2\s+and\s+5/4)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_UNCONSTRAINED_LEAN_STUB",
        re.compile(
            r"(?:struct\s+default\s+values?|default\s+fields?)[^.\n;]{0,100}(?:proves?\s+for\s+all|universally\s+proves|constrains?\s+arbitrary)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_ODD_PARITY_XOR_JUDGE",
        re.compile(
            r"(?:bamana|xor\s+checksum|even[- ]?weight\s+parity)[^.\n;]{0,100}(?:odd\s+hamming\s+weight|always\s+odd\s+parity|non[- ]?zero\s+syndrome\s+by\s+construction)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_UNCONDITIONAL_NONCOPRIME_CRT",
        re.compile(
            r"non[- ]?coprime[^.\n;]{0,100}(?:always\s+has\s+a\s+unique\s+solution|without\s+checking\s+gcd|regardless\s+of\s+gcd)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_GREEDY_SYLVESTER_OPTIMAL",
        re.compile(
            r"greedy\s+sylvester[^.\n;]{0,100}(?:always\s+minimizes?|strictly\s+optimal\s+for\s+all\s+2/n)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_SINGLE_LOOP_NONCOPRIME",
        re.compile(
            r"(?:gcd\(m,\s*n\)\s*>\s*1|shared\s+common\s+factor|even[- ]?by[- ]?even)[^.\n;]{0,100}(?:single[- ]?stroke\s+eulerian|single\s+closed\s+loop\s+covering\s+all)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_UNCONTROLLED_ENERGY_EQUIV",
        re.compile(
            r"(?:uncontrolled\s+laptop|battery\s+wattage)[^.\n;]{0,100}(?:proves?\s+landauer|certifies?\s+mj/tok\s+speedup)",
            re.IGNORECASE,
        ),
    ),
    (
        "CONFLICT_DIMENSIONAL_SMUGGLE",
        re.compile(
            r"(?:equals?\s+dimensionless|adding\s+meters?\s+to\s+seconds?|comparing\s+kelvin\s+directly\s+to\s+bits\s+without\s+scaling|"
            r"1\s+meter\s*=\s*1\s+radian|degrees?\s+equal\s+hertz)",
            re.IGNORECASE,
        ),
    ),
)

_FORMAL_OPERATOR_EVIDENCE_RE = re.compile(
    r"(?:"
    r"\b(?:equation|identity|theorem|lemma|proof|gcd|lcm|mod|modulo|matrix|norm|det|rank|"
    r"parity|xor|bound|invariant|contraction|quotient|lattice|laplacian|schur|residue|"
    r"remainder|interval|bijection|polynomial|commutator|ulp|eigenvalue|conductance|"
    r"recurrence|exponent|fraction|rational|coprime|chirality|checksum|holonomy|cayley|"
    r"isomorphism|homomorphism|obstruction|syndrome|siphon|frustum|bracket|ratio|bits|"
    r"eliminat|projection|telescop|eulerian|hypercube|partition|congruence|hysteresis|"
    r"divisor|denominator|conjugate|subtraction|halving|exclusive-or|trigonometric|"
    r"modular|suma|paridad|ciclicos|jerarquicas|torsion|periodo|damping|basins|pipes|"
    r"junctions|slope|volume|series|rotat|gear|cycle|orbit|subdivision|prime|"
    r"conductanc|hidraulic|flujo|disipacion|canales|radial)\b"
    r"|[0-9]+/[0-9]+|o\(1/n|o\(log|2k\+2|su\(2\)|gf\(2\)|s\^2|s\^3|z/9z|⧄|⧅|⦷|⟠|⧇"
    r"|استخراج|وتر|الأوتار|معادلة|نسبة|قسمة|دائرتين|حركة|الجذر|الوزن|التقسيم|المناظر"
    r"|पिङ्गल|छन्द|पाणिनि|शिवसूत्र|प्रत्याहार|माधव|अन्त्यसंस्कार|परिमेय|श्रेणी|घातांक|संपीडन"
    r"|九章算术|方程|秦九韶|大衍|同余|祖冲之|密率|连分数|斗拱|摩擦|耗能|消元"
    r")",
    re.IGNORECASE,
)


class EpistemicRagError(ValueError):
    """Fail-closed structured error for the Hybrid Local Epistemic RAG Graph."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise EpistemicRagError(code, message)


def normalize_for_match(text: str) -> str:
    norm = "".join(ch for ch in unicodedata.normalize("NFKD", text) if not unicodedata.combining(ch))
    return norm.lower()


def scrub_host_paths(text: str) -> str:
    return _HOST_PATH_SCRUB_RE.sub("<local-path>", text)


def validate_privacy_guard(node_id: str, org: str, text_fields: Sequence[str]) -> None:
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
        f"forbidden host/private path in {node_id!r}",
    )
    require_ok(
        not any(_SECRET_RE.search(txt) for txt in all_texts),
        "PRIVACY_VIOLATION",
        f"secret token pattern detected in {node_id!r}",
    )


def parse_rational_str(raw: Any) -> Fraction:
    require_ok(isinstance(raw, str) and bool(_RATIONAL_RE.fullmatch(raw)), "INVALID_RATIONAL", f"bad rational: {raw!r}")
    num_s, den_s = raw.split("/")
    den = int(den_s)
    require_ok(den > 0, "ZERO_DENOMINATOR", f"denominator must be > 0 in {raw!r}")
    return Fraction(int(num_s), den)


def format_rational(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def extract_rag_fingerprints(text: str) -> tuple[list[str], list[str]]:
    """Deterministically extract canonical Law-5 operator_tags and obstruction_tags."""
    low = normalize_for_match(text)
    ops = [slug for slug, pats in _OP_PATTERNS if any(p in low for p in pats)]
    obs = [slug for slug, pats in _OBS_PATTERNS if any(p in low for p in pats)]
    return ops, obs


def detect_smuggle_signals(text: str) -> tuple[list[str], bool, bool]:
    """Inspect text for Law-5 anti-smuggling flags and formal mathematical operator evidence.

    Returns (smuggle_reasons, has_algebraic_conflict, has_formal_operator_evidence).
    """
    norm = normalize_for_match(text)
    reasons: list[str] = []
    has_conflict = False
    m_num = _BASE10_NUMEROLOGY_RE.search(norm)
    if m_num is not None and not _NEGATION_SPAN_RE.search(norm[max(0, m_num.start() - 40):m_num.end()]):
        reasons.append("BASE10_NUMEROLOGY")
        has_conflict = True
    for code, pat in _ALGEBRAIC_CONFLICT_PATTERNS:
        m_c = pat.search(norm)
        if m_c is not None and not _NEGATION_SPAN_RE.search(norm[max(0, m_c.start() - 40):m_c.end()]):
            reasons.append(code)
            has_conflict = True
    has_formal = bool(_FORMAL_OPERATOR_EVIDENCE_RE.search(norm))
    if _VAGUE_METAPHOR_RE.search(norm) and not has_formal:
        reasons.append("VAGUE_METAPHOR_PROSE")
    return reasons, has_conflict, has_formal


def classify_law5_gate(
    query_text: str,
    query_ops: frozenset[str],
    query_obs: frozenset[str],
    candidate: dict[str, Any],
    *,
    fts_rank: int | None,
    dense_sim_q: Fraction,
    ppr_q: Fraction,
    smuggle_info: tuple[list[str], bool, bool] | None = None,
) -> tuple[str, list[str]]:
    """Fail-closed Stage-3 Law-5 ANTI_SMUGGLE_GATE classifier."""
    require_ok(isinstance(query_ops, frozenset), "INVALID_TAG_SET", "query_ops must be frozenset")
    require_ok(isinstance(query_obs, frozenset), "INVALID_TAG_SET", "query_obs must be frozenset")
    require_ok(isinstance(candidate, dict), "INVALID_CANDIDATE", "candidate must be dict")

    reasons, _has_conflict, has_formal = smuggle_info if smuggle_info is not None else detect_smuggle_signals(query_text)
    cand_ops = frozenset(candidate.get("operator_tags", ()))
    cand_obs = frozenset(candidate.get("obstruction_tags", ()))
    shared_ops = sorted(query_ops & cand_ops)
    shared_obs = sorted(query_obs & cand_obs)

    if reasons:
        return "REJECTED_LEXICAL_SMUGGLE", reasons

    is_verified = int(candidate.get("is_verified_cert", 0)) == 1
    if shared_ops or shared_obs:
        if is_verified:
            return "EXACT_OPERATOR_VERIFIED", ["SHARED_EXACT_OPERATOR_CERTIFIED"]
        return "CANDIDATE_NEEDS_OPERATOR_PROOF", ["SHARED_TAG_UNVERIFIED_STUB"]

    if has_formal and (dense_sim_q >= Fraction(2, 5) or ppr_q >= Fraction(1, 50)):
        return "CANDIDATE_NEEDS_OPERATOR_PROOF", ["HIGH_CROSS_LINGUAL_OR_GRAPH_PROXIMITY"]

    if fts_rank is not None:
        return "REJECTED_LEXICAL_SMUGGLE", ["LEXICAL_OVERLAP_WITHOUT_OPERATOR"]
    return "REJECTED_LEXICAL_SMUGGLE", ["NO_SHARED_EXACT_OPERATOR"]


def validate_rag_node(node: Any) -> None:
    require_ok(isinstance(node, dict), "INVALID_NODE_TYPE", "node must be dict")
    require_ok(node.get("node_type") in VALID_NODE_TYPES, "INVALID_NODE_TYPE", f"unknown node_type {node.get('node_type')!r}")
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
    validate_privacy_guard(str(node.get("id", "")), str(node.get("org", "")), (title, summary, str(node.get("url", ""))))


def validate_rag_edge(edge: Any, valid_node_ids: frozenset[str]) -> None:
    require_ok(isinstance(edge, dict), "INVALID_EDGE_TYPE", "edge must be dict")
    src = edge.get("src")
    dst = edge.get("dst")
    etype = edge.get("edge_type")
    require_ok(etype in VALID_EDGE_TYPES, "INVALID_EDGE_TYPE", f"unknown edge_type {etype!r}")
    require_ok(isinstance(src, str) and src in valid_node_ids, "DANGLING_EDGE_SRC", f"unknown edge src {src!r}")
    require_ok(isinstance(dst, str) and dst in valid_node_ids, "DANGLING_EDGE_DST", f"unknown edge dst {dst!r}")
    require_ok(src != dst, "SELF_EDGE", f"self loop on {src!r}")
    wn = edge.get("weight_num")
    wd = edge.get("weight_den")
    require_ok(type(wn) is int and wn > 0, "INVALID_EDGE_WEIGHT", f"bad weight_num {wn!r}")
    require_ok(type(wd) is int and wd > 0, "INVALID_EDGE_WEIGHT", f"bad weight_den {wd!r}")


def compute_graph_sha256(nodes: Sequence[dict[str, Any]], edges: Sequence[dict[str, Any]], source_index_sha256: str) -> str:
    payload = {
        "schema_version": SCHEMA_VERSION,
        "source_index_sha256": source_index_sha256,
        "nodes": [
            {
                "id": n["id"],
                "node_type": n["node_type"],
                "org": n["org"],
                "title": n["title"],
                "operator_tags": n["operator_tags"],
                "obstruction_tags": n["obstruction_tags"],
                "is_verified_cert": n["is_verified_cert"],
            }
            for n in sorted(nodes, key=lambda x: x["id"])
        ],
        "edges": [
            [e["src"], e["dst"], e["edge_type"], e["weight_num"], e["weight_den"]]
            for e in sorted(edges, key=lambda x: (x["src"], x["dst"], x["edge_type"]))
        ],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def build_rag_graph_data(
    web_index_doc: dict[str, Any],
    *,
    built_utc: str | None = None,
) -> dict[str, Any]:
    """Transform EPISTEMIC_WEB_INDEX.json + T1-T7 traditions + Law-5 taxonomy into typed graph G=(V,E)."""
    require_ok(isinstance(web_index_doc, dict), "INVALID_INDEX_TYPE", "web_index_doc must be dict")
    raw_nodes = web_index_doc.get("nodes")
    require_ok(isinstance(raw_nodes, list) and len(raw_nodes) > 0, "EMPTY_INPUT_NODES", "web_index_doc.nodes must be non-empty")
    source_sha = web_index_doc.get("index_sha256")
    require_ok(
        isinstance(source_sha, str) and len(source_sha) == 64,
        "INVALID_SOURCE_SHA256",
        "web_index_doc.index_sha256 must be 64-hex str",
    )

    node_map: dict[str, dict[str, Any]] = {}
    edge_map: dict[tuple[str, str, str], dict[str, Any]] = {}

    def _put_node(n: dict[str, Any]) -> None:
        validate_rag_node(n)
        node_map[n["id"]] = n

    def _put_edge(src: str, dst: str, edge_type: str, weight: Fraction) -> None:
        if src == dst or src not in node_map or dst not in node_map:
            return
        key = (src, dst, edge_type)
        prev = edge_map.get(key)
        if prev is None or Fraction(prev["weight_num"], prev["weight_den"]) < weight:
            edge_map[key] = {
                "src": src,
                "dst": dst,
                "edge_type": edge_type,
                "weight_num": weight.numerator,
                "weight_den": weight.denominator,
            }

    # 1. Canonical exact_operator & obstruction concept hub nodes.
    for slug, sym, title, summary, _pats in OPERATOR_CATALOG:
        _put_node({
            "id": f"op:{slug}",
            "node_type": "exact_operator",
            "org": "law5_taxonomy",
            "title": f"[{sym}] {title}",
            "summary": summary,
            "url": "",
            "operator_tags": [slug],
            "obstruction_tags": [],
            "is_verified_cert": 1,
            "web_hit_count": 0,
        })

    for slug, title, summary, _pats in OBSTRUCTION_CATALOG:
        _put_node({
            "id": f"obs:{slug}",
            "node_type": "obstruction",
            "org": "law5_taxonomy",
            "title": title,
            "summary": summary,
            "url": "",
            "operator_tags": [],
            "obstruction_tags": [slug],
            "is_verified_cert": 1,
            "web_hit_count": 0,
        })

    # 2. Ingest all nodes from Track S141 EPISTEMIC_WEB_INDEX.json (with enriched W18/W19 tags).
    for item in raw_nodes:
        kind = str(item.get("kind", ""))
        require_ok(kind in KIND_TO_NODE_TYPE, "INVALID_NODE_KIND", f"unknown source kind {kind!r}")
        ntype = KIND_TO_NODE_TYPE[kind]
        nid = str(item.get("id", ""))
        title = scrub_host_paths(str(item.get("title", "")))
        summary = scrub_host_paths(str(item.get("summary", "")))
        ex_ops, ex_obs = extract_rag_fingerprints(f"{nid} {title}\n{summary}")
        ops = sorted(set(item.get("operator_tags", ())) | set(ex_ops))
        obs = sorted(set(item.get("obstruction_tags", ())) | set(ex_obs))
        is_cert = 1 if ntype in ("repo", "track", "primary_treatise", "hf_artifact") else 0
        _put_node({
            "id": nid,
            "node_type": ntype,
            "org": str(item.get("org", "")),
            "title": title,
            "summary": summary,
            "url": scrub_host_paths(str(item.get("url", ""))),
            "operator_tags": ops,
            "obstruction_tags": obs,
            "is_verified_cert": is_cert,
            "web_hit_count": int(item.get("web_hit_count", 0)),
        })

    # 3. Add T1-T7 verified global historical traditions & pure-Init Lean 4.36.0 bundles.
    for trad in GLOBAL_HISTORICAL_TRADITIONS:
        _put_node({
            "id": trad["id"],
            "node_type": trad["node_type"],
            "org": trad["org"],
            "title": trad["title"],
            "summary": trad["summary"],
            "url": trad["url"],
            "operator_tags": sorted(set(trad["operator_tags"])),
            "obstruction_tags": sorted(set(trad["obstruction_tags"])),
            "is_verified_cert": 1,
            "web_hit_count": len(trad["operator_tags"]) + len(trad["obstruction_tags"]),
        })

    for bundle in VERIFIED_LEAN_BUNDLES:
        _put_node({
            "id": bundle["id"],
            "node_type": bundle["node_type"],
            "org": bundle["org"],
            "title": bundle["title"],
            "summary": bundle["summary"],
            "url": bundle["url"],
            "operator_tags": sorted(set(bundle["operator_tags"])),
            "obstruction_tags": sorted(set(bundle["obstruction_tags"])),
            "is_verified_cert": 1,
            "web_hit_count": len(bundle["operator_tags"]) + len(bundle["obstruction_tags"]),
        })

    # 4. Build typed edges: PROVES_OPERATOR, OBSTRUCTS, SHARES_EXACT_INVARIANT, INTERPOSES_WITH, CITES_PRIMARY, FORKS_OR_DEPENDS.
    for nid, node in node_map.items():
        if node["node_type"] in ("exact_operator", "obstruction"):
            continue
        if node["node_type"] in ("repo", "track", "historical_tradition", "theorem_lean"):
            op_w = Fraction(2, 1)
        elif node["is_verified_cert"] == 1:
            op_w = Fraction(1, 1)
        else:
            op_w = Fraction(3, 4)
        for op in node["operator_tags"]:
            _put_edge(nid, f"op:{op}", "PROVES_OPERATOR", op_w)
            _put_edge(f"op:{op}", nid, "PROVES_OPERATOR", op_w)
        for ob in node["obstruction_tags"]:
            _put_edge(nid, f"obs:{ob}", "OBSTRUCTS", op_w)
            _put_edge(f"obs:{ob}", nid, "OBSTRUCTS", op_w)

        if node["node_type"] == "pr":
            m_pr = _PR_PARENT_RE.match(nid)
            if m_pr is not None:
                parent_repo = "repo:" + m_pr.group(1)
                _put_edge(nid, parent_repo, "FORKS_OR_DEPENDS", Fraction(1, 1))
                _put_edge(parent_repo, nid, "FORKS_OR_DEPENDS", Fraction(1, 2))
        if node["node_type"] == "primary_treatise":
            _put_edge("tradition:T1_islamicate_golden_age", nid, "CITES_PRIMARY", Fraction(1, 2))
            _put_edge(nid, "tradition:T1_islamicate_golden_age", "CITES_PRIMARY", Fraction(1, 1))

    for item in raw_nodes:
        src = str(item.get("id", ""))
        for conn in item.get("top_connections", ()):
            dst = str(conn.get("target_id", ""))
            score_q = parse_rational_str(conn.get("score_q"))
            bclass = str(conn.get("bridge_class", ""))
            etype = "INTERPOSES_WITH" if bclass == "HISTORICAL_INTERPOSITION" else "SHARES_EXACT_INVARIANT"
            _put_edge(src, dst, etype, score_q)

    for trad in GLOBAL_HISTORICAL_TRADITIONS:
        tid = trad["id"]
        for tgt in trad["bridge_targets"]:
            _put_edge(tid, tgt, "INTERPOSES_WITH", Fraction(1, 1))
            _put_edge(tgt, tid, "INTERPOSES_WITH", Fraction(1, 1))

    for bundle in VERIFIED_LEAN_BUNDLES:
        bid = bundle["id"]
        for tgt in bundle["cites"]:
            _put_edge(bid, tgt, "CITES_PRIMARY", Fraction(1, 1))
            _put_edge(tgt, bid, "CITES_PRIMARY", Fraction(1, 1))

    nodes_sorted = [node_map[k] for k in sorted(node_map)]
    edges_sorted = [edge_map[k] for k in sorted(edge_map)]
    valid_ids = frozenset(node_map)
    for edge in edges_sorted:
        validate_rag_edge(edge, valid_ids)

    graph_sha = compute_graph_sha256(nodes_sorted, edges_sorted, source_sha)
    return {
        "schema_version": SCHEMA_VERSION,
        "source_index_sha256": source_sha,
        "built_utc": built_utc or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "graph_sha256": graph_sha,
        "nodes": nodes_sorted,
        "edges": edges_sorted,
    }


def quantize_unit_vector_i16(values: Sequence[float]) -> tuple[int, ...]:
    """Quantize an L2-normalized embedding vector into signed int16 integers."""
    require_ok(len(values) > 0, "EMPTY_EMBEDDING", "embedding vector must be non-empty")
    out: list[int] = []
    for val in values:
        q = int(round(val * I16_SCALE))
        if q > 32767:
            q = 32767
        elif q < -32767:
            q = -32767
        out.append(q)
    require_ok(any(x != 0 for x in out), "ZERO_EMBEDDING", "quantized embedding norm must be non-zero")
    return tuple(out)


def pack_i16_vector(vec: Sequence[int]) -> bytes:
    require_ok(len(vec) > 0, "EMPTY_EMBEDDING", "vector cannot be empty")
    return struct.pack(f"<{len(vec)}h", *vec)


def unpack_i16_vector(blob: bytes, dim: int) -> tuple[int, ...]:
    require_ok(type(dim) is int and dim > 0, "INVALID_DIM", "embedding dim must be positive int")
    require_ok(isinstance(blob, (bytes, bytearray)) and len(blob) == 2 * dim, "CORRUPT_EMBEDDING", "blob length != 2*dim")
    return struct.unpack(f"<{dim}h", blob)


def cosine_i16_exact(a: Sequence[int], b: Sequence[int]) -> Fraction:
    """Exact pure-Fraction cosine proxy over quantized int16 unit vectors (zero floats)."""
    require_ok(len(a) > 0 and len(a) == len(b), "DIM_MISMATCH", "embedding vectors must have equal positive length")
    dot = sum(map(mul, a, b))
    denom = I16_SCALE * I16_SCALE
    if dot > denom:
        return Fraction(1, 1)
    if dot < -denom:
        return Fraction(-1, 1)
    return Fraction(dot, denom)


def fuse_rrf_exact(
    rankings: dict[str, Sequence[str]],
    weights: dict[str, int],
    *,
    k_rrf: int = RRF_K,
) -> list[tuple[str, Fraction]]:
    """Exact pure-Fraction Reciprocal Rank Fusion: sum_m w_m / (k_rrf + rank_m(v))."""
    require_ok(type(k_rrf) is int and k_rrf >= 1, "INVALID_RRF_K", "k_rrf must be int >= 1")
    scores: dict[str, Fraction] = {}
    for modality, ranked_ids in rankings.items():
        w = weights.get(modality, 0)
        if w <= 0:
            continue
        for pos, nid in enumerate(ranked_ids, start=1):
            scores[nid] = scores.get(nid, Fraction(0, 1)) + Fraction(w, k_rrf + pos)
    return sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))


def compute_ppr_2hop(
    adj: dict[str, list[tuple[str, int, int]]],
    seed_weights: dict[str, Fraction],
    *,
    top_k: int = 80,
    hop1_limit: int = 48,
) -> list[tuple[str, Fraction]]:
    """Exact fixed-point integer/Fraction 2-hop Personalized PageRank (zero floats).

    `adj[u]` holds `(v, weight_num, weight_den)` edges.
    Uses exact scaled integer accumulation (`PPR_SCALE = 1_000_000`) to avoid BigInt
    denominator blow-up while preserving 100% pure-integer determinism.
    """
    require_ok(type(top_k) is int and top_k >= 1, "INVALID_TOP_K", "top_k must be int >= 1")
    if not seed_weights:
        return []
    total_seed = sum(seed_weights.values(), Fraction(0, 1))
    require_ok(total_seed > 0, "INVALID_SEED_WEIGHTS", "seed weights must sum > 0")

    s_scaled: dict[str, int] = {}
    for nid, w in seed_weights.items():
        if w > 0:
            val = (w * PPR_SCALE) / total_seed
            s_scaled[nid] = val.numerator // val.denominator

    def _step(dist: dict[str, int]) -> dict[str, int]:
        nxt: dict[str, int] = {}
        for u, mass in dist.items():
            if mass <= 0:
                continue
            nbrs = adj.get(u)
            if not nbrs:
                continue
            w_scaled = [(v, (wn * 1024) // wd) for v, wn, wd in nbrs]
            tot_w = sum(w for _, w in w_scaled)
            if tot_w <= 0:
                continue
            for v, w in w_scaled:
                share = (mass * w) // tot_w
                if share > 0:
                    nxt[v] = nxt.get(v, 0) + share
        return nxt

    hop1 = _step(s_scaled)
    # Keep all operator/obstruction hubs + top active Hop-1 nodes for fast Hop-2 expansion.
    hop1_pruned: dict[str, int] = {}
    ranked_h1 = sorted(hop1.items(), key=lambda kv: (-kv[1], kv[0]))
    for idx, (nid, val) in enumerate(ranked_h1):
        if idx < hop1_limit or nid.startswith("op:") or nid.startswith("obs:"):
            hop1_pruned[nid] = val
    hop2 = _step(hop1_pruned)

    combined: dict[str, int] = {}
    for nid, val in s_scaled.items():
        combined[nid] = combined.get(nid, 0) + (3 * val) // 10
    for nid, val in hop1.items():
        combined[nid] = combined.get(nid, 0) + (7 * val) // 20
    for nid, val in hop2.items():
        combined[nid] = combined.get(nid, 0) + (7 * val) // 20

    ordered = sorted(combined.items(), key=lambda kv: (-kv[1], kv[0]))
    return [(nid, Fraction(val, PPR_SCALE)) for nid, val in ordered[:top_k] if val > 0]


@contextmanager
def _db_flock(parent_dir: Path) -> Iterator[None]:
    parent_dir.mkdir(parents=True, exist_ok=True)
    lock_path = parent_dir / ".epistemic_rag_sqlite.lock"
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        finally:
            os.close(fd)


def write_rag_sqlite(
    graph_data: dict[str, Any],
    db_path: Path,
    *,
    dense_model: str = "none",
    dense_dim: int = 0,
    dense_vectors: dict[str, tuple[int, ...]] | None = None,
) -> None:
    """Flock-safe atomic build of cartography/epistemic_rag.sqlite."""
    nodes = graph_data["nodes"]
    edges = graph_data["edges"]
    db_path.parent.mkdir(parents=True, exist_ok=True)
    with _db_flock(db_path.parent):
        tmp_path = db_path.parent / f".{db_path.name}.{os.getpid()}.{secrets.token_hex(6)}.tmp"
        try:
            conn = sqlite3.connect(str(tmp_path))
            try:
                conn.executescript(
                    """
                    PRAGMA journal_mode=OFF;
                    PRAGMA synchronous=OFF;
                    CREATE TABLE meta (
                        key TEXT PRIMARY KEY,
                        value TEXT NOT NULL
                    );
                    CREATE TABLE nodes (
                        id TEXT PRIMARY KEY,
                        node_type TEXT NOT NULL,
                        org TEXT NOT NULL,
                        title TEXT NOT NULL,
                        summary TEXT NOT NULL,
                        url TEXT NOT NULL,
                        operator_tags_json TEXT NOT NULL,
                        obstruction_tags_json TEXT NOT NULL,
                        is_verified_cert INTEGER NOT NULL,
                        web_hit_count INTEGER NOT NULL
                    );
                    CREATE TABLE edges (
                        src TEXT NOT NULL,
                        dst TEXT NOT NULL,
                        edge_type TEXT NOT NULL,
                        weight_num INTEGER NOT NULL,
                        weight_den INTEGER NOT NULL,
                        PRIMARY KEY (src, dst, edge_type)
                    );
                    CREATE INDEX idx_edges_src ON edges(src);
                    CREATE INDEX idx_edges_dst ON edges(dst);
                    CREATE VIRTUAL TABLE fts_chunks USING fts5(
                        node_id UNINDEXED,
                        title,
                        summary,
                        tags_text,
                        tokenize='unicode61'
                    );
                    CREATE TABLE dense_embeddings (
                        node_id TEXT PRIMARY KEY,
                        model_name TEXT NOT NULL,
                        dim INTEGER NOT NULL,
                        vec_i16 BLOB NOT NULL
                    );
                    """
                )
                meta_rows = [
                    ("schema_version", graph_data["schema_version"]),
                    ("source_index_sha256", graph_data["source_index_sha256"]),
                    ("built_utc", graph_data["built_utc"]),
                    ("graph_sha256", graph_data["graph_sha256"]),
                    ("dense_model", dense_model),
                    ("dense_dim", str(dense_dim)),
                ]
                conn.executemany("INSERT INTO meta(key, value) VALUES (?, ?)", meta_rows)

                node_rows = []
                fts_rows = []
                for n in nodes:
                    ops_j = json.dumps(n["operator_tags"], separators=(",", ":"))
                    obs_j = json.dumps(n["obstruction_tags"], separators=(",", ":"))
                    node_rows.append((
                        n["id"], n["node_type"], n["org"], n["title"], n["summary"],
                        n["url"], ops_j, obs_j, int(n["is_verified_cert"]), int(n["web_hit_count"]),
                    ))
                    tags_text = " ".join(n["operator_tags"] + n["obstruction_tags"]).replace("_", " ")
                    fts_rows.append((n["id"], n["title"], n["summary"], tags_text))
                conn.executemany(
                    "INSERT INTO nodes VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    node_rows,
                )
                conn.executemany(
                    "INSERT INTO fts_chunks(node_id, title, summary, tags_text) VALUES (?, ?, ?, ?)",
                    fts_rows,
                )
                conn.executemany(
                    "INSERT INTO edges VALUES (?, ?, ?, ?, ?)",
                    [(e["src"], e["dst"], e["edge_type"], e["weight_num"], e["weight_den"]) for e in edges],
                )
                if dense_vectors:
                    emb_rows = [
                        (nid, dense_model, dense_dim, pack_i16_vector(vec))
                        for nid, vec in sorted(dense_vectors.items())
                    ]
                    conn.executemany("INSERT INTO dense_embeddings VALUES (?, ?, ?, ?)", emb_rows)
                conn.commit()
            finally:
                conn.close()
            os.replace(str(tmp_path), str(db_path))
        except Exception:
            try:
                tmp_path.unlink()
            except OSError:
                pass
            raise


def verify_rag_sqlite(db_path: Path) -> dict[str, Any]:
    """Fail-closed pure-stdlib R1-R5 verifier for cartography/epistemic_rag.sqlite."""
    require_ok(db_path.is_file(), "DB_NOT_FOUND", f"sqlite db missing: {db_path.name}")
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
        require_ok(
            meta.get("schema_version") == SCHEMA_VERSION,
            "INVALID_SCHEMA_VERSION",
            f"bad schema_version: {meta.get('schema_version')!r}",
        )
        source_sha = meta.get("source_index_sha256", "")
        require_ok(len(source_sha) == 64, "INVALID_SOURCE_SHA256", "source_index_sha256 must be 64-hex")
        stored_sha = meta.get("graph_sha256", "")
        require_ok(len(stored_sha) == 64, "INVALID_GRAPH_SHA256", "graph_sha256 must be 64-hex")

        nodes: list[dict[str, Any]] = []
        type_counts: dict[str, int] = {}
        for row in conn.execute(
            "SELECT id, node_type, org, title, summary, url, operator_tags_json, obstruction_tags_json, "
            "is_verified_cert, web_hit_count FROM nodes ORDER BY id"
        ):
            node = {
                "id": row[0],
                "node_type": row[1],
                "org": row[2],
                "title": row[3],
                "summary": row[4],
                "url": row[5],
                "operator_tags": json.loads(row[6]),
                "obstruction_tags": json.loads(row[7]),
                "is_verified_cert": row[8],
                "web_hit_count": row[9],
            }
            validate_rag_node(node)
            nodes.append(node)
            type_counts[node["node_type"]] = type_counts.get(node["node_type"], 0) + 1

        require_ok(len(nodes) > 0, "EMPTY_GRAPH", "graph nodes table must be non-empty")
        valid_ids = frozenset(n["id"] for n in nodes)

        edges: list[dict[str, Any]] = []
        edge_counts: dict[str, int] = {}
        for row in conn.execute("SELECT src, dst, edge_type, weight_num, weight_den FROM edges ORDER BY src, dst, edge_type"):
            edge = {
                "src": row[0],
                "dst": row[1],
                "edge_type": row[2],
                "weight_num": row[3],
                "weight_den": row[4],
            }
            validate_rag_edge(edge, valid_ids)
            edges.append(edge)
            edge_counts[edge["edge_type"]] = edge_counts.get(edge["edge_type"], 0) + 1

        fts_count = int(conn.execute("SELECT COUNT(*) FROM fts_chunks").fetchone()[0])
        require_ok(fts_count == len(nodes), "FTS_COUNT_MISMATCH", f"fts_chunks={fts_count} != nodes={len(nodes)}")

        recomputed_sha = compute_graph_sha256(nodes, edges, source_sha)
        require_ok(recomputed_sha == stored_sha, "GRAPH_SHA256_MISMATCH", f"expected {stored_sha}, got {recomputed_sha}")

        dense_dim = int(meta.get("dense_dim", "0"))
        dense_count = 0
        for nid, _mname, dim, blob in conn.execute("SELECT node_id, model_name, dim, vec_i16 FROM dense_embeddings"):
            require_ok(nid in valid_ids, "DANGLING_EMBEDDING", f"embedding for unknown node {nid!r}")
            require_ok(dim == dense_dim, "INVALID_DIM", f"embedding dim mismatch on {nid!r}")
            vec = unpack_i16_vector(blob, dim)
            require_ok(any(x != 0 for x in vec), "ZERO_EMBEDDING", f"zero embedding on {nid!r}")
            dense_count += 1

        return {
            "verified": True,
            "schema_version": SCHEMA_VERSION,
            "source_index_sha256": source_sha,
            "graph_sha256": stored_sha,
            "node_count": len(nodes),
            "edge_count": len(edges),
            "node_type_counts": dict(sorted(type_counts.items())),
            "edge_type_counts": dict(sorted(edge_counts.items())),
            "dense_model": meta.get("dense_model", "none"),
            "dense_dim": dense_dim,
            "dense_vector_count": dense_count,
        }
    finally:
        conn.close()


def _build_fts_match_expr(query_text: str) -> str:
    tokens = _FTS_TOKEN_RE.findall(query_text)
    cleaned: list[str] = []
    seen: set[str] = set()
    for tok in tokens:
        low = tok.lower()
        if len(low) >= 2 and low not in ("and", "or", "not", "near") and low not in seen:
            seen.add(low)
            cleaned.append(f'"{low}"')
            if len(cleaned) >= 32:
                break
    return " OR ".join(cleaned)


def search_fts5(conn: sqlite3.Connection, query_text: str, *, limit: int = 80) -> list[str]:
    expr = _build_fts_match_expr(query_text)
    if not expr:
        return []
    rows = conn.execute(
        "SELECT node_id FROM fts_chunks WHERE fts_chunks MATCH ? ORDER BY bm25(fts_chunks), node_id LIMIT ?",
        (expr, limit),
    ).fetchall()
    return [str(r[0]) for r in rows]


def search_dense_i16(
    conn: sqlite3.Connection,
    query_vec: Sequence[int],
    *,
    limit: int = 80,
) -> tuple[list[str], dict[str, Fraction]]:
    dim = len(query_vec)
    scored: list[tuple[int, str]] = []
    for nid, row_dim, blob in conn.execute("SELECT node_id, dim, vec_i16 FROM dense_embeddings"):
        if row_dim != dim:
            continue
        vec = unpack_i16_vector(blob, dim)
        dot = sum(map(mul, query_vec, vec))
        scored.append((dot, str(nid)))
    scored.sort(key=lambda item: (-item[0], item[1]))
    denom = I16_SCALE * I16_SCALE
    ranked_ids = [nid for _, nid in scored[:limit]]
    sim_map = {nid: Fraction(max(-denom, min(denom, dot)), denom) for dot, nid in scored[:limit]}
    return ranked_ids, sim_map


def encode_texts_local(
    texts: Sequence[str],
    backend: str,
    *,
    is_query: bool = False,
) -> tuple[int, list[tuple[int, ...]]]:
    """Optional Stage-2 100%-local dense encoder (lazy-imports torch & transformers)."""
    require_ok(backend in DENSE_BACKEND_MODELS, "INVALID_DENSE_BACKEND", f"unknown dense backend {backend!r}")
    model_id = DENSE_BACKEND_MODELS[backend]
    torch = importlib.import_module("torch")
    transformers = importlib.import_module("transformers")
    tok = transformers.AutoTokenizer.from_pretrained(model_id)
    mdl = transformers.AutoModel.from_pretrained(model_id)
    mdl.eval()
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token

    prefix = ("query: " if is_query else "passage: ") if backend == "multilingual-e5-small" else ""
    prepared = [prefix + t for t in texts]
    vectors: list[tuple[int, ...]] = []
    batch_size = 32
    dim = 0
    with torch.no_grad():
        for start in range(0, len(prepared), batch_size):
            batch = prepared[start:start + batch_size]
            enc = tok(batch, padding=True, truncation=True, max_length=160, return_tensors="pt")
            out = mdl(**enc).last_hidden_state
            mask = enc["attention_mask"].unsqueeze(-1).float()
            pooled = (out * mask).sum(dim=1) / mask.sum(dim=1).clamp(min=1e-9)
            normed = torch.nn.functional.normalize(pooled, p=2, dim=1)
            dim = int(normed.shape[1])
            for row in normed.tolist():
                vectors.append(quantize_unit_vector_i16(row))
    return dim, vectors


def _load_nodes_and_adj(conn: sqlite3.Connection) -> tuple[dict[str, dict[str, Any]], dict[str, list[tuple[str, int, int]]]]:
    nodes: dict[str, dict[str, Any]] = {}
    for row in conn.execute(
        "SELECT id, node_type, org, title, summary, url, operator_tags_json, obstruction_tags_json, "
        "is_verified_cert, web_hit_count FROM nodes"
    ):
        nodes[row[0]] = {
            "id": row[0],
            "node_type": row[1],
            "org": row[2],
            "title": row[3],
            "summary": row[4],
            "url": row[5],
            "operator_tags": json.loads(row[6]),
            "obstruction_tags": json.loads(row[7]),
            "is_verified_cert": int(row[8]),
            "web_hit_count": int(row[9]),
        }
    adj: dict[str, list[tuple[str, int, int]]] = {}
    for src, dst, _etype, wn, wd in conn.execute("SELECT src, dst, edge_type, weight_num, weight_den FROM edges"):
        adj.setdefault(src, []).append((dst, int(wn), int(wd)))
    return nodes, adj


def query_rag_sqlite(
    db_path: Path,
    query_text: str,
    *,
    mode: str = "hybrid",
    top_k: int = 12,
    query_vec: Sequence[int] | None = None,
    verify_operators: bool = True,
    exclude_taxonomy_nodes: bool = True,
) -> dict[str, Any]:
    """Execute 2-Stage Hybrid Local RAG Graph + Stage-3 Law-5 Anti-Smuggle Gate."""
    require_ok(db_path.is_file(), "DB_NOT_FOUND", f"sqlite db missing: {db_path.name}")
    require_ok(isinstance(query_text, str) and len(query_text.strip()) > 0, "EMPTY_QUERY", "query_text must be non-empty")
    require_ok(mode in VALID_MODES, "INVALID_MODE", f"unknown mode {mode!r}")
    require_ok(type(top_k) is int and top_k >= 1, "INVALID_TOP_K", "top_k must be int >= 1")

    t0_ns = time.monotonic_ns()
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
        nodes, adj = _load_nodes_and_adj(conn)

        q_ops_list, q_obs_list = extract_rag_fingerprints(query_text)
        q_ops = frozenset(q_ops_list)
        q_obs = frozenset(q_obs_list)

        fts_ids = search_fts5(conn, query_text, limit=80)
        fts_rank_map = {nid: idx for idx, nid in enumerate(fts_ids, start=1)}

        dense_ids: list[str] = []
        dense_sim_map: dict[str, Fraction] = {}
        if query_vec is not None and mode in ("hybrid", "dense"):
            dense_ids, dense_sim_map = search_dense_i16(conn, query_vec, limit=80)

        # Build PPR seed distribution from extracted Law-5 operators/obstructions + Stage-1/2 top hits.
        seed_weights: dict[str, Fraction] = {}
        for op in q_ops_list:
            oid = f"op:{op}"
            if oid in nodes:
                seed_weights[oid] = seed_weights.get(oid, Fraction(0, 1)) + Fraction(3, 1)
        for ob in q_obs_list:
            oid = f"obs:{ob}"
            if oid in nodes:
                seed_weights[oid] = seed_weights.get(oid, Fraction(0, 1)) + Fraction(3, 1)
        for pos, nid in enumerate(fts_ids[:10], start=1):
            seed_weights[nid] = seed_weights.get(nid, Fraction(0, 1)) + Fraction(1, pos)
        for pos, nid in enumerate(dense_ids[:12], start=1):
            seed_weights[nid] = seed_weights.get(nid, Fraction(0, 1)) + Fraction(1, pos)

        ppr_ranked = compute_ppr_2hop(adj, seed_weights, top_k=100) if mode in ("hybrid", "stage1") else []
        ppr_ids = [nid for nid, _ in ppr_ranked]
        ppr_map = dict(ppr_ranked)

        if mode == "bm25":
            fused = [(nid, Fraction(1, RRF_K + pos)) for pos, nid in enumerate(fts_ids, start=1)]
        elif mode == "dense":
            fused = [(nid, dense_sim_map.get(nid, Fraction(0, 1))) for nid in dense_ids]
        elif mode == "stage1":
            fused = fuse_rrf_exact({"fts": fts_ids, "ppr": ppr_ids}, {"fts": 1, "ppr": 4})
        else:
            fused = fuse_rrf_exact(
                {"fts": fts_ids, "dense": dense_ids, "ppr": ppr_ids},
                {"fts": 1, "dense": 2, "ppr": 4},
            )

        smuggle_info = detect_smuggle_signals(query_text)
        smuggle_reasons, has_conflict, has_formal = smuggle_info
        verified_hits: list[dict[str, Any]] = []
        candidate_hits: list[dict[str, Any]] = []
        rejected_hits: list[dict[str, Any]] = []
        all_ranked: list[dict[str, Any]] = []

        for nid, fused_q in fused:
            node = nodes.get(nid)
            if node is None:
                continue
            if exclude_taxonomy_nodes and node["node_type"] in ("exact_operator", "obstruction"):
                continue
            d_sim = dense_sim_map.get(nid, Fraction(0, 1))
            p_q = ppr_map.get(nid, Fraction(0, 1))
            gate_label, gate_reasons = classify_law5_gate(
                query_text, q_ops, q_obs, node,
                fts_rank=fts_rank_map.get(nid),
                dense_sim_q=d_sim,
                ppr_q=p_q,
                smuggle_info=smuggle_info,
            )
            entry = {
                "id": nid,
                "node_type": node["node_type"],
                "org": node["org"],
                "title": node["title"],
                "rrf_score_q": format_rational(fused_q),
                "ppr_score_q": format_rational(p_q),
                "dense_sim_q": format_rational(d_sim),
                "fts_rank": fts_rank_map.get(nid),
                "shared_operators": sorted(q_ops & frozenset(node["operator_tags"])),
                "shared_obstructions": sorted(q_obs & frozenset(node["obstruction_tags"])),
                "gate_status": gate_label,
                "gate_reasons": gate_reasons,
            }
            if len(all_ranked) < top_k:
                all_ranked.append(entry)
            if gate_label == "EXACT_OPERATOR_VERIFIED":
                if len(verified_hits) < top_k:
                    verified_hits.append(entry)
            elif gate_label == "CANDIDATE_NEEDS_OPERATOR_PROOF":
                if len(candidate_hits) < top_k:
                    candidate_hits.append(entry)
            else:
                if len(rejected_hits) < top_k:
                    rejected_hits.append(entry)

        elapsed_us = (time.monotonic_ns() - t0_ns) // 1000
        return {
            "schema_version": SCHEMA_VERSION,
            "graph_sha256": meta.get("graph_sha256", ""),
            "mode": mode,
            "dense_active": len(dense_ids) > 0,
            "verify_operators": verify_operators,
            "query_preview": scrub_host_paths(query_text.strip())[:180],
            "extracted_operators": q_ops_list,
            "extracted_obstructions": q_obs_list,
            "query_smuggle_flags": smuggle_reasons,
            "query_has_algebraic_conflict": has_conflict,
            "query_has_formal_evidence": has_formal,
            "elapsed_us": elapsed_us,
            "hits": (verified_hits + candidate_hits)[:top_k] if verify_operators else all_ranked,
            "verified_hits": verified_hits,
            "candidates_needing_proof": candidate_hits,
            "rejected_smuggles": rejected_hits,
        }
    finally:
        conn.close()


def _node_embedding_card(node: dict[str, Any]) -> str:
    tags = ", ".join(node["operator_tags"] + node["obstruction_tags"]).replace("_", " ")
    return f"{node['title']}. {node['summary']}. Operators: {tags}"[:512]


def main(argv: Sequence[str] | None = None) -> int:
    default_exp_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Aletheia 2-Stage Hybrid Local RAG Graph (Track S146)")
    parser.add_argument("--build", action="store_true", help="Build cartography/epistemic_rag.sqlite from EPISTEMIC_WEB_INDEX.json")
    parser.add_argument("--verify", action="store_true", help="Fail-closed pure-stdlib R1-R5 verify of epistemic_rag.sqlite")
    parser.add_argument("--query", default=None, help="Run Hybrid RAG query string")
    parser.add_argument("--interpose", nargs="?", const="__INLINE__", default=None, help="Interpose portal file (or inline --text/--file)")
    parser.add_argument("--title", default="", help="Optional title for --interpose")
    parser.add_argument("--text", default="", help="Optional inline text for --interpose")
    parser.add_argument("--file", default=None, help="Optional file path for --interpose")
    parser.add_argument("--mode", default="stage1", choices=sorted(VALID_MODES), help="Retrieval mode (default stage1 pure-stdlib)")
    parser.add_argument("--dense-backend", default="none", choices=["none"] + sorted(DENSE_BACKEND_MODELS), help="Optional local dense encoder")
    parser.add_argument("--verify-operators", action="store_true", help="Enforce Stage-3 Law-5 ANTI_SMUGGLE_GATE filtering on hits")
    parser.add_argument("--top-k", type=int, default=12, help="Max returned hits (default 12)")
    parser.add_argument("--expedition-root", default=str(default_exp_root))
    parser.add_argument("--index-json", default=None)
    parser.add_argument("--db-path", default=None)
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    args = parser.parse_args(argv)

    exp_root = Path(args.expedition_root)
    idx_json = Path(args.index_json) if args.index_json else (exp_root / "cartography" / "EPISTEMIC_WEB_INDEX.json")
    db_path = Path(args.db_path) if args.db_path else (exp_root / "cartography" / "epistemic_rag.sqlite")

    try:
        require_ok(
            args.build or args.verify or (args.query is not None) or (args.interpose is not None),
            "NO_ACTION_SPECIFIED",
            "specify one of --build, --verify, --query, or --interpose",
        )
        if args.build:
            require_ok(idx_json.is_file(), "INDEX_NOT_FOUND", f"missing source index: {idx_json.name}")
            web_doc = json.loads(idx_json.read_text(encoding="utf-8"))
            graph_data = build_rag_graph_data(web_doc)
            dense_dim = 0
            dense_vecs: dict[str, tuple[int, ...]] | None = None
            if args.dense_backend != "none":
                cards = [_node_embedding_card(n) for n in graph_data["nodes"]]
                dense_dim, vec_list = encode_texts_local(cards, args.dense_backend, is_query=False)
                dense_vecs = {n["id"]: v for n, v in zip(graph_data["nodes"], vec_list)}
            write_rag_sqlite(
                graph_data,
                db_path,
                dense_model=args.dense_backend,
                dense_dim=dense_dim,
                dense_vectors=dense_vecs,
            )
            result = verify_rag_sqlite(db_path)
        elif args.verify:
            result = verify_rag_sqlite(db_path)
        else:
            if args.query is not None:
                q_text = str(args.query)
            else:
                parts: list[str] = []
                if args.title:
                    parts.append(str(args.title))
                if args.text:
                    parts.append(str(args.text))
                fpath_s = args.file if args.file else (args.interpose if args.interpose != "__INLINE__" else None)
                if fpath_s:
                    fpath = Path(fpath_s)
                    require_ok(fpath.is_file(), "INTERPOSE_FILE_NOT_FOUND", f"file not found: {fpath.name}")
                    parts.append(fpath.read_text(encoding="utf-8", errors="replace"))
                q_text = "\n".join(parts).strip()

            q_vec: tuple[int, ...] | None = None
            eff_mode = args.mode
            if args.dense_backend != "none":
                _, vecs = encode_texts_local([q_text[:1024]], args.dense_backend, is_query=True)
                q_vec = vecs[0]
                if eff_mode == "stage1":
                    eff_mode = "hybrid"
            result = query_rag_sqlite(
                db_path,
                q_text,
                mode=eff_mode,
                top_k=args.top_k,
                query_vec=q_vec,
                verify_operators=True if args.verify_operators or args.interpose is not None else False,
            )
    except EpistemicRagError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2

    sys.stdout.write(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
