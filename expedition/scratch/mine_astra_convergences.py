#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Full-corpus programmatic extractor across all FINDINGS_ASTRA_*.md receipts
and Foundation-0/ground0 ledger.json (K-11 Anti-Skim: zero skimming, stdlib-only).

Runs cleanly under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

SCRATCH_DIR = Path(__file__).resolve().parent
LOCAL_ASTRA_ROOT = SCRATCH_DIR.parent.parent
GROUND0_LEDGER = LOCAL_ASTRA_ROOT / "astra-w12a-ground0-lean7" / "ledger.json"

RE_GITHUB_REPO = re.compile(
    r"https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)"
)
RE_ORG_SLASH_REPO = re.compile(
    r"\b((?:Foundation-0|aska-physical|Moissanite-Labs|siliconcordat|Proven-Commons|ahrazzle)/[A-Za-z0-9_.-]+)\b"
)
RE_WAVE_CODE = re.compile(r"FINDINGS_ASTRA_([MW]\d+[A-Z]?)_(.+?)(?:_DEC\d+)?\.md$")

# Category detectors (applied line-by-line across 100% of every receipt)
RE_SELF_TIGHTEN = re.compile(
    r"(?:counterexample|self[- ]?tighten|overclaim|tighten|retract|regression|"
    r"worsen|false positive|not sufficient|permits false|refut|unconditional|"
    r"strictly worse|failed|failure|broken|revers|sign[- ]?flip|negative weight|"
    r"negative dot|exceeds|violat|contradict|breaks|collaps|singular|indefinite|"
    r"non[- ]?monoton|instabilit|oscillat|ghost|defect|spurious|bias(?:ed)?|"
    r"drift|mismatch|loss of|suboptimal|kink|obstruction)",
    re.IGNORECASE,
)

RE_OBSTRUCTION = re.compile(
    r"(?:obstruction|impossib|barrier|no rational|gerzon|welch|singular|"
    r"indefinite|rank[- ]?collaps|positivity|negative|sign[- ]?flip|revers|"
    r"non[- ]?commut|non[- ]?assoc|chiral|parity|holonomy|defect|frustrat|"
    r"incompatib|nullspace|kernel|zero[- ]?divisor|unsolv|undecid|cycle|"
    r"alias|aliasing|nyquist|gibbs|runge|cfl|stiff|cond|ill[- ]?cond|"
    r"eigenvalue|pivot|unbounded|diverge|blow[- ]?up|deadlock|bubble|"
    r"collision|threshold fail|not positive|non[- ]?psd|non[- ]?convex|"
    r"integrality|diophantine|cohomolog|sheaf|topolog|monodromy|knot|braid)",
    re.IGNORECASE,
)

RE_FP_BREAKDOWN = re.compile(
    r"(?:binary16|binary32|binary64|ieee[- ]?754|ieee\b|fp16|fp32|fp64|bf16|"
    r"fp8|fp4|nvfp4|e4m3|e5m2|ulp|nan\b|inf\b|overflow|underflow|subnormal|"
    r"catastrophic|cancel(?:lation)?|kahan|rtne|round(?:ing)?|mantissa|"
    r"float(?:32|64)?|precision loss|drifting output|support flip|"
    r"unit[- ]?loss|sign flip in float|misclassif|clamp)",
    re.IGNORECASE,
)

RE_SYMMETRY_CONSERVATION = re.compile(
    r"(?:duality|dual\b|symmetr|invari|conserv|positiv|psd\b|schur\b|gram\b|"
    r"cholesky|krein|sylvester|lagrang|hamilton|symplectic|parseval|plancherel|"
    r"noether|orthogonal|unitary|gauge|monoid|semigroup|identity|residual 0|"
    r"residual zero|congruence|reciprocity|tellegen|kirchhoff|hodge|stokes|"
    r"farkas|kkt\b|macwilliams|delsarte|young|clebsch|runge[- ]?lenz|so\(4\)|"
    r"lorentz|braid|garside|ehrhart|pick|birkhoff|dilworth|max[- ]?flow|"
    r"min[- ]?cut|chebyshev|legendre|laguerre|jacobi|euler|pentagonal|"
    r"newton[- ]?girard|frobenius|berlekamp|pocklington|lucas[- ]?lehmer|"
    r"butcher|fokker[- ]?planck|fluctuation[- ]?dissipation|desargues|pappus|"
    r"planck|wien|stefan|virial|mayer|clausius|kdv|lax pair|commutator|"
    r"boltzmann|chapman[- ]?enskog|beltrami|bernoulli|navier|poiseuille|"
    r"sturm|smith|hermite|tutte|chromatic|sylow|burnside|bloch|bent|"
    r"cooley[- ]?tukey|ntt\b|crt\b|chinese remainder|mobius|dirichlet|"
    r"bell\b|npa\b|chsh|tsirelson|entropy|landauer|shannon|gibbs|carnot|"
    r"fresnel|mueller|stokes|snell|fraunhofer|diffraction)",
    re.IGNORECASE,
)

RE_AVX512_LINE = re.compile(
    r"(?:avx[- ]?512f?|avx2|scalar|speedup|ns/|µs|us/|cycles/|throughput)",
    re.IGNORECASE,
)
RE_SPEEDUP_AVX512 = re.compile(
    r"AVX-?512F?[^|;.\n]{0,65}?\(?([0-9]+(?:\.[0-9]+)?)[×x](?!\s*Python)\)?",
    re.IGNORECASE,
)
RE_SPEEDUP_AVX512_SCALAR = re.compile(
    r"AVX-?512F?[^|;.\n]{0,80}?([0-9]+(?:\.[0-9]+)?)[×x]\s*(?:scalar|over scalar)",
    re.IGNORECASE,
)
RE_SPEEDUP_AVX2 = re.compile(
    r"AVX2[^|;.\n]{0,65}?\(?([0-9]+(?:\.[0-9]+)?)[×x](?!\s*Python)\)?",
    re.IGNORECASE,
)
RE_SPEEDUP_AVX2_SCALAR = re.compile(
    r"AVX2[^|;.\n]{0,80}?([0-9]+(?:\.[0-9]+)?)[×x]\s*(?:scalar|over scalar)",
    re.IGNORECASE,
)
RE_GENERIC_SPEEDUP = re.compile(r"([0-9]+(?:\.[0-9]+)?)[×x]\b")

# Domain-invariant structural operator tags (domain-stripped!)
STRUCTURAL_MOTIFS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "psd_schur_cholesky_positivity_cone",
        re.compile(
            r"(?:psd|positive[- ]?(?:semi)?definite|cholesky|schur|gram\b|"
            r"hessian|sylvester|krein|inertia|pivot|indefinite|damping|"
            r"covarian|correlation|npa|moment matrix|hankel|toeplitz|"
            r"stieltjes|bochner|mueller|density matrix|positivity)",
            re.IGNORECASE,
        ),
    ),
    (
        "signed_weight_quadrature_cfl_positivity_barrier",
        re.compile(
            r"(?:negative weight|newton[- ]?cotes|runge[- ]?kutta|butcher|"
            r"stability function|a[- ]?stab|l[- ]?stab|cfl|step[- ]?size|"
            r"positivity[- ]?preserv|fokker[- ]?planck|ssp|tvd|monotonic|"
            r"crank[- ]?nicolson|oscillat|diffusion.*schedule|noise schedule|"
            r"ddim|ddpm|euler.*step|time[- ]?step|stability boundary)",
            re.IGNORECASE,
        ),
    ),
    (
        "discrete_lattice_rounding_integrality_gap",
        re.compile(
            r"(?:quantiz|int4|fp4|nvfp4|fp8|e4m3|e5m2|bitnet|ternary|awq|"
            r"gptq|smoothquant|rtne|round|lattice|polytope|ehrhart|pick|"
            r"reeve|smith normal|hermite normal|integer|diophantine|"
            r"grid|rounding error|realized regression|kink|tie|midpoint)",
            re.IGNORECASE,
        ),
    ),
    (
        "non_associative_fp_cancellation_and_order_drift",
        re.compile(
            r"(?:binary16|binary32|binary64|kahan|cancel|drifting|order|"
            r"accumulat|reduction|associativ|ring attention|flash|online softmax|"
            r"logsumexp|split[- ]?k|microbatch|gradient accumulation|"
            r"pairwise|compensated|conditioning|kappa|κ|ulp|nan\b|overflow)",
            re.IGNORECASE,
        ),
    ),
    (
        "non_commutative_gauge_and_operator_absorption",
        re.compile(
            r"(?:commutat|non[- ]?commut|rope|mla|absorb|absorption|gauge|"
            r"canonical|unitary|orthogonal|symplectic|braid|garside|lax pair|"
            r"baker[- ]?campbell|lie|su\(2\)|so\(4\)|runge[- ]?lenz|lorentz|"
            r"rapidity|clebsch|angular|spin|pauli|clifford|rotation|hadamard|"
            r"cayley|newton[- ]?schulz|muon|procrustes|smoothquant.*migrat|"
            r"diagonal.*identit|scale.*migrat|weight.*merge|lora.*merge)",
            re.IGNORECASE,
        ),
    ),
    (
        "spectral_orthogonality_parseval_coherence_tight_frame",
        re.compile(
            r"(?:parseval|plancherel|dft|fft|cooley[- ]?tukey|ntt|fourier|"
            r"walsh|hadamard|bent|welch|gerzon|etf|tight frame|coherence|"
            r"superposition|sae|jumprelu|omp|basis pursuit|restricted isometry|"
            r"chebyshev|legendre|laguerre|jacobi|orthogonal polynomial|"
            r"bloch|dispersion|waveguide|diffraction|fraunhofer|multipole|"
            r"spectral|eigen|singular value|galore|low[- ]?rank)",
            re.IGNORECASE,
        ),
    ),
    (
        "duality_conservation_and_tellegen_hodge_orthogonality",
        re.compile(
            r"(?:dual|duality|tellegen|kirchhoff|hodge|exterior calculus|"
            r"max[- ]?flow|min[- ]?cut|farkas|kkt|lagrangian|macwilliams|"
            r"delsarte|lp bound|primal|birkhoff|dilworth|percolation|"
            r"bond[- ]?site|stoichiometry|gibbs|clausius|virial|mayer|"
            r"fluctuation[- ]?dissipation|einstein relation|detailed balance|"
            r"conservation|noether|energy|momentum|charge|euler.*rigid|"
            r"polhode|herpolhode|casimir|q[- ]?value|binding)",
            re.IGNORECASE,
        ),
    ),
    (
        "partition_aggregation_simpson_and_convex_envelope_reversal",
        re.compile(
            r"(?:partition|microbatch|simpson|token[- ]?weight|unequal|"
            r"sign reversal|negative dot|clipping|mixture[- ]?of[- ]?depths|"
            r"routing|eviction|h2o|paged attention|block table|prefix|"
            r"radix|1f1b|bubble|pipeline|zig[- ]?zag|striped|skew|load balance|"
            r"schedule|greedy|act[- ]?order|gqa|mqa|kv[- ]?cache|"
            r"batchnorm|rmsnorm|layernorm|distillation|temperature)",
            re.IGNORECASE,
        ),
    ),
    (
        "algebraic_modular_and_arithmetic_reciprocity",
        re.compile(
            r"(?:prime|primality|lucas[- ]?lehmer|pocklington|finite field|"
            r"berlekamp|frobenius|quadratic reciprocity|jacobi symbol|"
            r"mobius|dirichlet|continued fraction|pell|partitions|euler.*pentagonal|"
            r"ferrers|newton[- ]?girard|symmetric polynomial|young tableaux|"
            r"schur polynomial|sylow|burnside|tutte|chromatic|sturm|"
            r"chebotarev|galois|cyclotomic|modular|crt|crt\b|p[- ]?adic)",
            re.IGNORECASE,
        ),
    ),
    (
        "projective_incidence_and_tropical_combinatorial_rigidity",
        re.compile(
            r"(?:projective|desargues|pappus|incidence|cross[- ]?ratio|"
            r"tropical|min[- ]?plus|max[- ]?plus|semiring|convex hull|"
            r"matroid|sat\b|cdcl|resolution|clause|horn|monotone|"
            r"polytope|simplex|triangulat|combinatorial|rigidity|matroid|"
            r"stepanov|compiler|dag|aion)",
            re.IGNORECASE,
        ),
    ),
)


def classify_domain(slug: str, repo: str, text: str) -> str:
    s = (slug + " " + repo).lower()
    if "ground0" in s or "lean" in slug.lower():
        return "lean_ground0"
    if any(
        k in s
        for k in (
            "stepanov", "honex", "physcompiler", "weightspace", "tropical_compiler",
            "gauge_merge", "verge_phys", "halo_remediation", "cad_cert", "railing_bom",
            "lpi28", "venturi", "fibral_rigidity", "simplex_completion",
        )
    ):
        if any(k in s for k in ("honex", "weightspace", "tropical_compiler", "gauge_merge", "halo_remediation")):
            return "ml_systems"
        if any(k in s for k in ("physcompiler", "verge_phys", "cad_cert", "railing_bom", "lpi28", "venturi", "fibral_rigidity")):
            return "materials_engineering_applied_phys"
        return "pure_math"
    if repo.startswith("Moissanite-Labs/") or any(
        k in s
        for k in (
            "awq", "gptq", "smoothquant", "fp4", "fp8", "nvfp4", "int4", "quant",
            "attn", "attention", "mla", "gqa", "mqa", "kv_", "kv-", "ring_attn",
            "paged", "prefix", "radix", "flash", "chunked_prefill", "deltanet",
            "linear_attention", "gradient_accum", "adamw", "muon", "galore",
            "swiglu", "gelu", "sae_", "distillation", "mixture_of_depths",
            "multi_token", "mtp_", "1f1b", "pipeline_parallel", "diffusion",
            "ddim", "ddpm", "bitnet", "lora", "rope", "softmax", "rmsnorm",
            "moe", "speculative", "beam", "bpe", "token", "h2o", "eviction",
            "pcwsc", "e8_", "llm", "transformer", "state_space", "ssm", "mamba",
            "pruning", "sparsity", "dropout", "layernorm", "batchnorm", "optimizer",
            "sgd", "shampoo", "kfac", "dpo", "grpo", "rlhf", "ppo", "rope",
            "embedding", "positional", "alibi", "checkpoint", "fsdp", "zero_",
            "allreduce", "tensor_parallel", "expert", "router", "calibration",
        )
    ):
        return "ml_systems"
    if repo.startswith("aska-physical/") or any(
        k in s
        for k in (
            "plasma", "nuclear", "optics", "fluid", "navier", "coriolis",
            "solid_state", "bloch", "relativity", "lorentz", "quantum",
            "chemical", "stoichiometry", "electrodynamics", "waveguide",
            "astrophysics", "lane_emden", "boltzmann", "hydrodynamics", "kdv",
            "thermodynamics", "clausius", "condensed_matter", "hall_",
            "statistical_mechanics", "virial", "atomic_hydrogen", "blackbody",
            "planck", "classical_mechanics", "euler_rigid", "fokker_planck",
            "percolation", "circuit", "kirchhoff", "acoustic", "elastic",
            "thermo", "ising", "spin", "magnet", "gravity", "schwarzschild",
            "orbital", "kepler", "laser", "superconduct", "semiconductor",
            "crystal", "phonon", "scattering", "dirac", "schrodinger",
            "maxwell", "truss", "beam_bending", "heat_", "wave_eq", "fermi",
            "bose", "debye", "compton", "doppler", "multipole", "larmor",
            "elastoplastic", "vonmises", "yield", "fracture", "buckling",
            "plate", "shell", "aerodyn", "aerospace", "maritime", "control",
            "kalman", "lqr", "pid", "bell_", "npa_", "entangl", "qubit",
            "qec", "stabilizer", "surface_code", "shor", "grover", "berry",
            "chern", "topological_insulator", "landau", "ginzburg", "bcs",
            "casimir", "hawking", "kerr", "friedmann", "cosmolog", "baryon",
            "qcd", "qed", "higgs", "gauge_field", "yang_mills", "feynman",
        )
    ):
        if any(
            k in s
            for k in (
                "circuit", "kirchhoff", "waveguide", "chemical", "stoichiometry",
                "solid_state", "bloch", "condensed_matter", "optics", "diffraction",
                "fresnel", "truss", "elastic", "elastoplastic", "vonmises",
                "yield", "fracture", "buckling", "plate", "shell", "crystal",
                "semiconductor", "thermal", "heat", "acoustic", "fluid",
                "navier", "hydrodynamics", "percolation", "material", "alloy",
                "stress", "strain", "aerodyn", "control", "kalman", "lqr",
            )
        ):
            return "materials_engineering_applied_phys"
        return "fundamental_physics"
    if repo.startswith("Foundation-0/") or any(
        k in s
        for k in (
            "math0", "number_theory", "algebra", "graph", "polytope", "matroid",
            "prime", "primality", "partition", "group", "field", "ring", "galois",
            "chebotarev", "polynomial", "symmetric", "orthogonal", "fourier",
            "laplace", "runge_kutta", "newton_cotes", "quadrature", "projective",
            "braid", "knot", "homology", "cohomology", "exterior", "hodge",
            "order_theory", "network_flow", "coding_theory", "boolean", "sat_",
            "smith", "hermite", "sturm", "young", "tutte", "sylow", "combinator",
            "markov", "martingale", "convex", "lp_", "sdp_", "eigen", "svd",
            "qr_", "cholesky", "gmres", "conjugate_gradient", "krylov", "spline",
            "wavelet", "ntt", "crt", "elliptic", "modular", "zeta", "riemann",
            "incentre", "point_charges", "quotient", "barba", "hadamard",
            "tropical", "simplex", "dirichlet", "mobius", "continued_frac",
            "quadratic_reciprocity", "recurrence", "generating", "ramsey",
            "planar", "spectral", "laplacian", "expander", "cayley",
        )
    ):
        return "pure_math"
    return "other"


TRANSFERRED_TO_FOUNDATION0: frozenset[str] = frozenset({
    "astrophysics-lane-emden-polytrope-certs",
    "atomic-hydrogen-runge-lenz-so4-certs",
    "blackbody-planck-wien-stefan-certs",
    "boltzmann-transport-chapman-enskog-certs",
    "classical-mechanics-euler-rigid-body-certs",
    "condensed-matter-hall-landau-levels-certs",
    "electrodynamics-multipole-larmor-certs",
    "electromagnetics-maxwell-certs",
    "fluid-compressible-shock-certs",
    "fluid-navier-stokes-poiseuille-certs",
    "fluid-vortex-certs",
    "fokker-planck-langevin-fluctuation-certs",
    "general-relativity-schwarzschild-geodesic-certs",
    "geophysical-coriolis-rossby-certs",
    "hydrodynamics-shallow-water-kdv-certs",
    "ising-transfer-matrix-onsager-certs",
    "magnetohydrodynamics-alfven-certs",
    "nuclear-binding-qvalue-decay-certs",
    "orbital-celestial-certs",
    "plasma-debye-langmuir-landau-certs",
    "quantum-angular-clebsch-gordan-certs",
    "quantum-harmonic-ladder-coherent-certs",
    "quantum-optics-cavity-certs",
    "quantum-scattering-transfer-certs",
    "quantum-statistics-fermi-bose-debye-certs",
    "radiative-transfer-chandrasekhar-certs",
    "solid-state-bloch-tightbinding-certs",
    "special-relativity-compton-doppler-certs",
    "special-relativity-lorentz-rapidity-certs",
    "statistical-mechanics-virial-mayer-cluster-certs",
    "thermodynamics-clausius-vdw-phase-certs",
    "thermodynamics-cycles-certs",
})

PRIVATE_EXCLUDED_RECEIPTS: frozenset[str] = frozenset({
    "FINDINGS_ASTRA_W3A_HALO_REMEDIATION_DEC11.md",
    "FINDINGS_ASTRA_CONVERGENCE_WHY_EXTRANUMERIC_DEC12.md",
})


def extract_receipt(path: Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8", errors="replace")
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip()]
    m_wave = RE_WAVE_CODE.match(path.name)
    wave_code = m_wave.group(1) if m_wave else "UNKNOWN"
    slug = m_wave.group(2) if m_wave else path.stem

    repos = RE_GITHUB_REPO.findall(raw)
    if not repos:
        repos = RE_ORG_SLASH_REPO.findall(raw)
    repo = repos[0].rstrip(").,]") if repos else ""
    if repo.startswith("aska-physical/"):
        rname = repo.split("/", 1)[1]
        if rname in TRANSFERRED_TO_FOUNDATION0:
            repo = f"Foundation-0/{rname}"
    org = repo.split("/")[0] if "/" in repo else "unknown"

    title = lines[0].lstrip("# ").strip() if lines else path.stem
    domain = classify_domain(slug, repo, raw)

    self_tighten_lines: list[str] = []
    obstruction_lines: list[str] = []
    fp_lines: list[str] = []
    symmetry_lines: list[str] = []
    avx_lines: list[str] = []
    avx512_ratios: list[float] = []
    avx2_ratios: list[float] = []

    for ln in lines[1:]:
        # Skip boilerplate hygiene / SHA lines unless they carry math
        lower = ln.lower()
        is_boilerplate = (
            lower.startswith("remote ")
            or lower.startswith("- remote ")
            or lower.startswith("- [public repository]")
            or lower.startswith("public apache-2.0")
            or ("audit-check" in lower and "weights=0" in lower)
            or ("clone removed" in lower and "make check" in lower)
            or ("sha256sums" in lower and "byte" in lower and len(ln) < 140)
            or lower.startswith("weights=0")
        )
        if RE_AVX512_LINE.search(ln):
            s512_sc = [float(x) for x in RE_SPEEDUP_AVX512_SCALAR.findall(ln)]
            s512 = s512_sc if s512_sc else [float(x) for x in RE_SPEEDUP_AVX512.findall(ln)]
            s2_sc = [float(x) for x in RE_SPEEDUP_AVX2_SCALAR.findall(ln)]
            s2 = s2_sc if s2_sc else [float(x) for x in RE_SPEEDUP_AVX2.findall(ln)]
            if s512 or s2 or ("avx-512" in lower and ("×" in ln or "x" in lower)):
                avx_lines.append(ln)
                avx512_ratios.extend(x for x in s512 if 0.5 <= x <= 40.0)
                avx2_ratios.extend(x for x in s2 if 0.5 <= x <= 40.0)
        if is_boilerplate:
            continue
        if RE_FP_BREAKDOWN.search(ln) and not ("avx-512" in lower and "ns/" in lower):
            fp_lines.append(ln)
        if RE_SELF_TIGHTEN.search(ln) and not ("mutations rejected" in lower or "faults rejected" in lower or "corruptions" in lower):
            self_tighten_lines.append(ln)
        if RE_OBSTRUCTION.search(ln) and not ("mutations rejected" in lower or "faults rejected" in lower or "corruptions" in lower):
            obstruction_lines.append(ln)
        if RE_SYMMETRY_CONSERVATION.search(ln):
            symmetry_lines.append(ln)

    motifs: list[str] = []
    for motif_id, pat in STRUCTURAL_MOTIFS:
        if pat.search(raw):
            motifs.append(motif_id)

    return {
        "file": path.name,
        "wave": wave_code,
        "slug": slug,
        "title": title,
        "repo": repo,
        "org": org,
        "domain": domain,
        "line_count": len(lines),
        "motifs": motifs,
        "self_tighten": self_tighten_lines,
        "obstructions": obstruction_lines,
        "fp_breakdowns": fp_lines,
        "symmetries": symmetry_lines,
        "avx_lines": avx_lines,
        "avx512_ratios": avx512_ratios,
        "avx2_ratios": avx2_ratios,
    }


def extract_ground0_ledger(path: Path) -> dict[str, Any]:
    if not path.is_file():
        return {"present": False}
    data = json.loads(path.read_text(encoding="utf-8"))
    pkgs = data.get("packages", [])
    domain_buckets: Counter[str] = Counter()
    zero_ax_by_pkg: list[tuple[int, str, list[str]]] = []
    for p in pkgs:
        slug = str(p.get("slug", ""))
        z = int(p.get("buckets", {}).get("zero_axioms", 0))
        mods = list(p.get("modules", []))
        zero_ax_by_pkg.append((z, slug, mods))
        sl = slug.lower()
        if any(k in sl for k in ("quant", "bf16", "fp4", "fp8", "siliquant", "hone", "attn", "softmax", "lora", "rope", "mla", "moe", "kv", "gptq", "awq", "muon", "bitnet", "sae", "deltanet", "flash", "ring")):
            domain_buckets["ml_systems"] += z
        elif any(k in sl for k in ("aero", "thermo", "fluid", "optics", "quantum", "gravity", "relativity", "maxwell", "electro", "plasma", "nuclear", "hydro", "kdv", "boltzmann", "bloch", "hall", "virial", "planck", "euler-rigid", "fokker", "percolation", "kirchhoff", "elastic", "acoustic", "ising", "harmonic")):
            domain_buckets["physics_engineering"] += z
        else:
            domain_buckets["pure_math_foundations"] += z
    zero_ax_by_pkg.sort(reverse=True)
    return {
        "present": True,
        "path": str(path),
        "axiom_breakdown": data.get("axiom_breakdown", {}),
        "package_count": len(pkgs),
        "total_public_theorems": sum(int(p.get("public_theorems", 0)) for p in pkgs),
        "total_private_theorems": sum(int(p.get("private_theorems", 0)) for p in pkgs),
        "domain_zero_axiom_breakdown": dict(domain_buckets),
        "top_15_packages": [
            {"slug": s, "zero_axioms": z, "modules": m} for z, s, m in zero_ax_by_pkg[:15]
        ],
    }


def scan_local_proofs_headings(root: Path) -> dict[str, list[str]]:
    """Index theorem/obstruction/counterexample headings from local astra-* PROOFS.md files."""
    out: dict[str, list[str]] = {}
    if not root.is_dir():
        return out
    for p in sorted(root.glob("astra-*/PROOFS.md")):
        headings: list[str] = []
        for ln in p.read_text(encoding="utf-8", errors="replace").splitlines():
            s = ln.strip()
            if s.startswith("#"):
                headings.append(s.lstrip("# ").strip())
        out[p.parent.name] = headings[:30]
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Programmatic full-corpus Astra + ground0 convergence miner")
    ap.add_argument("--scratch", type=Path, default=SCRATCH_DIR)
    ap.add_argument("--ledger", type=Path, default=GROUND0_LEDGER)
    ap.add_argument("--out-json", type=Path, default=SCRATCH_DIR / "astra_corpus_index.json")
    ap.add_argument("--out-summary", type=Path, default=SCRATCH_DIR / "astra_corpus_summary.txt")
    args = ap.parse_args(argv)

    files = sorted(
        p for p in args.scratch.glob("FINDINGS_ASTRA_*.md")
        if p.name not in PRIVATE_EXCLUDED_RECEIPTS
    )
    if not files:
        print("ERROR: no FINDINGS_ASTRA_*.md files found", file=sys.stderr)
        return 2

    records = [extract_receipt(f) for f in files]
    ground0 = extract_ground0_ledger(args.ledger)
    local_proofs = scan_local_proofs_headings(LOCAL_ASTRA_ROOT)

    domain_counts = Counter(r["domain"] for r in records)
    org_counts = Counter(r["org"] for r in records)
    unique_repos = sorted({r["repo"] for r in records if r["repo"]})

    # Motif cross-domain matrix
    motif_domains: dict[str, Counter[str]] = defaultdict(Counter)
    motif_repos: dict[str, list[dict[str, str]]] = defaultdict(list)
    for r in records:
        for m in r["motifs"]:
            motif_domains[m][r["domain"]] += 1
            motif_repos[m].append(
                {"wave": r["wave"], "domain": r["domain"], "repo": r["repo"] or r["slug"], "file": r["file"]}
            )

    all_512 = [x for r in records for x in r["avx512_ratios"] if 0.2 <= x <= 200.0]
    all_2 = [x for r in records for x in r["avx2_ratios"] if 0.2 <= x <= 200.0]

    # Top AVX-512F speedups with context
    top_avx: list[tuple[float, str, str]] = []
    for r in records:
        if r["avx512_ratios"]:
            mx = max(r["avx512_ratios"])
            top_avx.append((mx, r["repo"] or r["slug"], " | ".join(r["avx_lines"][:2])))
    top_avx.sort(reverse=True)

    stats = {
        "total_findings_files": len(records),
        "unique_public_repos_cited": len(unique_repos),
        "local_astra_proofs_indexed": len(local_proofs),
        "domain_counts": dict(domain_counts),
        "org_counts": dict(org_counts),
        "counts_with_self_tighten": sum(1 for r in records if r["self_tighten"]),
        "counts_with_obstructions": sum(1 for r in records if r["obstructions"]),
        "counts_with_fp_breakdowns": sum(1 for r in records if r["fp_breakdowns"]),
        "counts_with_symmetries": sum(1 for r in records if r["symmetries"]),
        "counts_with_avx512_ratios": sum(1 for r in records if r["avx512_ratios"]),
        "total_self_tighten_lines": sum(len(r["self_tighten"]) for r in records),
        "total_obstruction_lines": sum(len(r["obstructions"]) for r in records),
        "total_fp_breakdown_lines": sum(len(r["fp_breakdowns"]) for r in records),
        "total_symmetry_lines": sum(len(r["symmetries"]) for r in records),
        "avx512_samples": len(all_512),
        "avx512_min": round(min(all_512), 3) if all_512 else None,
        "avx512_median": round(statistics.median(all_512), 3) if all_512 else None,
        "avx512_mean": round(statistics.mean(all_512), 3) if all_512 else None,
        "avx512_max": round(max(all_512), 3) if all_512 else None,
        "avx2_samples": len(all_2),
        "avx2_median": round(statistics.median(all_2), 3) if all_2 else None,
        "avx2_max": round(max(all_2), 3) if all_2 else None,
        "motif_cross_domain_matrix": {
            m: {"total": sum(c.values()), "domains_hit": len(c), "by_domain": dict(c)}
            for m, c in sorted(motif_domains.items(), key=lambda kv: -sum(kv[1].values()))
        },
        "top_15_avx512": [{"ratio": r, "repo": repo, "line": ln} for r, repo, ln in top_avx[:15]],
        "ground0": ground0,
    }

    payload = {
        "schema": "astra.convergence_corpus_index.v1",
        "stats": stats,
        "records": records,
        "motif_repos": dict(motif_repos),
        "local_proofs_headings": local_proofs,
    }
    args.out_json.write_text(json.dumps(payload, indent=2, sort_keys=True), encoding="utf-8")

    # Compact human-readable summary
    out_lines: list[str] = [
        "=== FULL-CORPUS ASTRA + GROUND0 CONVERGENCE EXTRACTION ===",
        f"FINDINGS_ASTRA_*.md parsed: {stats['total_findings_files']}",
        f"Unique GitHub repos cited:  {stats['unique_public_repos_cited']}",
        f"Local astra-* PROOFS.md:    {stats['local_astra_proofs_indexed']}",
        f"Domains: {json.dumps(stats['domain_counts'], sort_keys=True)}",
        f"Orgs:    {json.dumps(stats['org_counts'], sort_keys=True)}",
        (
            f"Coverage: self_tighten={stats['counts_with_self_tighten']} ({stats['total_self_tighten_lines']} lines), "
            f"obstructions={stats['counts_with_obstructions']} ({stats['total_obstruction_lines']} lines), "
            f"fp_breakdowns={stats['counts_with_fp_breakdowns']} ({stats['total_fp_breakdown_lines']} lines), "
            f"symmetries={stats['counts_with_symmetries']} ({stats['total_symmetry_lines']} lines)"
        ),
        (
            f"AVX-512F ratios (n={stats['avx512_samples']} across {stats['counts_with_avx512_ratios']} receipts): "
            f"min={stats['avx512_min']}x, median={stats['avx512_median']}x, mean={stats['avx512_mean']}x, max={stats['avx512_max']}x | "
            f"AVX2 (n={stats['avx2_samples']}): median={stats['avx2_median']}x, max={stats['avx2_max']}x"
        ),
        f"ground0 ledger: packages={ground0.get('package_count')}, axioms={json.dumps(ground0.get('axiom_breakdown', {}), sort_keys=True)}",
        f"ground0 zero_axioms by domain: {json.dumps(ground0.get('domain_zero_axiom_breakdown', {}), sort_keys=True)}",
        "",
        "--- Cross-Domain Structural Motif Matrix ---",
    ]
    for m, info in stats["motif_cross_domain_matrix"].items():
        out_lines.append(
            f"  {m:54s} total={info['total']:3d} domains={info['domains_hit']} {json.dumps(info['by_domain'], sort_keys=True)}"
        )
    out_lines.append("")
    out_lines.append("--- Top 15 AVX-512F Structural Speedups ---")
    for item in stats["top_15_avx512"]:
        out_lines.append(f"  {item['ratio']:6.3f}x  {item['repo']} :: {item['line'][:140]}")

    summary_text = "\n".join(out_lines) + "\n"
    args.out_summary.write_text(summary_text, encoding="utf-8")
    print(summary_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
