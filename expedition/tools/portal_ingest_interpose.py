#!/usr/bin/env python3
"""Turn-0 Domain-Stripped Full-Portfolio Portal Interposition Gate (SOP-19 / CS-28).

Strips disciplinary labels into coordinate-/domain-free mathematical primitives
(Law 5 Stage A), queries the full 880-node persistent `epistemic_rag.sqlite`
archive across ALL prior tracks/portals/datasets, and scores EVERY orthogonal
active research/engineering pillar so cross-domain collisions (e.g., convex
covering -> SiliQuant quantization; BP/carving -> MaleCNS connectome) surface
automatically at Turn 0 without manual PI prompting.

Stdlib-only, zero bare asserts, safe under `python3 -I -B / -I -O -B / -I -B -W error`.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sqlite3
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent
RAG_TOOL = EXPEDITION_ROOT / "tools" / "epistemic_rag_graph.py"
RAG_DB = EXPEDITION_ROOT / "cartography" / "epistemic_rag.sqlite"

# Canonical archive retrieval anchor terms per pillar (queried live against epistemic_rag.sqlite).
PILLAR_ARCHIVE_ANCHORS: dict[str, tuple[str, ...]] = {
    "optimization_quantization": ("siliquant", "blockh4", "weft", "quadlpt", "quantization", "codebook"),
    "architecture_silicon": ("holosphere", "silikernels", "fwht", "monarch", "cayley", "sm_86", "holoemit"),
    "pure_math_formal": ("math0", "quotient-lp-bounds", "incentre-lattices", "point-charges", "track-s105", "track-s161"),
    "bio_connectome": ("malecns", "track-s102", "drosophila", "connectome", "biosignal", "track-s162"),
    "physical_engineering": ("optifab", "point-charges", "gravity", "truss", "thermal"),
    "verification_swarm": ("Foundation-0/aletheia", "audit-check", "mutate", "track-s160", "cs-26"),
    "historical_heritage": ("bayt-al-hikma", "al-kashi", "ibn al-nafis", "ibn sina", "al-tusi", "al-biruni"),
}

# Domain-stripped primitive clusters mapped to orthogonal active pillars.
# Each entry: (pillar_id, pillar_label, repos_and_tracks, primitive_patterns)
PILLAR_SPECS: tuple[tuple[str, str, str, tuple[tuple[str, str], ...]], ...] = (
    (
        "optimization_quantization",
        "Optimization & Quantization (SiliQuant / Weft)",
        "Moissanite-Labs/siliquant, Moissanite-Labs/weft, Track S20b/S73/S86/S163",
        (
            ("convex_covering_packing", r"\b(cover(?:ing|ed)?|homothet(?:ic|s)?|pack(?:ing|ed)?|voronoi|lattice|codebook|quantiz\w*|covering\s+radius|metric\s+entropy)\b"),
            ("ellipsoid_affine_whitening", r"\b(john(?:'s)?\s+(?:position|ellipsoid)|l[oö]wner|ellipsoid|whiten\w*|precondition\w*|mean\s+width|anisotrop\w*|difference\s+body|support\s+function|orthogon\w*\s+cube)\b"),
            ("minimax_lp_chebyshev", r"\b(helly|chebyshev|minimax|l_?inf|linear\s+program|farkas|dual\s+cut|convex\s+hull|polytop\w*)\b"),
            ("discrete_sign_pruning_mask", r"\b(prun\w*|carv\w*|spars\w*|sign[- ]?flip|ternary|mask\w*|bit[- ]?pack\w*|rollback|low[- ]?rank|outlier)\b"),
            ("zeroth_order_evolution_perturbation", r"\b(evolution(?:ary)?\s+strateg\w*|zeroth[- ]?order|black[- ]?box\s+(?:opt\w*|search|tuning)|gradient[- ]?free|backprop(?:agation)?[- ]?free|perturb(?:ation|ed|ing)?|finite[- ]?difference|spsa|mezo|cma[- ]?es|antithetic|mirrored\s+sampl\w*|fine[- ]?tun\w*|post[- ]?train\w*|parameter[- ]?space|full[- ]?parameter|error[- ]?feedback|seed\s+replay|gaussian\s+smooth\w*|heat[- ]?kernel)\b"),
            ("bayesian_surrogate_tree_mcmc", r"\b(bayesian\s+(?:additive|opt\w*|surrogate|regression|causal|inference)|bartz?|mcmc|metropolis[- ]?hastings|gibbs\s+sampl\w*|decision\s+tree\w*|regression\s+tree\w*|tree\s+boosting|xgboost|lightgbm|catboost|surrogate\s+(?:model\w*|opt\w*)|uncertainty\s+quantif\w*|credible\s+interval\w*|nonparametric\s+bayesian|cutpoint\w*|quantiz\w*\s+predictor\w*)\b"),
            ("asymptotic_crossover_finite_regime", r"\b(galactic\s+algorithm\w*|asymptotic\w*|big[- ]?o|hidden\s+constant\w*|crossover\s+(?:point|horizon|bound|ratio|threshold)|switchover\s+point|recursion[- ]?truncation|finite[- ]?(?:n|precision|regime|sample|scale)|ellipsoid\s+method|simplex\s+algorithm|karmarkar|ptas|fptas|ulp|bf16|fp16|machine\s+precision|fixed[- ]?radix|rate[- ]?distortion|break[- ]?even)\b"),
        ),
    ),
    (
        "architecture_silicon",
        "Architecture & Silicon (HoloSphere / SiliKernels / HoloEmit / SiliSense)",
        "Moissanite-Labs/holosphere, Moissanite-Labs/silikernels, Moissanite-Labs/holoemit, Moissanite-Labs/silisense",
        (
            ("fast_transform_fourier_hadamard", r"\b(fourier|hadamard|fwht|walsh|monarch|butterfly|spectral|convolution|kernel)\b"),
            ("recurrent_loop_state_transport", r"\b(loop(?:ed|s|ing)?|recurren\w*|state[- ]?space|holonomy|cayley|su\(2\)|woodbury|fixed[- ]?point|contraction|multi[- ]?token|speculative)\b"),
            ("hardware_memory_sparsity", r"\b(hbm|sram|smem|cache|roofline|bandwidth|spill|cuda|ptx|avx|bitmap|paging|fault|syndrome|secded|canary)\b"),
            ("inference_only_perturbation_parallelism", r"\b(inference[- ]?only|backprop(?:agation)?[- ]?free|forward[- ]?only|forward[- ]?pass(?:es)?|no\s+backprop\w*|in[- ]?place\s+perturb\w*|seed[- ]?reconstruct\w*|billion[- ]?parameter|high[- ]?dimensional\s+parameter\s+spac\w*|dimensionality\s+reduction|rollout\w*|vllm|ray\s+actor\w*|memory[- ]?efficient)\b"),
            ("compiled_in_weight_execution", r"\b(compiled[- ]in[- ]weights?|compiled\s+(?:layers?|simt|into\s+(?:its\s+)?weights)|simt\s+gpu|gated\s+deltanet|recurrent\s+state\s+registers?|chipformer|qwenputer|residual\s+overlay|ptx\s+lowering|one[- ]hot\s+query)\b"),
            ("gpu_tree_mcmc_swar_kernel", r"\b(gpu\s+(?:implementation|kernel\w*|memory|accel\w*|parallel\w*)|on\s+gpu|jax|xla|branchless|binary\s+heap|popcount|swar|bitcast|indexed[- ]?reduc\w*|scatter[- ]?add|one[- ]?hot\s+reduc\w*|vectoriz\w*\s+tree\w*|leaf\s+indices\s+cache|paralleliz\w*)\b"),
            ("student_distillation_transfer", r"\b(on[- ]?policy\s+distill\w*|knowledge\s+distill\w*|teacher[- ]?student|student[- ]?teacher)\b"),
            ("matrix_sort_hardware_crossover", r"\b(strassen|coppersmith[- ]?winograd|matrix\s+(?:product|multiplication)|sorting\s+network\w*|bitonic|benes|vectoriz\w*|pipelin\w*|blas|gotoblas|fftw|cache[- ]?(?:aware|oblivious|behavio[u]?r|miss\w*)|architecture[- ]?dependent|shor(?:'s)?\s+(?:algorithm|quantum)|quantum\s+(?:computer\w*|factoring|comput\w*)|f[uü]rer|harvey[- ]?van\s+der\s+hoeven|integer\s+multiplication)\b"),
        ),
    ),
    (
        "pure_math_formal",
        "Pure Math & Formal Proofs (math0 / quotient-lp-bounds / point-charges / incentre-lattices)",
        "Foundation-0/math0, Foundation-0/quotient-lp-bounds, Foundation-0/point-charges, Foundation-0/incentre-lattices, Track S105/S161",
        (
            ("combinatorial_matroid_polytope", r"\b(matroid|kazhdan|lusztig|z[- ]?polynomial|log[- ]?concav\w*|chow|gabidulin|spread\s+pack\w*|cross[- ]?polytope|simplex|polytop\w*|cauchy\s+perimeter|shadow\s+boundary)\b"),
            ("riemannian_sectional_curvature", r"\b(riemannian|sectional\s+curvature|grassmannian|cheeger(?:\s+deformation)?|totally\s+geodesic|flat\s+tor(?:us|i)|tilt\s+hessian|hopf\s+problem|2[- ]?jets?|ball\s+arithmetic|interval\s+(?:enclosure|arithmetic)|krawczyk|arb)\b"),
            ("feynman_period_matroid_invariant", r"\b(feynman\s+period\w*|hepp(?:'s)?\s+bound|martin\s+(?:invariant|sequence|polynomial)|c_?2\s+invariant|graphic\s+matroid|flat[- ]flag|spanning[- ]tree\s+partition\w*|nickel\s+label\w*|log[- ]divergen\w*|phi\^?4|tropical\s+(?:quadrature|feynman)|chinese\s+remainder)\b"),
            ("spectral_inertia_duality", r"\b(krein|sylvester|inertia|schur\s+complement|hodge|harmonic|laplacian|ghost\s+parity|self[- ]?adjoint|mellin|zeta|divisor|sieve|fluctuation)\b"),
            ("formal_lean_certificate", r"\b(lean\s*4|mathlib|formal(?:iz\w*|ly\s+verified)|axiom|certificate|unconditional|rigidity|native_decide|ofreducebool)\b"),
            ("symbolic_analytic_verification", r"\b(symbolic(?:\s+(?:work|computation|expression\w*|manipulation|algebra|check\w*))?|verifiable\s+(?:answer\w*|solution\w*|proof\w*|result\w*)|closed[- ]?form|differential\s+equation\w*|asymptotic\s+expansion\w*|renormalization|dispersion\s+relation\w*|quiver\s+mutation\w*|seiberg\s+dualit\w*|modular\s+differential)\b"),
            ("collective_sheaf_game_topology", r"(?:\b(?:shapley|coalition\w*|gluing|sheaf|cohomolog\w*|[cč]ech|cocycle\w*|coboundar\w*|hub[- ]?topolog\w*|form\s+hubs?|star[- ]?topolog\w*|relay\s+tree\w*|majority\s+vot(?:e|ing)|equal[- ]?budget|compute[- ]?matched|split[- ]?facts?|emergen(?:ce|t)|concave|selection\s+rule)\b|\bpass@(?:\$[nk]\$|[nk]\b|\d+\b))"),
            ("asymptotic_complexity_constructivity", r"\b(galactic\s+algorithm\w*|asymptotic\s+(?:analysis|behavio[u]?r|bound\w*|complexity|exponent)|big[- ]?o|hidden\s+constant\w*|crossover\s+horizon|graph\s+minor\w*|forbidden\s+minor\w*|robertson[- ]?seymour|nash\s+(?:equilibri\w*|solution)|non[- ]?constructive|constructive\s+witness|explicit\s+witness|lower\s+bound\w*|aks\s+primality|szemer[eé]di\s+regularity|ackermann\w*|vector\s+addition\s+system\w*|polynomial\s+ideal\w*|list[- ]?decod\w*|homomorphic\s+encryption|polynomial[- ]?time)\b"),
        ),
    ),
    (
        "bio_connectome",
        "Biological & Connectome Systems (Track S102 MaleCNS Fly Brain / Track S20c Biosignals)",
        "Track S102 (166.7k-neuron Drosophila MaleCNS v1.0), Track S162, Track S20c, cave-expedition",
        (
            ("neural_belief_message_passing", r"\b(belief\s+propagation|prefrontal|cortex|planning|factor\s+graph|cavity|bethe|message\s+passing|damping|loopy)\b"),
            ("signed_connectome_topology", r"\b(connectome|neuron\w*|synap\w*|dale(?:'s)?|excitatory|inhibitory|frustrat\w*|reciprocity|triad|motif|topology|routing\s+graph|carv\w*)\b"),
            ("physiological_biosignal_dynamics", r"\b(ecg|cardiac|pulse|rhythmic|biosignal|liquid|continuous[- ]?time|lif|spik\w*|sensorimotor)\b"),
            ("evolutionary_population_plasticity", r"\b(evolution(?:ary)?\s+(?:strateg\w*|algorithm\w*|search)|population[- ]?based|fitness\s+(?:shaping|score\w*|eval\w*)|neuroevolution|synaptic\s+perturbation|homeostatic\s+plasticity|noise[- ]?inject\w*|reward[- ]?modulat\w*|reinforcement\s+learning|weight[- ]?space\s+explor\w*)\b"),
            ("sensorimotor_embodied_topology", r"\b(sensorimotor|propriocep\w*|motor[- ]?(?:graph|control|polic\w*|primitive\w*)|kinematic\s+(?:graph|topology|connectivity)|cross[- ]?embodiment|embodied\s+(?:polic\w*|agent\w*|control|manipulation)|visuomotor|morpholog\w*\s+adapt\w*|robot\s+morpholog\w*)\b"),
        ),
    ),
    (
        "physical_engineering",
        "Physical & Manufacturing Systems (OptiFab / Gravity / Mechanics)",
        "aska-physical/optifab, Foundation-0/point-charges, Track S153",
        (
            ("physical_mechanics_field", r"\b(gravity|gravimeter|channel\s+capacity|ostrogradsky|hamiltonian|symplectic|truss|thermal|aerospace|structural|equilibrium|electrostatic|fluid)\b"),
            ("theoretical_field_manybody_physics", r"\b(theoretical\s+physics|quantum\s+(?:field|phase|matter|many[- ]?body|chromodynamics|electrodynamics)|electrodynamics|cosmolog\w*|holograph\w*|entanglement|statistical\s+mechanics|condensed\s+matter|scattering\s+amplitud\w*|electronic\s+structure|pseudopotential\w*|density\s+functional|lattice\s+theor\w*|gravitation\w*|general\s+relativity|particle\s+physics|gauge\s+theor\w*)\b"),
            ("stochastic_diffusion_landscape_control", r"\b(heat[- ]?kernel|gaussian\s+(?:convolution|smoothing|noise|perturbation)|fokker[- ]?planck|langevin|non[- ]?differentiable|black[- ]?box\s+(?:opt\w*|search)|evolution(?:ary)?\s+strateg\w*|zeroth[- ]?order|delayed\s+reward\w*|long[- ]?horizon|solution\s+distribution)\b"),
            ("kinematic_morphology_control", r"\b(embodiment\w*|cross[- ]?embodiment|kinematic(?:s|\s+graph\w*|\s+config\w*)?|morpholog\w*|manipulator\w*|manipulation|robot(?:s|\s+control|\s+arm\w*|\s+morpholog\w*)?|degrees?\s+of\s+freedom|dof|urdf|joint\s+(?:position\w*|motion\w*|limit\w*|type\w*|stiffness|damping)|end[- ]?effector|inverse\s+kinematics|self[- ]?collision|physically\s+feasible|actuat\w*|co[- ]?design|forward\s+kinematics|se\(3\)|rot6d|flow[- ]?matching)\b"),
            ("physical_universe_realizability", r"\b(known\s+universe|observable\s+universe|bekenstein|navier[- ]?stokes|yang[- ]?mills|kohn[- ]?sham|thermodynamic\w*|clock\s+cycles?|terrestrial\s+data|physical\s+(?:regime|realizability|limit\w*|bounds?)|symplectic\s+flow\w*)\b"),
        ),
    ),
    (
        "verification_swarm",
        "Verification, Governance & Swarm Efficiency (Aletheia / CS-01..CS-28)",
        "Foundation-0/aletheia, Track S160, CS-08/CS-09/CS-12/CS-26/CS-27/CS-28",
        (
            ("eval_governance_efficiency", r"\b(perplexity|benchmark|compaction|context\s+window|cache|swarm|collusion|reciprocity|verifier|audit|harness|mutation|fail[- ]?closed|prior[- ]?tilt|backdoor)\b"),
            ("autonomous_agent_eval_cost_contamination", r"\b(ai\s+agent\w*|autonomous\s+(?:agent\w*|problem[- ]?solving|research|solver\w*)|eval(?:uation)?\s+(?:suite|track\w*|framework)|harbor|docker\s+sandbox\w*|container\s+isolat\w*|literature\s+search|memorization|data\s+leakage|contamination|cost\s+(?:under|per)\s+(?:problem|task|verified)|usd\s*\d+|token\s+(?:usage|consumption)|without\s+human\s+hints)\b"),
            ("reward_hacking_robustness_stability", r"\b(reward[- ]?hack\w*|goodhart|overoptimiz\w*|reward[- ]?tamper\w*|training\s+stability|long[- ]?horizon|delayed\s+reward\w*|solution\s+distribution|kl[- ]?divergenc\w*|kl[- ]?penalt\w*|z[- ]?score|rank\s+transform\w*|reinforcement\s+learning|grpo|ppo)\b"),
            ("multi_agent_collective_ladder", r"(?:\b(?:multi[- ]?agent\w*|collective\s+intelligence|equal[- ]?budget|equal\s+cost|token\s+budget|compute[- ]?matched|majority\s+vot(?:e|ing)|plain\s+vote|split[- ]?facts?|distributed\s+information|hidden[- ]?profile|fact\s+forwarding|emergen(?:ce|t)|hub[- ]?topolog\w*|spontaneous\s+hub\w*|form\s+hubs?|relay\s+tree\w*|self[- ]?improv\w*|recursive\s+self[- ]?improv\w*|label[- ]?free|without\s+a\s+teacher|blackboard|shapley\s+credit|coordination\s+(?:cost|overhead))\b|\bpass@(?:\$[nk]\$|[nk]\b|\d+\b))"),
            ("asymptotic_mirage_mutation_gate", r"\b(mutation\s+testing|program\s+mutation|galactic\s+shadow|asymptotic\s+mirage|finite[- ]?(?:sample|n|precision)|counter[- ]?example\w*|experimental\s+(?:studies|algorithmics)|cs[- ]?09|cs[- ]?28|crossover\s+(?:criterion|horizon|threshold)|testing\s+galactic|non[- ]?adversarial|average[- ]?case|worst[- ]?case)\b"),
        ),
    ),
    (
        "historical_heritage",
        "Historical & Foundational Corpora (Bayt al-Hikma / SOP-16)",
        "Foundation-0/bayt-al-hikma, Tracks S89-S92/S150/S162",
        (
            ("classical_exact_operators", r"\b(fixed[- ]?radix|al[- ]?kashi|al[- ]?tusi|ibn\s+al[- ]?nafis|ibn\s+sina|septal|cavity|pulse|rotational|divisor|sieve|recurrence|iterative\s+contraction|convex\s+geometry|polyhedr\w*)\b"),
        ),
    ),
)


def strip_and_score_pillars(text: str) -> list[dict[str, Any]]:
    lowered = text.lower()
    results: list[dict[str, Any]] = []
    for pid, label, repos, rules in PILLAR_SPECS:
        matched_primitives: list[dict[str, Any]] = []
        total_hits = 0
        for prim_name, pat in rules:
            found = sorted(set(m.group(0).strip() for m in re.finditer(pat, lowered)))
            if found:
                matched_primitives.append({"primitive": prim_name, "terms": found[:8], "count": len(found)})
                total_hits += len(found)
        results.append(
            {
                "pillar": pid,
                "label": label,
                "repos": repos,
                "hit": total_hits > 0,
                "score": total_hits,
                "matched_primitives": matched_primitives,
                "required_action": (
                    "AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION"
                    if total_hits > 0
                    else "CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE"
                ),
            }
        )
    results.sort(key=lambda r: (-r["score"], r["pillar"]))
    return results


def query_rag_interpose(title: str, text: str, top_k: int) -> dict[str, Any]:
    if not RAG_TOOL.is_file():
        return {"available": False, "error": f"missing {RAG_TOOL}"}
    cmd = [
        sys.executable,
        "-B",
        str(RAG_TOOL),
        "--interpose",
        "--title",
        title,
        "--text",
        text,
        "--verify-operators",
        "--top-k",
        str(top_k),
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=30)
    if proc.returncode != 0:
        return {"available": False, "rc": proc.returncode, "stderr": proc.stderr.strip()[:300]}
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return {"available": False, "error": f"json_decode: {exc}"}
    return {"available": True, "payload": parsed}


_MD_LINK_RE = re.compile(r"\[([^\]]{1,120})\]\(https?://[^)\s]+\)")
_BARE_URL_RE = re.compile(r"https?://\S+")
_HEX_HASH_RE = re.compile(r"\b[0-9a-f]{12,64}\b", re.IGNORECASE)
_CITE_BRACKET_RE = re.compile(r"\[\d+\]")
_NOISE_PUNCT_RE = re.compile(r"[|`*#<>]+")
_WS_RE = re.compile(r"\s+")
_FTS_TOKEN_RE = re.compile(r"[0-9A-Za-z\u00C0-\u024F\u0370-\u03FF\u0600-\u06FF\u0900-\u097F\u4E00-\u9FFF]+")
_FTS_STOPWORDS: frozenset[str] = frozenset(
    "the and for with from this that into have has had been what which when where "
    "who whom whose why how can could will would should shall may might must need "
    "across using used use make made makes show shows shown give gives given take "
    "about over under above between through while during before after against "
    "their they them then than only both each some many most other more also such "
    "these those very just like work works working paper section table figure fig "
    "http https www com org edu net html pdf github arxiv huggingface blob tree main "
    "issue issues url title author number state labels created updated comments "
    "model models data layer layers feature features token tokens text time step "
    "new all any are was were being been not but out one two three four five six "
    "per via non full high low real base open code run runs test tests result results"
    .split()
)


def _strip_urls_and_noise(text: str) -> str:
    """Remove raw URLs, long hex hashes, and markdown clutter before FTS5 retrieval."""
    cleaned = _MD_LINK_RE.sub(r"\1", text)
    cleaned = _BARE_URL_RE.sub(" ", cleaned)
    cleaned = _HEX_HASH_RE.sub(" ", cleaned)
    cleaned = _CITE_BRACKET_RE.sub(" ", cleaned)
    cleaned = _NOISE_PUNCT_RE.sub(" ", cleaned)
    return _WS_RE.sub(" ", cleaned).strip()


def _stratified_chunk(text: str, budget: int = 8000) -> str:
    """Keep head, middle, and tail slices when text exceeds budget."""
    if len(text) <= budget:
        return text
    head_len = int(budget * 0.40)
    mid_len = int(budget * 0.30)
    tail_len = max(0, budget - head_len - mid_len - 10)
    mid_start = max(head_len, (len(text) - mid_len) // 2)
    return text[:head_len] + " ... " + text[mid_start:mid_start + mid_len] + " ... " + text[-tail_len:]


def _build_fts_anchor_expr(anchors: tuple[str, ...]) -> str:
    """Convert pillar anchor phrases into an FTS5 MATCH expression."""
    parts: list[str] = []
    for kw in anchors:
        toks = [
            t.lower()
            for t in _FTS_TOKEN_RE.findall(kw)
            if len(t) >= 2 and t.lower() not in ("and", "or", "not", "near")
        ]
        if len(toks) > 1:
            parts.append("(" + " AND ".join(f'"{t}"' for t in toks) + ")")
        elif len(toks) == 1:
            parts.append(f'"{toks[0]}"')
    return " OR ".join(parts)


def _extract_idf_anchor_keywords(text: str, db_path: Path, limit: int = 24) -> str:
    """Select top TF*IDF in-vocabulary tokens so FTS5's 32-token cap avoids stopwords."""
    tokens = _FTS_TOKEN_RE.findall(text)
    if len(tokens) <= 24 or not db_path.is_file():
        return ""
    tf: dict[str, int] = {}
    first_pos: dict[str, int] = {}
    for idx, tok in enumerate(tokens):
        low = tok.lower()
        if len(low) < 2 or low in ("and", "or", "not", "near") or low in _FTS_STOPWORDS:
            continue
        if low.isdigit() and len(low) <= 4:
            continue
        tf[low] = tf.get(low, 0) + 1
        if low not in first_pos:
            first_pos[low] = idx
    if not tf:
        return ""
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        has_fts = con.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='fts_chunks'"
        ).fetchone()
        if not has_fts:
            return ""
        rows = con.execute("SELECT title, summary, tags_text FROM fts_chunks").fetchall()
    except sqlite3.Error:
        return ""
    finally:
        con.close()
    n_docs = len(rows)
    if n_docs == 0:
        return ""
    df: dict[str, int] = {}
    for title_s, summary_s, tags_s in rows:
        doc_toks = {m.lower() for m in _FTS_TOKEN_RE.findall(f"{title_s} {summary_s} {tags_s}") if len(m) >= 2}
        for tok in doc_toks:
            if tok in tf:
                df[tok] = df.get(tok, 0) + 1
    if not df:
        return ""
    scored = [
        (tok, tf[tok] * math.log((n_docs + 1.0) / (cnt + 0.5)), -first_pos[tok])
        for tok, cnt in df.items()
    ]
    scored.sort(key=lambda item: (-item[1], -item[2], item[0]))
    return " ".join(tok for tok, _, _ in scored[:limit])


def _prepare_rag_query_text(title: str, body: str, db_path: Path, *, budget: int = 8000) -> str:
    """Build URL-stripped, stratified Head/Mid/Tail text with IDF anchor priming."""
    clean = _strip_urls_and_noise(body)
    if not clean:
        clean = body.strip()
    chunk = _stratified_chunk(clean, budget=budget)
    kws = _extract_idf_anchor_keywords(f"{title}\n{clean[:20000]}", db_path, limit=24)
    if kws:
        return f"{kws}\n{chunk}"
    return chunk


def query_pillar_archive_nodes(pillar_id: str, limit: int = 4) -> list[dict[str, Any]]:
    """Query the live persistent SQLite epistemic archive via FTS5 BM25 (with LIKE fallback)."""
    if not RAG_DB.is_file():
        return []
    anchors = PILLAR_ARCHIVE_ANCHORS.get(pillar_id, ())
    if not anchors:
        return []
    con = sqlite3.connect(f"file:{RAG_DB}?mode=ro", uri=True)
    try:
        has_fts = con.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='fts_chunks'"
        ).fetchone()
        expr = _build_fts_anchor_expr(anchors) if has_fts else ""
        if expr:
            try:
                rows = con.execute(
                    "SELECT n.id, n.node_type, n.title "
                    "FROM fts_chunks JOIN nodes n ON n.id = fts_chunks.node_id "
                    "WHERE fts_chunks MATCH ? AND n.node_type NOT IN ('exact_operator', 'obstruction') "
                    "ORDER BY (CASE n.node_type "
                    "WHEN 'track' THEN 0 WHEN 'repo' THEN 1 WHEN 'portal' THEN 2 "
                    "WHEN 'primary_treatise' THEN 3 WHEN 'hf_artifact' THEN 4 ELSE 9 END), "
                    "bm25(fts_chunks), n.id LIMIT ?",
                    (expr, limit),
                ).fetchall()
                return [
                    {"node_id": str(nid), "kind": str(ntype), "title": str(title)[:115]}
                    for nid, ntype, title in rows
                ]
            except sqlite3.Error:
                pass

        seen: set[str] = set()
        hits: list[dict[str, Any]] = []
        # Prefer tracks, repos, and portals over auxiliary artifacts for concise high-signal surfacing.
        priority = {"track": 0, "repo": 1, "portal": 2, "primary_treatise": 3, "hf_artifact": 4}
        candidates: list[tuple[int, str, str, str]] = []
        for kw in anchors:
            like = f"%{kw.lower()}%"
            rows = con.execute(
                "SELECT id, node_type, title FROM nodes "
                "WHERE lower(id) LIKE ? OR lower(title) LIKE ? OR lower(summary) LIKE ? "
                "LIMIT 12",
                (like, like, like),
            ).fetchall()
            for nid, ntype, title in rows:
                if nid not in seen:
                    seen.add(nid)
                    candidates.append((priority.get(ntype, 9), str(nid), str(ntype), str(title)))
        candidates.sort(key=lambda r: (r[0], r[1]))
        for _, nid, ntype, title in candidates[:limit]:
            hits.append({"node_id": nid, "kind": ntype, "title": title[:115]})
        return hits
    finally:
        con.close()


def _normalize_rag_item(h: dict[str, Any], bucket: str) -> dict[str, Any]:
    return {
        "bucket": bucket,
        "node_id": h.get("node_id") or h.get("id") or h.get("target_id"),
        "kind": h.get("kind") or h.get("node_type"),
        "title": str(h.get("title") or h.get("label") or "")[:110],
        "rrf_score_q": h.get("rrf_score_q") or h.get("score"),
        "ppr_score_q": h.get("ppr_score_q"),
        "gate_status": h.get("gate_status") or bucket,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Turn-0 Domain-Stripped Full-Portfolio Interposition (SOP-19 / CS-28)")
    ap.add_argument("--title", required=True, help="Incoming portal title")
    ap.add_argument("--text", default="", help="Inline abstract/mechanism text")
    ap.add_argument("--file", default="", help="Optional path to extracted portal text")
    ap.add_argument("--top-k", type=int, default=8, help="RAG hits to surface")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args(argv)

    body = args.text
    if args.file:
        p = Path(args.file)
        if not p.is_file():
            print(json.dumps({"error": f"file not found: {args.file}"}), file=sys.stderr)
            return 2
        raw_file = p.read_text(encoding="utf-8", errors="replace")[:200000]
        body = (body + "\n" + _stratified_chunk(raw_file, budget=20000)).strip()
    if not body.strip():
        print(json.dumps({"error": "empty portal text"}), file=sys.stderr)
        return 2

    combined = f"{args.title}\n{body}"
    pillars = strip_and_score_pillars(combined)
    for row in pillars:
        if row["hit"]:
            row["archive_nodes"] = query_pillar_archive_nodes(row["pillar"], limit=4)
        else:
            row["archive_nodes"] = []
    rag_body = _prepare_rag_query_text(args.title, body, RAG_DB, budget=8000)
    rag = query_rag_interpose(args.title, rag_body, args.top_k)

    # Extract concise RAG hits across all three schema buckets (verified hits, candidates, lexical leads).
    rag_hits: list[dict[str, Any]] = []
    if rag.get("available"):
        payload = rag["payload"]
        for bucket in ("hits", "candidates_needing_proof", "rejected_smuggles"):
            items = payload.get(bucket) or []
            for h in items:
                if isinstance(h, dict) and len(rag_hits) < args.top_k:
                    rag_hits.append(_normalize_rag_item(h, bucket))

    out = {
        "schema": "aletheia.turn0_interpose.v1",
        "law5_guard": "TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION",
        "title": args.title,
        "pillars_hit": sum(1 for r in pillars if r["hit"]),
        "pillars_total": len(pillars),
        "pillar_matrix": pillars,
        "rag_available": rag.get("available", False),
        "rag_hits": rag_hits,
    }

    if args.json:
        print(json.dumps(out, indent=2, sort_keys=True))
    else:
        print(f"=== TURN-0 FULL-PORTFOLIO INTERPOSITION (SOP-19 / CS-28): {args.title} ===")
        print(f"Pillars Hit: {out['pillars_hit']}/{out['pillars_total']}  [Law-5 Guard: candidates require exact-operator proof or obstruction]")
        for r in pillars:
            mark = "HIT " if r["hit"] else "miss"
            prims = ", ".join(f"{m['primitive']}({','.join(m['terms'][:3])})" for m in r["matched_primitives"])
            print(f"  [{mark}] ({r['score']:2d}) {r['label']} :: {prims or 'none -> confirm N/A'}")
            for an in r["archive_nodes"]:
                print(f"        -> archive [{an['kind']}] {an['node_id']}: {an['title']}")
        if rag_hits:
            print(f"--- Direct RAG Interpose Hits ({len(rag_hits)}) ---")
            for h in rag_hits:
                print(f"  - [{h['bucket']}|{h['kind']}] {h['node_id']}: {h['title']} (rrf={h['rrf_score_q']}, ppr={h['ppr_score_q']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
