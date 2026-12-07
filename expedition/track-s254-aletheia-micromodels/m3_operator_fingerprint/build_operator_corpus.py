#!/usr/bin/env python3
"""M3 aletheia-operator-fingerprint corpus builder (Track S254 / EXP-Q122 Stage M3a).

Stdlib + sqlite3 only, isolated-mode clean (python3 -I -B / -I -O -B / -I -B -W error),
zero bare asserts, CPU-only, no weight loads. Mines real operator-bridge positives and
hard Law-5 vocabulary-smuggling negatives from cartography/epistemic_rag.sqlite (996
nodes, 30 exact-operator cards), cartography/frontier_portals.md portal bodies, and the
real Law-5 quarantine table in cartography/UNLOCK_FRONTIER.md section 4. Exports a
strictly portal/track-grouped contrastive pair JSONL (65/15/20, zero group overlap)
plus a SHA-256 manifest with a BM25/TF-IDF lexical null baseline on held-out test pairs.
Deterministic: no wall-clock fields, bit-identical rebuild. Home paths/secrets scrubbed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sqlite3
import sys
from collections import Counter, defaultdict
from contextlib import closing

SCHEMA_VERSION = "m3-operator-fingerprint-corpus-v1"
SEED = 42
SPLITS = ("train", "val", "test")
PAIR_TYPES = ("cross_domain_bridge", "hard_smuggling_neg", "easy_neg")
MAX_TEXT = 900

# 16 domain-free operator primitives, refined against the 30 exact_operator cards
# and the dominant operator_tags in epistemic_rag.sqlite (2026-12-01 census).
TAXONOMY = {
    "OP01_MINIMAX_LP_DUALITY": "minimax saddle / LP duality / Farkas-Delsarte certificates",
    "OP02_PACKING_COVERING_CODEBOOK": "sphere packing, covering, GF(2) codebook / parity algebra",
    "OP03_SPECTRAL_SCHUR_WHITENING": "spectral inertia, Schur complement, Gram/HSIC whitening",
    "OP04_SIGNED_CYCLE_TOPOLOGICAL_OBSTRUCTION": "signed-cycle curl, sheaf gluing obstruction, Eulerian closure",
    "OP05_EXACT_Q_NULL_ORACLE": "exact rational/integer oracle, null-equivalence, log-free brackets",
    "OP06_ABSTENTION_FAIL_CLOSED_GATE": "abstention / fail-closed kill gate / hold verdict",
    "OP07_GROUPWISE_QUANT_BITALLOC": "groupwise quantization bit allocation / SQNR-MDL tradeoff",
    "OP08_SPARSE_HASH_PROJECTION": "sparse hash / procedural seed projection / sketch",
    "OP09_PHASE_PATH_SPLITTING_HOLONOMY": "phase path composition, Strang-BCH splitting, unitary holonomy",
    "OP10_LOW_RANK_WOODBURY_ADAPTER": "Woodbury low-rank update / factorized adapter",
    "OP11_TRANSPORT_FLOW_COUPLING": "transport / conductance-flow coupling / OT assignment",
    "OP12_MORPHOLOGY_STRING_DIAGRAM_REWRITE": "root-pattern morphology mesh / string-diagram rewrite",
    "OP13_MUTATION_ADVERSARIAL_TOMOGRAPHY": "fail-closed mutation testing / adversarial multi-basis tomography",
    "OP14_CHECKSUM_MERKLE_LEDGER": "hierarchical checksum / Merkle rollback ledger",
    "OP15_RESOURCE_CONTENTION_ROOFLINE": "register/spill roofline, contention governor, tiered bandwidth",
    "OP16_FORMAL_PROOF_AXIOM_KERNEL": "pure-Init machine-checked proof / axiom kernel fidelity",
}
OP_CLASSES = tuple(sorted(TAXONOMY))

TAG_TO_OP = {
    "aletheia_calculus": "OP03_SPECTRAL_SCHUR_WHITENING",
    "antagonistic_opposing_pair": "OP04_SIGNED_CYCLE_TOPOLOGICAL_OBSTRUCTION",
    "arabic_morphology_mesh": "OP12_MORPHOLOGY_STRING_DIAGRAM_REWRITE",
    "avx512_vnni_l3": "OP15_RESOURCE_CONTENTION_ROOFLINE",
    "banach_cubic_contraction": "OP05_EXACT_Q_NULL_ORACLE",
    "cayley_su2_unitary": "OP09_PHASE_PATH_SPLITTING_HOLONOMY",
    "celestial_astrometry": "OP09_PHASE_PATH_SPLITTING_HOLONOMY",
    "fangcheng_noncoprime_crt": "OP05_EXACT_Q_NULL_ORACLE",
    "formal_statement_fidelity": "OP13_MUTATION_ADVERSARIAL_TOMOGRAPHY",
    "host_contention_control": "OP15_RESOURCE_CONTENTION_ROOFLINE",
    "khipu_tree_checksum_chirality": "OP14_CHECKSUM_MERKLE_LEDGER",
    "lattice_sphere_packing": "OP02_PACKING_COVERING_CODEBOOK",
    "lean4_pure_init": "OP16_FORMAL_PROOF_AXIOM_KERNEL",
    "logfree_power_bracket": "OP05_EXACT_Q_NULL_ORACLE",
    "madhava_rational_remainder": "OP05_EXACT_Q_NULL_ORACLE",
    "palindromic_strang_bch": "OP09_PHASE_PATH_SPLITTING_HOLONOMY",
    "panini_c1p_partition": "OP02_PACKING_COVERING_CODEBOOK",
    "pingala_binary_hypercube": "OP05_EXACT_Q_NULL_ORACLE",
    "procedural_boundary_seed": "OP08_SPARSE_HASH_PROJECTION",
    "rigid_polyhedra_geometry": "OP02_PACKING_COVERING_CODEBOOK",
    "secded_a16_hamming": "OP02_PACKING_COVERING_CODEBOOK",
    "sona_eulerian_mirror_curve": "OP04_SIGNED_CYCLE_TOPOLOGICAL_OBSTRUCTION",
    "spherical_harmonic_gegenbauer": "OP03_SPECTRAL_SCHUR_WHITENING",
    "stereographic_weierstrass": "OP05_EXACT_Q_NULL_ORACLE",
    "thermal_structural_optifab": "OP11_TRANSPORT_FLOW_COUPLING",
    "two_clock_witness": "OP09_PHASE_PATH_SPLITTING_HOLONOMY",
    "weft_16b_rollback": "OP14_CHECKSUM_MERKLE_LEDGER",
    "woodbury_rank_update": "OP10_LOW_RANK_WOODBURY_ADAPTER",
    "zero_spill_sm86_ptx": "OP15_RESOURCE_CONTENTION_ROOFLINE",
    "zipf_tier_roofline": "OP15_RESOURCE_CONTENTION_ROOFLINE",
}

OP_KEYWORDS = {
    "OP01_MINIMAX_LP_DUALITY": r"minimax|saddle|farkas|delsarte|linear.program|lp.dual|\bkkt\b|dual.certificate|simplex",
    "OP02_PACKING_COVERING_CODEBOOK": r"packing|covering|codebook|hamming|secded|hadamard|lattice|\be8\b|\ba16\b|kissing|niemeier|leech|parity|syndrome|c1p|consecutive.ones",
    "OP03_SPECTRAL_SCHUR_WHITENING": r"spectral|eigen|inertia|schur|hermitian|\bpsd\b|singular.value|hsic|\bcka\b|gram|whiten|weyl|stieltjes|hankel|gegenbauer|multipole|rank.envelope",
    "OP04_SIGNED_CYCLE_TOPOLOGICAL_OBSTRUCTION": r"sheaf|cohomolog|cocycle|obstruction|signed|antagonistic|\bcurl\b|borromean|gluing|[cč]ech|eulerian|mirror.curve|gcd|cycle.sync",
    "OP05_EXACT_Q_NULL_ORACLE": r"exact.rational|zero.float|cross.ratio|null.equivalence|logfree|log.free|power.bracket|integer.oracle|\bfraction\b|\bcrt\b|remainder|pingala|madhava|al.kashi|fangcheng|stereographic|contraction|rationaliz",
    "OP06_ABSTENTION_FAIL_CLOSED_GATE": r"abstention|abstain|fail.closed|kill.gate|hold.kg|latch|epistemic.capture|quarantine|lockout|triple.gate|verdict.gate|refusal",
    "OP07_GROUPWISE_QUANT_BITALLOC": r"quantiz|\bbpw\b|bit.alloc|bitalloc|siliquant|\bsqnr\b|gptq|\bawq\b|\bmdl\b|groupwise|\bint4\b|\bint8\b|\bnf4\b|quant.bit",
    "OP08_SPARSE_HASH_PROJECTION": r"sparse|hash|sketch|bloom|count.min|projection|random.feature|johnson.lindenstrauss|compressive|procedural.*(seed|weight)|escape.boundary",
    "OP09_PHASE_PATH_SPLITTING_HOLONOMY": r"unitary|cayley|\bsu2\b|su\(2\)|strang|\bbch\b|phase|holonomy|path.ordered|loopcd|quaternion|bloch|geodesic|retraction|epicycl|gear.train|two.clock|splitting",
    "OP10_LOW_RANK_WOODBURY_ADAPTER": r"woodbury|low.rank|\blora\b|adapter|factoriz|\bsvd\b|rank.update|butterfly|monarch|associative.memory",
    "OP11_TRANSPORT_FLOW_COUPLING": r"transport|coupling|wasserstein|earth.mover|sinkhorn|conductance|hydraulic|hydrostatic|flow|truss|dissipation|cooling|pulmonary|assignment",
    "OP12_MORPHOLOGY_STRING_DIAGRAM_REWRITE": r"morpholog|arabic|panini|string.diagram|rewrite|categor|functor|discopy|sona|grammar|sanskrit|root.pattern|wazn|sivasutra|pratyahara",
    "OP13_MUTATION_ADVERSARIAL_TOMOGRAPHY": r"mutant|mutation|adversarial|tomography|witness|observer|multi.basis|\bkill\b|escape|fuzz|matched.control|statement.fidelity",
    "OP14_CHECKSUM_MERKLE_LEDGER": r"checksum|merkle|ledger|content.addressed|hash.chain|rollback|khipu|chirality|audit.log|sha.256|receipt|snapshot",
    "OP15_RESOURCE_CONTENTION_ROOFLINE": r"roofline|contention|spill|register|\bptx\b|\bsass\b|\bcuda\b|\bavx\b|\bsimd\b|\bvram\b|thermal|governor|bandwidth|occupancy|throttle|sm_?86|\bvnni\b|tier|offload|cache",
    "OP16_FORMAL_PROOF_AXIOM_KERNEL": r"\blean\b|theorem|proof|axiom|kernel|tactic|\bsorry\b|type.check|formal|mechanized|mathlib|\bqed\b|pure.init|\bcert",
}
OP_RES = {k: re.compile(v, re.I) for k, v in OP_KEYWORDS.items()}

DOMAIN_KEYWORDS = {
    "heritage_medieval": r"arabic|\bal[_-]|tasrif|khipu|panini|sanskrit|madhava|kerala|maya|andean|chokwe|sona|bamana|ifa|heritage|treatise|medicine|surgery|zij|antikythera|khayyam|biruni|kashi|tusi|shatir|haytham|farisi|jiushao|nine.chapters|fangcheng|pingala|pratyahara|sivasutra|meru|nasta|uddista|isti|dougong|machu|picchu|islamic|qin\b",
    "quantum_physics": r"quantum|lindblad|zeno|decoheren|hermitian|pauli|entangl|qubit|gksl|bloch|hopf|wave.dark|witness.number",
    "fractal_scale": r"fractal|sabra|percolation|kigami|scale.invarian|log.periodic|complex.dimension|dyadic|renormaliz|turbulence|ising|shell",
    "formal_proof": r"\blean\b|theorem|proof|axiom|tactic|mathlib|\bsorry\b|mechanized|\bqed\b|pure.init|type.kernel",
    "hardware_gpu": r"\bptx\b|\bsass\b|\bcuda\b|sm_?86|\bavx\b|\bsimd\b|\bvnni\b|register|spill|warp|\bhmma\b|triton|\bgpu\b|\brtx\b|\bvram\b|roofline|bandwidth|offload|kv.cache|cache.resident",
    "ml_quant": r"quantiz|\bbpw\b|\bsqnr\b|\blora\b|adapter|siliquant|tokenizer|perplexity|\bbpb\b|transformer|attention|gsm8k|countdown|\bnll\b|prefill|flashattn|\brope\b|safetensors|gemma|qwen|checkpoint|megakernel",
    "astro_cosmo": r"celestial|astrometry|orbit|kepler|epicycl|planet|trappist|planck|gravitation|cosmolog|lunar|ephemer|hunga|sumatra|gw150914|dark.matter",
    "bio_neuro": r"neuron|connectome|drosophila|malecns|\bants?\b|desert|protein|motif|esmfold|sleep|pulmonary|biomimetic|gait|\bncap\b|synapse|cerebell",
    "network_graph": r"\bmesh\b|network|\bgraph\b|relay|\bpeer\b|topology|sheaf|gluing|coalition|shapley|\bhub\b|routing|conductance|hydraulic|truss|star.topolog",
    "info_code": r"hamming|secded|codebook|packing|lattice|\be8\b|leech|niemeier|hadamard|entropy|checksum|merkle|parity|syndrome|gf\(2\)|\bxor\b|gray.code|hypercube|binomial",
    "geometry_optics": r"polyhedra|conic|caustic|optics|reflection|rainbow|frustum|seked|stereographic|curvature|quadrilateral|geodesic|spherical|harmonic|gegenbauer|chebyshev|fourier|multipole|sphere",
}
DOMAIN_RES = {k: re.compile(v, re.I) for k, v in DOMAIN_KEYWORDS.items()}
DOMAINS = tuple(DOMAIN_KEYWORDS)

STOPWORDS = frozenset(
    "the and for with that this from into are was were has have had not but all any can could "
    "will would shall should may might must than then them they their there these those such "
    "via per both each other more most less least only own same too very just also about above "
    "below under over again further once here where when why how what which who whom whose "
    "use used using uses new old one two three first second third zero true false null none "
    "track portal pair pairs session wave pass stage part step item note notes see ref refs "
    "http https www com org github huggingface co io mathrm operatorname mathbb mathcal text "
    "begin end left right frac sqrt sum prod int infty leq geq neq approx times cdot quad "
    "qquad displaystyle label mathbf mathit boldsymbol underline overline hat bar vec dot".split()
)
LATEX_CMD_RE = re.compile(r"\\[a-zA-Z]+")
TOKEN_RE = re.compile(r"[a-z][a-z0-9_]{2,}")
HOME_RE = re.compile(r"/home/[A-Za-z0-9_.\-]+")
SECRET_RES = (
    re.compile(r"hf_[A-Za-z0-9]{20,}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
    re.compile(r"(?i)(api[_-]?key|secret[_-]?key|token)\s*[:=]\s*[\"'][A-Za-z0-9_\-]{16,}[\"']"),
)
CAPS = {
    "train": {"pos_per_class": 64, "hard": 560, "easy": 280},
    "val": {"pos_per_class": 24, "hard": 130, "easy": 65},
    "test": {"pos_per_class": 32, "hard": 170, "easy": 85},
}
HARD_AUROC_CEILING = 0.65


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def project_root() -> str:
    return os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def export_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m3-operator-fingerprint", "data")


def manifest_path() -> str:
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), "dataset_manifest.json")


def scrub(text: str) -> str:
    text = HOME_RE.sub("~", text)
    for rx in SECRET_RES:
        text = rx.sub("[REDACTED]", text)
    return text


def tokens(text: str) -> frozenset:
    text = LATEX_CMD_RE.sub(" ", text.lower())
    return frozenset(t for t in TOKEN_RE.findall(text) if t not in STOPWORDS)


def jaccard(a: frozenset, b: frozenset) -> float:
    if not a and not b:
        return 0.0
    return len(a & b) / len(a | b)


def classify_operator(text: str, tags: list) -> str:
    # DB operator_tags are noisy multi-labels; distinctive keyword evidence on the
    # actual text outranks them, otherwise the best-mapped tag class wins.
    candidates = sorted({TAG_TO_OP[t] for t in tags if t in TAG_TO_OP})
    scores = {op: len(rx.findall(text)) for op, rx in OP_RES.items()}
    best = max(OP_CLASSES, key=lambda op: (scores[op], -OP_CLASSES.index(op)))
    if candidates:
        best_cand = max(candidates, key=lambda op: (scores[op], -OP_CLASSES.index(op)))
        if scores[best] >= 1 and scores[best] > scores[best_cand]:
            return best
        return best_cand
    ranked = sorted(scores.values(), reverse=True)
    if scores[best] >= 2 and scores[best] > ranked[1]:
        return best
    return ""


def classify_domain(text: str) -> str:
    scores = {d: len(rx.findall(text)) for d, rx in DOMAIN_RES.items()}
    best = max(DOMAINS, key=lambda d: (scores[d], -DOMAINS.index(d)))
    return best if scores[best] > 0 else "general_math"


def portal_bodies(root: str) -> dict:
    path = os.path.join(root, "cartography", "frontier_portals.md")
    with open(path, "r", encoding="utf-8") as fh:
        txt = fh.read()
    bodies = {}
    parts = re.split(r"^## Portal (\d+) — ", txt, flags=re.M)
    for i in range(1, len(parts) - 1, 2):
        num = int(parts[i])
        body = parts[i + 1].split("\n## ")[0]
        body = re.sub(r"\s+", " ", body).strip()
        bodies[num] = body[:MAX_TEXT]
    return bodies


def quarantine_pairs(root: str) -> list:
    path = os.path.join(root, "cartography", "UNLOCK_FRONTIER.md")
    with open(path, "r", encoding="utf-8") as fh:
        txt = fh.read()
    i, j = txt.find("## 4."), txt.find("## 5.")
    check(0 <= i < j, "UNLOCK_FRONTIER.md section 4 quarantine table not found")
    out = []
    for line in txt[i:j].splitlines():
        if "LAW5" not in line:
            continue
        refs = re.findall(r"`((?:portal|track|repo|pr):[^`]+)`", line)
        if len(refs) >= 2:
            out.append((refs[-2], refs[-1]))
    return sorted(set(out))


def load_anchors(root: str) -> list:
    db = os.path.join(root, "cartography", "epistemic_rag.sqlite")
    bodies = portal_bodies(root)
    anchors = []
    with closing(sqlite3.connect(f"file:{db}?mode=ro", uri=True)) as con:
        rows = con.execute(
            "SELECT id, node_type, title, summary, operator_tags_json FROM nodes "
            "WHERE node_type IN ('portal','track','primary_treatise','exact_operator') "
            "ORDER BY id"
        ).fetchall()
    for nid, ntype, title, summary, tags_json in rows:
        tags = json.loads(tags_json)
        text = title if ntype == "portal" else f"{title} {summary}"
        if ntype == "portal":
            m = re.fullmatch(r"portal:P(\d+)", nid)
            if m and int(m.group(1)) in bodies:
                text = f"{title} {bodies[int(m.group(1))]}"
        text = scrub(re.sub(r"\s+", " ", text).strip())[:MAX_TEXT]
        op = classify_operator(text, tags)
        if not op:
            continue
        anchors.append({
            "source_id": nid, "group": nid, "node_type": ntype,
            "operator_class": op, "domain_label": classify_domain(text),
            "text": text, "operator_tags": sorted(tags),
        })
    return anchors


def split_groups(anchors: list) -> dict:
    groups = sorted({a["group"] for a in anchors})
    assign = {}
    for i, g in enumerate(groups):
        r = i % 20
        assign[g] = "train" if r < 13 else ("val" if r < 16 else "test")
    return assign


def mine_pairs(anchors: list, assign: dict, quarantine: list) -> list:
    by_split = {s: [] for s in SPLITS}
    for a in anchors:
        by_split[assign[a["group"]]].append(a)
    by_id = {a["source_id"]: a for a in anchors}
    tok = {a["source_id"]: tokens(a["text"]) for a in anchors}
    norm = {}
    for a in anchors:
        if a["node_type"] == "track":
            m = re.match(r"track:track-(s\d+)", a["source_id"])
            if m:
                norm[f"track:{m.group(1).upper()}"] = a["source_id"]
        norm[a["source_id"]] = a["source_id"]
    pairs = []
    for split in SPLITS:
        pool = sorted(by_split[split], key=lambda a: a["source_id"])
        caps = CAPS[split]
        pos_cand, hard_cand, easy_cand = [], [], []
        for i in range(len(pool)):
            for j in range(i + 1, len(pool)):
                a, b = pool[i], pool[j]
                jac = jaccard(tok[a["source_id"]], tok[b["source_id"]])
                same_op = a["operator_class"] == b["operator_class"]
                same_dom = a["domain_label"] == b["domain_label"]
                key = (jac, a["source_id"], b["source_id"])
                if same_op and not same_dom:
                    pos_cand.append((key, a, b))
                elif not same_op:
                    hard_cand.append((key, a, b))
                    if not same_dom:
                        easy_cand.append((key, a, b))
        pos_cand.sort(key=lambda x: x[0])
        hard_cand.sort(key=lambda x: (-x[0][0], x[0][1], x[0][2]))
        easy_cand.sort(key=lambda x: x[0])
        chosen = []
        per_class = Counter()
        for key, a, b in pos_cand:
            if per_class[a["operator_class"]] < caps["pos_per_class"]:
                per_class[a["operator_class"]] += 1
                chosen.append(("cross_domain_bridge", 1, key[0], a, b, "mined_low_overlap"))
        hard_ids = set()
        for key, a, b in hard_cand[:caps["hard"]]:
            hard_ids.add((a["source_id"], b["source_id"]))
            chosen.append(("hard_smuggling_neg", 0, key[0], a, b, "mined_high_overlap"))
        pos_mean = (sum(p[2] for p in chosen if p[1] == 1) /
                    max(1, sum(1 for p in chosen if p[1] == 1)))
        n_quar = 0
        for ra, rb in quarantine:
            ia, ib = norm.get(ra), norm.get(rb)
            if ia is None or ib is None or ia == ib:
                continue
            a, b = by_id.get(ia), by_id.get(ib)
            if a is None or b is None or assign[a["group"]] != split or assign[b["group"]] != split:
                continue
            if a["operator_class"] == b["operator_class"]:
                continue
            if a["source_id"] > b["source_id"]:
                a, b = b, a
            key = (a["source_id"], b["source_id"])
            if key in hard_ids:
                continue
            jac = jaccard(tok[a["source_id"]], tok[b["source_id"]])
            if jac < pos_mean:
                continue
            hard_ids.add(key)
            n_quar += 1
            chosen.append(("hard_smuggling_neg", 0, jac, a, b, "unlock_law5_quarantine"))
        for key, a, b in easy_cand[:caps["easy"]]:
            chosen.append(("easy_neg", 0, key[0], a, b, "mined_easy"))
        chosen.sort(key=lambda p: (PAIR_TYPES.index(p[0]), p[3]["operator_class"],
                                   p[2], p[3]["source_id"], p[4]["source_id"]))
        for ptype, label, jac, a, b, prov in chosen:
            pairs.append({
                "split": split, "pair_type": ptype, "label": label,
                "operator_class_a": a["operator_class"], "operator_class_b": b["operator_class"],
                "domain_a": a["domain_label"], "domain_b": b["domain_label"],
                "group_a": a["group"], "group_b": b["group"],
                "source_a": a["source_id"], "source_b": b["source_id"],
                "text_a": a["text"], "text_b": b["text"],
                "lexical_jaccard": round(jac, 6), "provenance": prov,
            })
        check(sum(1 for p in chosen if p[1] == 1) > 0, f"no positives in {split}")
        check(sum(1 for p in chosen if p[0] == "hard_smuggling_neg") > 0, f"no hard negs in {split}")
    for i, p in enumerate(pairs):
        p["id"] = f"m3-{i:06d}"
    return pairs


def auroc(pos_scores: list, neg_scores: list) -> float:
    if not pos_scores or not neg_scores:
        return 0.5
    allv = sorted(pos_scores + neg_scores)
    ranks = {}
    i = 0
    while i < len(allv):
        j = i
        while j + 1 < len(allv) and allv[j + 1] == allv[i]:
            j += 1
        ranks[allv[i]] = (i + j) / 2 + 1
        i = j + 1
    rpos = sum(ranks[s] for s in pos_scores)
    n1, n0 = len(pos_scores), len(neg_scores)
    return (rpos - n1 * (n1 + 1) / 2) / (n1 * n0)


def lexical_baselines(anchors: list, pairs: list) -> dict:
    docs = [tokens(a["text"]) for a in anchors if a["split"] == "train"]
    n = len(docs)
    df = Counter()
    for d in docs:
        df.update(d)
    idf = {t: math.log(1 + (n - c + 0.5) / (c + 0.5)) for t, c in df.items()}
    avglen = sum(len(d) for d in docs) / max(1, n)
    full_tf = {a["source_id"]: Counter(tokens(a["text"])) for a in anchors}
    full_tok = {a["source_id"]: tokens(a["text"]) for a in anchors}

    def bm25(q: str, d: str) -> float:
        tf, dt = full_tf[d], full_tok[d]
        dl = sum(tf.values())
        s = 0.0
        for t in full_tok[q] & dt:
            w = idf.get(t, 0.0)
            f = tf[t]
            s += w * f * 2.5 / (f + 1.5 * (0.25 + 0.75 * dl / max(1.0, avglen)))
        return s

    def tfidf_cos(q: str, d: str) -> float:
        qt, dt = full_tok[q], full_tok[d]
        shared = qt & dt
        num = sum(idf.get(t, 0.0) ** 2 for t in shared)
        nq = sum(idf.get(t, 0.0) ** 2 for t in qt) ** 0.5
        nd = sum(idf.get(t, 0.0) ** 2 for t in dt) ** 0.5
        return num / (nq * nd) if nq and nd else 0.0

    test = [p for p in pairs if p["split"] == "test"]
    out = {}
    for name, fn in (("bm25", bm25), ("tfidf", tfidf_cos)):
        scored = [(p, (fn(p["source_a"], p["source_b"]) + fn(p["source_b"], p["source_a"])) / 2)
                  for p in test]
        pos_all = [s for p, s in scored if p["label"] == 1]
        neg_all = [s for p, s in scored if p["label"] == 0]
        pos_hard = [s for p, s in scored if p["pair_type"] == "cross_domain_bridge"]
        neg_hard = [s for p, s in scored if p["pair_type"] == "hard_smuggling_neg"]
        overall = auroc(pos_all, neg_all)
        hard = auroc(pos_hard, neg_hard)
        check(hard <= HARD_AUROC_CEILING,
              f"{name} hard-slice AUROC {hard:.4f} > {HARD_AUROC_CEILING}: no Law-5 headroom")
        out[name] = {
            "overall_test_auroc": round(overall, 4),
            "hard_slice_auroc": round(hard, 4),
            "n_pos": len(pos_all), "n_neg": len(neg_all),
            "n_pos_hard_slice": len(pos_hard), "n_hard_neg": len(neg_hard),
        }
    return out


def build(root: str | None = None) -> tuple:
    root = root or project_root()
    anchors = load_anchors(root)
    check(len(OP_CLASSES) == 16, "taxonomy must have 16 primitives")
    covered = {a["operator_class"] for a in anchors}
    check(covered == set(OP_CLASSES), f"operator classes missing anchors: {set(OP_CLASSES) - covered}")
    assign = split_groups(anchors)
    for a in anchors:
        a["split"] = assign[a["group"]]
    pairs = mine_pairs(anchors, assign, quarantine_pairs(root))
    baselines = lexical_baselines(anchors, pairs)
    for split in SPLITS:
        sp = [p for p in pairs if p["split"] == split]
        pos = [p["lexical_jaccard"] for p in sp if p["pair_type"] == "cross_domain_bridge"]
        hard = [p["lexical_jaccard"] for p in sp if p["pair_type"] == "hard_smuggling_neg"]
        check(sum(hard) / len(hard) >= sum(pos) / len(pos),
              f"{split}: hard negatives not lexically harder than positives")
    corpus_lines = [json.dumps(p, sort_keys=True, ensure_ascii=False) for p in pairs]
    corpus_bytes = ("\n".join(corpus_lines) + "\n").encode("utf-8")
    sha = hashlib.sha256(corpus_bytes).hexdigest()
    src_sha = {}
    for rel in ("cartography/frontier_portals.md", "cartography/UNLOCK_FRONTIER.md",
                "cartography/epistemic_rag.sqlite"):
        with open(os.path.join(root, rel), "rb") as fh:
            src_sha[rel] = hashlib.sha256(fh.read()).hexdigest()
    pair_counts = {s: {t: sum(1 for p in pairs if p["split"] == s and p["pair_type"] == t)
                       for t in PAIR_TYPES} for s in SPLITS}
    overlap = {}
    for s in SPLITS:
        overlap[s] = {}
        for t in PAIR_TYPES:
            vals = [p["lexical_jaccard"] for p in pairs if p["split"] == s and p["pair_type"] == t]
            overlap[s][t] = round(sum(vals) / len(vals), 6) if vals else None
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "stage": "M3a",
        "model": "aletheia-operator-fingerprint",
        "seed": SEED,
        "taxonomy": TAXONOMY,
        "tag_to_operator": TAG_TO_OP,
        "n_anchors": len(anchors),
        "anchor_source_counts": dict(Counter(a["node_type"] for a in anchors)),
        "anchor_class_counts": dict(sorted(Counter(a["operator_class"] for a in anchors).items())),
        "anchor_domain_counts": dict(sorted(Counter(a["domain_label"] for a in anchors).items())),
        "n_pairs": len(pairs),
        "split_policy": "strict source-grouped: sorted groups, i%20<13 train, <16 val, else test (65/15/20); zero portal/track overlap; pairs only within split",
        "split_counts": {s: sum(1 for p in pairs if p["split"] == s) for s in SPLITS},
        "anchor_split_counts": {s: sum(1 for a in anchors if a["split"] == s) for s in SPLITS},
        "pair_type_counts": pair_counts,
        "mean_lexical_jaccard": overlap,
        "lexical_null_baseline_test": baselines,
        "hard_auroc_ceiling": HARD_AUROC_CEILING,
        "corpus_sha256": sha,
        "export_relpath": "hf-releases/aletheia-micromodels/m3-operator-fingerprint/data/operator_pairs.jsonl",
        "source_sha256": src_sha,
        "group_split": assign,
    }
    return pairs, manifest, corpus_bytes


def main(argv: list | None = None) -> int:
    ap = argparse.ArgumentParser(description="M3a operator-fingerprint contrastive corpus builder")
    ap.add_argument("--export-dir", default=export_dir())
    ap.add_argument("--manifest-path", default=manifest_path())
    ap.add_argument("--verify-only", action="store_true",
                    help="rebuild in memory and verify SHA-256 against existing export")
    args = ap.parse_args(argv)
    pairs, manifest, corpus_bytes = build()
    man_bytes = (json.dumps(manifest, sort_keys=True, ensure_ascii=False, indent=1) + "\n").encode("utf-8")
    if args.verify_only:
        with open(os.path.join(args.export_dir, "operator_pairs.jsonl"), "rb") as fh:
            check(hashlib.sha256(fh.read()).hexdigest() == manifest["corpus_sha256"],
                  "exported corpus SHA-256 mismatch on rebuild")
        with open(args.manifest_path, "rb") as fh:
            check(fh.read() == man_bytes, "manifest not bit-identical on rebuild")
        print(f"M3a verify-only PASS: {len(pairs)} pairs, sha256={manifest['corpus_sha256']}")
        return 0
    os.makedirs(args.export_dir, exist_ok=True)
    with open(os.path.join(args.export_dir, "operator_pairs.jsonl"), "wb") as fh:
        fh.write(corpus_bytes)
    with open(args.manifest_path, "wb") as fh:
        fh.write(man_bytes)
    print(f"M3a built: {manifest['n_anchors']} anchors, {len(pairs)} pairs "
          f"({manifest['split_counts']}), sha256={manifest['corpus_sha256']}")
    print(f"lexical null hard-slice AUROC: bm25={manifest['lexical_null_baseline_test']['bm25']['hard_slice_auroc']} "
          f"tfidf={manifest['lexical_null_baseline_test']['tfidf']['hard_slice_auroc']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
