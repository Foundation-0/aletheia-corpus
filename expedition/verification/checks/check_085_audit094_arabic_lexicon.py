"""Independent zero-shared-code corpus + SymPy + adversarial check for AUDIT-094
(Wave 3b Lane B: bayt-al-hikma-arabic-lexicon).

Pure read-only verification. Zero bare assert statements. Zero floats in JSON output.
Runs bit-identically under -B, -O -B, and -B -W error.
"""

from collections import Counter, defaultdict
import copy
from fractions import Fraction
import hashlib
import json
import math
import os
import re
import sys

import sympy as sp

WORK_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/bayt-al-hikma-arabic-lexicon"
CORPUS_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/repos/arabic"

EXPECTED_FILES = (
    "arabic_lexicon_oracle.py",
    "arabic_lexicon_audit.py",
    "test_arabic_lexicon_r5.py",
    "arabic_lexicon_certificate.json",
    "ARABIC_LEXICON_TOPOLOGY_REPORT.md",
)

EXPECTED_CORPORA = {
    "arabic_morphology_quranic-corpus/quranic-corpus-morphology-0.4.txt":
        "a1d12923815341face765083805d2148ed2d9f5cc3f7d6665219d887675d8c46",
    "openiti_controls/antara_muallaqa.txt":
        "e346bde4145972d7ef243777cf6a02ced4ec96e0ddf402d5ad7f21b6d029eb38",
    "openiti_controls/ibn_muqaffa_adab_kabir.txt":
        "7b6aa0a311465a28ae5f52b04c919fd89118e8b29cb283ac96a71710c62381b1",
    "openiti_controls/ibn_muqaffa_kalila.txt":
        "0b55371e4c69f44ffb5a1876b11e174398f3f84f400302c24007bdf1004afdc9",
    "openiti_controls/imru_al_qays_diwan.txt":
        "7236a43a2309e92f556f6347d3b2279100eab606405563b2f07e9c54d1bd04d7",
    "openiti_controls/tarafa_diwan.txt":
        "bde2655e74a09670c78decab34573e2913f2ba9e90b04438fc65410a49aedf38",
    "tanzil-en.pickthall.txt":
        "4aabbfa9d96796f5a6b0217d2c39dce1a3084f772bf6f2650e37082a774e3cc7",
    "tanzil-en.sahih.txt":
        "a1778a1a56695d9b59ae910809ec46d9f4a55f05961de51cd56e6ebcf9040883",
    "tanzil-quran-uthmani.txt":
        "bf4f57b968d03f4131c070b1e285da9be0e0a108a21c910e872801ca273312c8",
}

TARGET_ROOTS = (
    "ftq", "rtq", "sbH", "flk", "kwr", "wsE", "mdd", "qdr",
    "zwj", "Erj", "nzl", "xlq", "Amr", "Hqq", "wzn",
)

OP_CLASSES = {
    "I": "GROUND_I",
    "II": "CAUS_INTENS_II_III_IV",
    "III": "CAUS_INTENS_II_III_IV",
    "IV": "CAUS_INTENS_II_III_IV",
    "V": "REFL_RECIP_V_VI_VII_VIII",
    "VI": "REFL_RECIP_V_VI_VII_VIII",
    "VII": "REFL_RECIP_V_VI_VII_VIII",
    "VIII": "REFL_RECIP_V_VI_VII_VIII",
    "IX": "STAT_ESTIM_IX_X",
    "X": "STAT_ESTIM_IX_X",
}

TRANSITION_PAIRS = (
    ("I", "IV"), ("I", "II"), ("II", "V"), ("III", "VI"),
    ("I", "VIII"), ("I", "X"), ("IV", "X"),
)

# Independent copies of normalization constants (zero import from audited code for computation)
_DIAC_RE = re.compile(r"[\u0610-\u061a\u064b-\u065f\u0670\u06d6-\u06ed\u0640]")
_AR_RE = re.compile(r"[\u0621-\u063a\u0641-\u064a]")
_EN_RE = re.compile(r"[a-z]+")
_NOISE_RE = re.compile(r"PageV\d+P\d+|ms\d+|%~~%|~%")
_VF_RE = re.compile(r"(?:^|\|)\((II|III|IV|V|VI|VII|VIII|IX|X|XI|XII)\)(?:\||$)")
_ROOT_RE = re.compile(r"ROOT:([^|]+)")
_LEM_RE = re.compile(r"LEM:([^|]+)")

_PREFS = (
    "\u0648\u0627\u0644", "\u0641\u0627\u0644", "\u0628\u0627\u0644", "\u0643\u0627\u0644",
    "\u0644\u0644", "\u0627\u0644", "\u0648\u0628", "\u0641\u0628", "\u0648\u0644", "\u0641\u0644",
    "\u0648", "\u0641", "\u0628", "\u0643", "\u0644",
)
_SUFFS = (
    "\u0647\u0645\u0627", "\u0647\u0645", "\u0647\u0646", "\u0643\u0645", "\u0643\u0646",
    "\u0646\u0627", "\u0647\u0627", "\u0648\u0646", "\u064a\u0646", "\u0627\u0646",
    "\u0627\u062a", "\u0648\u0627", "\u062a\u0645", "\u062a\u0646", "\u0646\u064a",
    "\u0647", "\u0643", "\u064a", "\u062a",
)
_STOPS = frozenset({
    "that", "this", "with", "from", "have", "were", "they", "them", "their",
    "then", "than", "when", "what", "which", "will", "would", "there", "been",
    "into", "upon", "unto", "over", "only", "also", "more", "most", "some",
    "such", "your", "ours", "shall", "should", "could", "those", "these",
    "being", "about", "after", "before", "against", "between", "through",
    "during", "without", "because", "while", "where", "whom", "whose",
    "indeed", "verily", "surely", "said", "says", "does", "done", "made",
    "make", "come", "came", "give", "gave", "take", "took", "know", "knew",
    "himself", "themselves", "ourselves", "yourselves", "thee", "thou",
    "hath", "doth", "shalt", "hast", "wilt", "therein", "thereof", "thereto",
    "thereon", "whereas", "wherein", "whereof", "allah", "lord", "except",
})


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def find_floats(obj, path="$"):
    hits = []
    if isinstance(obj, (float, complex)):
        hits.append(path)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(find_floats(k, f"{path}.<k>"))
            hits.extend(find_floats(v, f"{path}.{k}"))
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            hits.extend(find_floats(item, f"{path}[{i}]"))
    return hits


def ind_rasm(tok):
    w = _DIAC_RE.sub("", tok)
    for a, b in (
        ("\u0671", "\u0627"), ("\u0623", "\u0627"), ("\u0625", "\u0627"),
        ("\u0622", "\u0627"), ("\u0649", "\u064a"), ("\u0629", "\u0647"),
    ):
        w = w.replace(a, b)
    return "".join(_AR_RE.findall(w))


def ind_stem_ar(tok):
    r = ind_rasm(tok)
    if len(r) <= 3:
        return r
    for p in _PREFS:
        if r.startswith(p) and len(r) - len(p) >= 3:
            r = r[len(p):]
            break
    for s in _SUFFS:
        if r.endswith(s) and len(r) - len(s) >= 3:
            r = r[:-len(s)]
            break
    return r


def ind_en_stems(text):
    res = set()
    for w in _EN_RE.findall(text.lower()):
        if len(w) < 4 or w in _STOPS:
            continue
        if len(w) >= 7 and w.endswith("ing"):
            w = w[:-3]
            if w[-1] == w[-2]:
                w = w[:-1]
        elif len(w) >= 6 and w.endswith("ed"):
            w = w[:-2]
            if w[-1] == w[-2]:
                w = w[:-1]
        elif len(w) >= 6 and w.endswith("es"):
            w = w[:-2]
        elif len(w) >= 5 and w.endswith("s"):
            w = w[:-1]
        if len(w) >= 4 and w not in _STOPS:
            res.add(w)
    return res


def ind_fnv1a(s):
    h = 2166136261
    for b in s.encode("utf-8"):
        h = ((h ^ b) * 16777619) & 0xFFFFFFFF
    return h


def ind_shuffle(seq, seed):
    x = seed & 0xFFFFFFFFFFFFFFFF
    arr = list(seq)
    for i in range(len(arr) - 1, 0, -1):
        x = (6364136223846793005 * x + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        j = (x >> 33) % (i + 1)
        arr[i], arr[j] = arr[j], arr[i]
    return arr


def ind_strat_shuffle(items, classes, seed):
    buckets = defaultdict(list)
    for idx, cls in enumerate(classes):
        buckets[cls].append(idx)
    out = list(items)
    for cls in sorted(buckets.keys()):
        idxs = buckets[cls]
        sh = ind_shuffle([items[i] for i in idxs], seed ^ ind_fnv1a(cls))
        for i, v in zip(idxs, sh):
            out[i] = v
    return out


def ind_dec6(rat):
    """Exact half-up 6-decimal formatting via SymPy Rational."""
    q = sp.Rational(rat)
    neg = q < 0
    mag = -q if neg else q
    scale = 10 ** 6
    quot, rem = divmod(int(mag.p) * scale, int(mag.q))
    if rem * 2 >= int(mag.q):
        quot += 1
    whole, frac = divmod(quot, scale)
    sign = "-" if (neg and quot > 0) else ""
    return f"{sign}{whole}.{frac:06d}"


def ind_rat_str(rat):
    q = sp.Rational(rat)
    return f"{int(q.p)}/{int(q.q)}"


def ind_read_tanzil(rel):
    verses = {}
    with open(os.path.join(CORPUS_DIR, rel), "r", encoding="utf-8") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            a, b, c = s.split("|", 2)
            verses[(int(a), int(b))] = c
    return verses


def ind_read_openiti(rel):
    stems = []
    body = False
    with open(os.path.join(CORPUS_DIR, rel), "r", encoding="utf-8") as f:
        for raw in f:
            ln = raw.strip()
            if not body:
                if ln.startswith("#META#Header#End#"):
                    body = True
                continue
            if not ln or ln.startswith("###"):
                continue
            for tok in _NOISE_RE.sub(" ", ln).split():
                if ind_rasm(tok):
                    stems.append(ind_stem_ar(tok))
    return stems


def ind_wr_renyi2(pairs):
    by_r = defaultdict(Counter)
    for r, vf in pairs:
        by_r[r][vf] += 1
    u = sum(sum(c * c for c in cnt.values()) for cnt in by_r.values())
    d = sum(sum(cnt.values()) ** 2 for cnt in by_r.values())
    return [u, d]


def ind_freq_strat(pairs, seed):
    rs = [p[0] for p in pairs]
    vfs = [p[1] for p in pairs]
    rf = Counter(rs)
    bins = ["B1" if rf[r] <= 2 else ("B2" if rf[r] <= 10 else ("B3" if rf[r] <= 50 else "B4")) for r in rs]
    return list(zip(rs, ind_strat_shuffle(vfs, bins, seed)))


def ind_block_r2(seq, w=20):
    nb = len(seq) // w
    num = 0
    for i in range(nb - 1):
        ca = Counter(seq[i * w:(i + 1) * w])
        cb = Counter(seq[(i + 1) * w:(i + 2) * w])
        for tok in ca.keys() & cb.keys():
            num += ca[tok] * cb[tok]
    return [num, (nb - 1) * w * w]


def verify_raw_corpora_and_sympy(cert):
    # 1. Corpus SHA-256 verification
    corpus_ok = {}
    for rel, exp in sorted(EXPECTED_CORPORA.items()):
        actual = sha256_file(os.path.join(CORPUS_DIR, rel))
        corpus_ok[rel] = (actual == exp and cert["pinned_corpus_sha256"].get(rel) == exp)

    # 2. Parse Leeds v0.4 independently
    all_roots = set()
    root_vf = defaultdict(Counter)
    vp_all, vp_odd, vp_even = [], [], []
    f_xi = f_xii = no_lem_count = 0
    verse_roots = defaultdict(set)
    verse_root_lems = defaultdict(lambda: defaultdict(set))
    root_verses = defaultdict(set)
    root_occs = Counter()
    root_lems = defaultdict(set)

    with open(os.path.join(CORPUS_DIR, "arabic_morphology_quranic-corpus/quranic-corpus-morphology-0.4.txt"),
              "r", encoding="utf-8") as f:
        for raw in f:
            if not raw or raw.startswith("#") or raw.startswith("LOCATION"):
                continue
            parts = raw.rstrip("\r\n").split("\t")
            if len(parts) < 4:
                continue
            loc, _, tag, feat = parts[0], parts[1], parts[2], parts[3]
            rm = _ROOT_RE.search(feat)
            if not rm:
                continue
            root = rm.group(1)
            lm = _LEM_RE.search(feat)
            lem = lm.group(1) if lm else ""
            if not lem:
                no_lem_count += 1
            s_num, v_num = (int(x) for x in loc.strip("()").split(":")[:2])
            all_roots.add(root)
            verse_roots[(s_num, v_num)].add(root)
            if lem:
                verse_root_lems[(s_num, v_num)][root].add(lem)
                root_lems[root].add(lem)
            root_verses[root].add((s_num, v_num))
            root_occs[root] += 1
            if tag == "V":
                vm = _VF_RE.search(feat)
                vf = vm.group(1) if vm else "I"
                if vf == "XI":
                    f_xi += 1
                elif vf == "XII":
                    f_xii += 1
                elif vf in OP_CLASSES:
                    root_vf[root][vf] += 1
                    vp_all.append((root, vf))
                    (vp_odd if s_num % 2 == 1 else vp_even).append((root, vf))

    # Pillar 1 independent verification
    p1 = cert["pillar1_wazn_agency_and_renyi2"]
    v_roots = sorted(root_vf.keys())
    poly_roots = sum(1 for r in v_roots if len(root_vf[r]) >= 2)
    op_counts = dict(Counter(OP_CLASSES[vf] for _, vf in vp_all))
    trans_counts = {
        f"{a}+{b}": sum(1 for r in v_roots if a in root_vf[r] and b in root_vf[r])
        for a, b in TRANSITION_PAIRS
    }
    wr_ind = {
        "all_obs": ind_wr_renyi2(vp_all),
        "all_t4a": ind_wr_renyi2(list(zip([x[0] for x in vp_all], ind_shuffle([x[1] for x in vp_all], 20260941)))),
        "all_t4b": ind_wr_renyi2(ind_freq_strat(vp_all, 20260942)),
        "odd_obs": ind_wr_renyi2(vp_odd),
        "odd_t4b": ind_wr_renyi2(ind_freq_strat(vp_odd, 20260945)),
        "even_obs": ind_wr_renyi2(vp_even),
        "even_t4b": ind_wr_renyi2(ind_freq_strat(vp_even, 20260946)),
    }

    # OpenITI + Uthmani controls
    uth = ind_read_tanzil("tanzil-quran-uthmani.txt")
    sah = ind_read_tanzil("tanzil-en.sahih.txt")
    pic = ind_read_tanzil("tanzil-en.pickthall.txt")
    tanzil_keys_match = (len(uth) == 6236 and set(uth) == set(sah) == set(pic))

    q_stems = [ind_stem_ar(t) for k in sorted(uth) for t in uth[k].split() if ind_rasm(t)]
    kalila = ind_read_openiti("openiti_controls/ibn_muqaffa_kalila.txt")
    adab = ind_read_openiti("openiti_controls/ibn_muqaffa_adab_kabir.txt")
    poetry = (
        ind_read_openiti("openiti_controls/imru_al_qays_diwan.txt")
        + ind_read_openiti("openiti_controls/tarafa_diwan.txt")
        + ind_read_openiti("openiti_controls/antara_muallaqa.txt")
    )
    ctrl_ind_match = True
    for cname, seq in (
        ("quran_stem", q_stems),
        ("kalila_prose", kalila),
        ("adab_prose", adab),
        ("poetry_pooled", poetry),
    ):
        cnt = Counter(seq)
        g_pair = [sum(c * c for c in cnt.values()), len(seq) ** 2]
        o_pair = ind_block_r2(seq, 20)
        n_pair = ind_block_r2(ind_shuffle(seq, 20260943), 20)
        c_cert = p1["controls_renyi2"][cname]
        g_q = sp.Rational(g_pair[0], g_pair[1])
        d2_q = sp.Rational(1, 1) / g_q
        lift_q = sp.Rational(o_pair[0], o_pair[1]) / sp.Rational(n_pair[0], n_pair[1])
        if not (
            c_cert["global_c2_pair"] == g_pair
            and c_cert["w20_obs_pair"] == o_pair
            and c_cert["w20_t4a_pair"] == n_pair
            and c_cert["effective_d2_exact"] == ind_rat_str(d2_q)
            and c_cert["effective_d2_dec6"] == ind_dec6(d2_q)
            and c_cert["w20_lift_exact"] == ind_rat_str(lift_q)
            and c_cert["w20_lift_dec6"] == ind_dec6(lift_q)
        ):
            ctrl_ind_match = False

    p1_match = (
        p1["total_unique_roots"] == len(all_roots) == 1642
        and p1["verb_roots"] == len(v_roots) == 942
        and p1["poly_wazn_roots"] == poly_roots == 349
        and p1["verb_tokens_i_x"] == len(vp_all) == 19347
        and p1["form_xii_tokens"] == f_xii == 9
        and f_xi == 0
        and no_lem_count == 0
        and p1["op_class_counts"] == op_counts
        and p1["transition_pair_counts"] == trans_counts
        and p1["within_root_renyi2_pairs"] == wr_ind
        and all(
            p1["within_root_renyi2_exact"][k] == ind_rat_str(sp.Rational(v[0], v[1]))
            and p1["within_root_renyi2_dec6"][k] == ind_dec6(sp.Rational(v[0], v[1]))
            for k, v in wr_ind.items()
        )
        and ctrl_ind_match
    )

    # Pillar 2 independent verification
    tset = frozenset(TARGET_ROOTS)
    vkeys = sorted(verse_roots.keys())
    flat = []
    vlens = []
    for k in vkeys:
        rs = sorted(verse_roots[k])
        vlens.append(len(rs))
        flat.extend(rs)
    shuf = ind_shuffle(flat, 20260944)
    null_v = {}
    pos = 0
    for k, ln in zip(vkeys, vlens):
        null_v[k] = set(shuf[pos:pos + ln])
        pos += ln
    top10 = frozenset(r for r, _ in root_occs.most_common(10))

    def mk_ctx(vr_map, split=None):
        out = {r: Counter() for r in tset}
        for (sn, _), rset in vr_map.items():
            if split == "odd" and sn % 2 != 1:
                continue
            if split == "even" and sn % 2 != 0:
                continue
            for r in (rset & tset):
                for nb in rset:
                    if nb != r and nb not in top10:
                        out[r][nb] += 1
        return out

    def r2_ctx(cdict):
        return [
            sum(sum(c * c for c in cnt.values()) for cnt in cdict.values() if cnt),
            sum(sum(cnt.values()) ** 2 for cnt in cdict.values() if cnt),
        ]

    def jac_ctx(cdict, keys):
        inter = union = 0
        kl = sorted(keys)
        for i in range(len(kl)):
            c1 = cdict[kl[i]]
            for j in range(i + 1, len(kl)):
                c2 = cdict[kl[j]]
                for w in c1.keys() | c2.keys():
                    a, b = c1[w], c2[w]
                    inter += a if a < b else b
                    union += a if a > b else b
        return [inter, union]

    def cooc(vr_map, split=None):
        co = tot = 0
        for (sn, _), rset in vr_map.items():
            if split == "odd" and sn % 2 != 1:
                continue
            if split == "even" and sn % 2 != 0:
                continue
            h = len(rset & tset)
            if h >= 1:
                tot += 1
                if h >= 2:
                    co += 1
        return [co, tot]

    multi_t = frozenset(r for r in TARGET_ROOTS if len(root_verses[r]) >= 9)
    p2_ind = {
        "ctx_r2_all": r2_ctx(mk_ctx(verse_roots)),
        "ctx_r2_null": r2_ctx(mk_ctx(null_v)),
        "ctx_r2_odd": r2_ctx(mk_ctx(verse_roots, "odd")),
        "ctx_r2_odd_null": r2_ctx(mk_ctx(null_v, "odd")),
        "ctx_r2_even": r2_ctx(mk_ctx(verse_roots, "even")),
        "ctx_r2_even_null": r2_ctx(mk_ctx(null_v, "even")),
        "ctx_jaccard_all": jac_ctx(mk_ctx(verse_roots), multi_t),
        "ctx_jaccard_null": jac_ctx(mk_ctx(null_v), multi_t),
        "ctx_jaccard_odd": jac_ctx(mk_ctx(verse_roots, "odd"), multi_t),
        "ctx_jaccard_odd_null": jac_ctx(mk_ctx(null_v, "odd"), multi_t),
        "ctx_jaccard_even": jac_ctx(mk_ctx(verse_roots, "even"), multi_t),
        "ctx_jaccard_even_null": jac_ctx(mk_ctx(null_v, "even"), multi_t),
        "cooccur_all": cooc(verse_roots),
        "cooccur_null": cooc(null_v),
        "cooccur_odd": cooc(verse_roots, "odd"),
        "cooccur_odd_null": cooc(null_v, "odd"),
        "cooccur_even": cooc(verse_roots, "even"),
        "cooccur_even_null": cooc(null_v, "even"),
    }
    p2 = cert["pillar2_context_neighborhood_topology"]
    p2_lifts_ok = True
    for split, a_k, n_k in (
        ("all", "ctx_r2_all", "ctx_r2_null"),
        ("odd", "ctx_r2_odd", "ctx_r2_odd_null"),
        ("even", "ctx_r2_even", "ctx_r2_even_null"),
    ):
        lq = sp.Rational(*p2_ind[a_k]) / sp.Rational(*p2_ind[n_k])
        if p2["ctx_r2_lifts_exact"][split] != ind_rat_str(lq) or p2["ctx_r2_lifts_dec6"][split] != ind_dec6(lq):
            p2_lifts_ok = False
    # Exact algebraic Jaccard split-sum identity check
    jac_sum_obs_exact = (
        sum(p2_ind["ctx_jaccard_all"])
        == sum(p2_ind["ctx_jaccard_odd"]) + sum(p2_ind["ctx_jaccard_even"])
        == 112057
    )
    jac_sum_null_exact = (
        sum(p2_ind["ctx_jaccard_null"])
        == sum(p2_ind["ctx_jaccard_odd_null"]) + sum(p2_ind["ctx_jaccard_even_null"])
        == 108163
    )
    p2_match = (p2["pairs"] == p2_ind and p2_lifts_ok and jac_sum_obs_exact and jac_sum_null_exact)

    # Pillar 3 independent verification
    s_stems = {k: ind_en_stems(v) for k, v in sah.items()}
    p_stems = {k: ind_en_stems(v) for k, v in pic.items()}
    sh_keys = ind_shuffle(sorted(sah.keys()), 2026097)
    bg_s = sum(1 for i in range(1000) if not (s_stems[sh_keys[2 * i]] & s_stems[sh_keys[2 * i + 1]]))
    bg_p = sum(1 for i in range(1000) if not (p_stems[sh_keys[2 * i]] & p_stems[sh_keys[2 * i + 1]]))

    p3 = cert["pillar3_two_layer_projection_defect"]
    per_root_ok = True
    tot_pairs = tot_same = tot_cross = 0
    s_same_tot = s_cross_tot = p_same_tot = p_cross_tot = 0
    ml_tested = ml_s = ml_p = 0
    turan_all_hold = True

    for idx, root in enumerate(TARGET_ROOTS):
        vs = sorted(root_verses[root])
        n = len(vs)
        same_p = cross_p = ssl = scl = psl = pcl = 0
        for i in range(n):
            k1 = vs[i]
            for j in range(i + 1, n):
                k2 = vs[j]
                sz = not (s_stems[k1] & s_stems[k2])
                pz = not (p_stems[k1] & p_stems[k2])
                if verse_root_lems[k1][root] & verse_root_lems[k2][root]:
                    same_p += 1
                    ssl += int(sz)
                    psl += int(pz)
                else:
                    cross_p += 1
                    scl += int(sz)
                    pcl += int(pz)
        rec = p3["per_root"][idx]
        L = len(root_lems[root])
        q_t, r_t = divmod(n, L)
        turan_min = r_t * ((q_t + 1) * q_t // 2) + (L - r_t) * (q_t * (q_t - 1) // 2)
        if same_p < turan_min:
            turan_all_hold = False
        if not (
            rec["root"] == root
            and rec["occurrences"] == root_occs[root]
            and rec["verse_count"] == n
            and rec["unique_lemmas"] == L
            and rec["total_pairs"] == n * (n - 1) // 2
            and rec["same_lemma_pairs"] == same_p
            and rec["cross_lemma_pairs"] == cross_p
            and rec["sahih_same_lost"] == ssl
            and rec["sahih_cross_lost"] == scl
            and rec["pickthall_same_lost"] == psl
            and rec["pickthall_cross_lost"] == pcl
            and rec["sahih_lost_pairs"] == ssl + scl
            and rec["pickthall_lost_pairs"] == psl + pcl
        ):
            per_root_ok = False
        tot_pairs += same_p + cross_p
        tot_same += same_p
        tot_cross += cross_p
        s_same_tot += ssl
        s_cross_tot += scl
        p_same_tot += psl
        p_cross_tot += pcl
        if same_p > 0 and cross_p > 0:
            ml_tested += 1
            if sp.Rational(scl, cross_p) > sp.Rational(ssl, same_p):
                ml_s += 1
            if sp.Rational(pcl, cross_p) > sp.Rational(psl, same_p):
                ml_p += 1

    p3_match = (
        per_root_ok
        and turan_all_hold
        and p3["bg_unrelated_sahih_pair"] == [bg_s, 1000] == [897, 1000]
        and p3["bg_unrelated_pickthall_pair"] == [bg_p, 1000] == [923, 1000]
        and p3["pooled_total_pairs"] == tot_pairs == 131343
        and p3["pooled_same_lemma_pairs"] == tot_same == 77081
        and p3["pooled_cross_lemma_pairs"] == tot_cross == 54262
        and p3["sahih_overall_loss_exact"] == ind_rat_str(sp.Rational(s_same_tot + s_cross_tot, tot_pairs))
        and p3["pickthall_overall_loss_exact"] == ind_rat_str(sp.Rational(p_same_tot + p_cross_tot, tot_pairs))
        and p3["sahih_same_lemma_loss_exact"] == ind_rat_str(sp.Rational(s_same_tot, tot_same))
        and p3["pickthall_same_lemma_loss_exact"] == ind_rat_str(sp.Rational(p_same_tot, tot_same))
        and p3["sahih_cross_lemma_loss_exact"] == ind_rat_str(sp.Rational(s_cross_tot, tot_cross))
        and p3["pickthall_cross_lemma_loss_exact"] == ind_rat_str(sp.Rational(p_cross_tot, tot_cross))
        and p3["multi_lemma_roots_tested"] == ml_tested == 12
        and p3["multi_lemma_sahih_strict_count"] == ml_s == 12
        and p3["multi_lemma_pickthall_strict_count"] == ml_p == 12
    )

    return {
        "corpora_sha256_all_ok": all(corpus_ok.values()),
        "corpora_checked": len(corpus_ok),
        "tanzil_keys_match": tanzil_keys_match,
        "pillar1_exact_match": p1_match,
        "pillar2_exact_match": p2_match,
        "pillar2_jaccard_split_conservation_exact": jac_sum_obs_exact and jac_sum_null_exact,
        "pillar3_exact_match": p3_match,
        "turan_bound_holds_all_15_roots": turan_all_hold,
    }


def run_adversarial_probes():
    sys.path.insert(0, WORK_DIR)
    import arabic_lexicon_audit as A
    import arabic_lexicon_oracle as O

    with open(os.path.join(WORK_DIR, "arabic_lexicon_certificate.json"), "r", encoding="utf-8") as f:
        live_cert = json.load(f)
    st_cert = A.run_audit(standalone=True)
    body_parity = (
        {k: v for k, v in live_cert.items() if k not in ("mode", "certificate_sha256")}
        == {k: v for k, v in st_cert.items() if k not in ("mode", "certificate_sha256")}
    )

    fx = copy.deepcopy(A.STANDALONE_FIXTURE)

    def call_p1(m):
        return O.audit_wazn_agency_matrix_and_renyi2_exact(
            m["total_unique_roots"], m["verb_roots"], m["poly_wazn_roots"],
            m["verb_tokens_i_x"], m["form_xii_tokens"], m["op_class_counts"],
            m["transition_pair_counts"], m["within_root_renyi2_pairs"],
            m["control_renyi2_metrics"],
        )

    bypasses = {}

    # LEX-BUG-01a: Impossible wr_renyi2=[1,1]/[0,1] for N=19347, R=942, poly=349
    m = copy.deepcopy(fx)
    m["within_root_renyi2_pairs"] = {
        "all_obs": [1, 1], "all_t4a": [0, 1], "all_t4b": [0, 1],
        "odd_obs": [1, 1], "odd_t4b": [0, 1], "even_obs": [1, 1], "even_t4b": [0, 1],
    }
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_01a_wr_unit_denom_zero_null"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_01a_wr_unit_denom_zero_null"] = False

    # LEX-BUG-01b: all_obs=[6678331, 6678331] (zero poly-wazn gap despite poly_wazn_roots=349)
    m = copy.deepcopy(fx)
    m["within_root_renyi2_pairs"]["all_obs"] = [6678331, 6678331]
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_01b_wr_zero_poly_gap"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_01b_wr_zero_poly_gap"] = False

    # LEX-BUG-01c: 10-form Cauchy-Schwarz violation (all_t4a=[1, 6678331] < 1/10)
    m = copy.deepcopy(fx)
    m["within_root_renyi2_pairs"]["all_t4a"] = [1, 6678331]
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_01c_wr_below_one_tenth_10form_floor"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_01c_wr_below_one_tenth_10form_floor"] = False

    # LEX-BUG-01d: split-half quadratic violation (odd_d + even_d = 10M > all_d = 6.67M)
    m = copy.deepcopy(fx)
    m["within_root_renyi2_pairs"]["odd_obs"] = [4500000, 5000000]
    m["within_root_renyi2_pairs"]["odd_t4b"] = [2500000, 5000000]
    m["within_root_renyi2_pairs"]["even_obs"] = [4500000, 5000000]
    m["within_root_renyi2_pairs"]["even_t4b"] = [2500000, 5000000]
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_01d_wr_split_denom_exceeds_all"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_01d_wr_split_denom_exceeds_all"] = False

    # LEX-BUG-02a: STAT_ESTIM_IX_X=1 alongside I+X=42, IV+X=41 (42 Form-X roots from 1 token!)
    m = copy.deepcopy(fx)
    m["op_class_counts"]["GROUND_I"] += 373
    m["op_class_counts"]["STAT_ESTIM_IX_X"] = 1
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_02a_transition_exceeds_op_class"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_02a_transition_exceeds_op_class"] = False

    # LEX-BUG-02b: impossible global_c2=[1, 1000000] (sum c_i^2 = 1 < N = 1000)
    m = copy.deepcopy(fx)
    m["control_renyi2_metrics"]["poetry_pooled"]["global_c2"] = [1, 1000000]
    try:
        r = call_p1(m)
        bypasses["LEX_BUG_02b_impossible_global_c2_pair"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_02b_impossible_global_c2_pair"] = False

    # LEX-BUG-03a: Pillar 2 Jaccard exact split conservation breach
    cm = copy.deepcopy(fx["context_metrics"])
    cm["ctx_jaccard_all"] = [1, 100]
    cm["ctx_jaccard_null"] = [2, 100]
    try:
        r = O.audit_context_neighborhood_topology_exact(cm)
        bypasses["LEX_BUG_03a_p2_jaccard_split_conservation"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_03a_p2_jaccard_split_conservation"] = False

    # LEX-BUG-03b: Pillar 2 ctx_r2 quadratic split conservation breach
    cm = copy.deepcopy(fx["context_metrics"])
    cm["ctx_r2_all"] = [6, 1000]
    cm["ctx_r2_null"] = [5, 1000]
    try:
        r = O.audit_context_neighborhood_topology_exact(cm)
        bypasses["LEX_BUG_03b_p2_ctx_r2_split_conservation"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_03b_p2_ctx_r2_split_conservation"] = False

    # LEX-BUG-04: Pillar 3 Turan pigeonhole violation (L=2, V=10, same_p=1 < min 20)
    r1 = {
        "root": "r1", "occurrences": 10, "verse_count": 10, "unique_lemmas": 2,
        "sahih_top_count": 2, "pickthall_top_count": 2,
        "same_lemma_pairs": 1, "cross_lemma_pairs": 44,
        "sahih_same_lost": 0, "sahih_cross_lost": 40,
        "pickthall_same_lost": 0, "pickthall_cross_lost": 40,
        "sahih_lost_pairs": 40, "pickthall_lost_pairs": 40,
    }
    r2 = dict(
        r1, root="r2", same_lemma_pairs=20, cross_lemma_pairs=25,
        sahih_same_lost=10, sahih_cross_lost=20, pickthall_same_lost=10, pickthall_cross_lost=20,
        sahih_lost_pairs=30, pickthall_lost_pairs=30,
    )
    try:
        r = O.audit_two_layer_projection_defect_exact([r1, r2], [99, 100], [99, 100])
        bypasses["LEX_BUG_04_p3_turan_pigeonhole_violation"] = bool(r.get("passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_04_p3_turan_pigeonhole_violation"] = False

    # LEX-BUG-05a: Fullwidth Unicode NFKC anti-numerology bypass
    try:
        r = O.enforce_zero_numerology_policy(["root_\uff41\uff42\uff4a\uff41\uff44"])
        bypasses["LEX_BUG_05a_nfkc_fullwidth_numerology_bypass"] = bool(r.get("zero_numerology_ok"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_05a_nfkc_fullwidth_numerology_bypass"] = False

    # LEX-BUG-05b: Case-sensitive FILE:/// and backslash pin path bypass
    axes_ok = {k: True for k in live_cert["five_axis_net_invariance"]}
    try:
        r = O.certify_arabic_lexicon_own_terms_gate(
            "live_readonly",
            {"FILE:///etc/passwd": "a" * 64, "sub\\dir\\x": "b" * 64},
            A.AUDIT_FEATURES,
            live_cert["pillar1_wazn_agency_and_renyi2"],
            live_cert["pillar2_context_neighborhood_topology"],
            live_cert["pillar3_two_layer_projection_defect"],
            axes_ok,
        )
        bypasses["LEX_BUG_05b_pin_path_scheme_and_backslash"] = bool(r.get("all_gates_passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_05b_pin_path_scheme_and_backslash"] = False

    # LEX-BUG-05c: Pillar-4 gate accepts forged numeric pillar payload contradicting booleans
    fake_p1 = copy.deepcopy(live_cert["pillar1_wazn_agency_and_renyi2"])
    fake_p1["transition_pair_counts"]["I+IV"] = 0
    fake_p1["poly_wazn_roots"] = 0
    try:
        r = O.certify_arabic_lexicon_own_terms_gate(
            "live_readonly",
            live_cert["pinned_corpus_sha256"],
            A.AUDIT_FEATURES,
            fake_p1,
            live_cert["pillar2_context_neighborhood_topology"],
            live_cert["pillar3_two_layer_projection_defect"],
            axes_ok,
        )
        bypasses["LEX_BUG_05c_p4_forged_pillar_numeric_payload"] = bool(r.get("all_gates_passed"))
    except O.LexiconOracleError:
        bypasses["LEX_BUG_05c_p4_forged_pillar_numeric_payload"] = False

    # Fresh extra boundary probes against patched AUDIT-094R oracle
    extra_probes = {}
    # E1: Exact Turan boundary (L=2, V=10 -> min same_p=20 accepted, 19 rejected)
    r_ok1 = {
        "root": "r1", "occurrences": 10, "verse_count": 10, "unique_lemmas": 2,
        "sahih_top_count": 2, "pickthall_top_count": 2,
        "same_lemma_pairs": 20, "cross_lemma_pairs": 25,
        "sahih_same_lost": 10, "sahih_cross_lost": 20,
        "pickthall_same_lost": 10, "pickthall_cross_lost": 20,
        "sahih_lost_pairs": 30, "pickthall_lost_pairs": 30,
    }
    r_ok2 = dict(r_ok1, root="r2")
    extra_probes["e01_turan_exact_20_accepted"] = (
        O.audit_two_layer_projection_defect_exact([r_ok1, r_ok2], [99, 100], [99, 100])["passed"] is True
    )
    r_bad19 = dict(r_ok1, same_lemma_pairs=19, cross_lemma_pairs=26, sahih_same_lost=9, sahih_cross_lost=21, pickthall_same_lost=9, pickthall_cross_lost=21)
    try:
        O.audit_two_layer_projection_defect_exact([r_bad19, r_ok2], [99, 100], [99, 100])
        extra_probes["e02_turan_19_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e02_turan_19_rejected"] = (exc.code == "LEMMA_MISMATCH")

    # E3: global_c2 non-square and odd-parity rejections
    m_ns = copy.deepcopy(fx)
    m_ns["control_renyi2_metrics"]["poetry_pooled"]["global_c2"] = [10, 10]
    try:
        call_p1(m_ns)
        extra_probes["e03_global_c2_nonsquare_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e03_global_c2_nonsquare_rejected"] = (exc.code == "CONSERVATION_ERROR")
    m_par = copy.deepcopy(fx)
    m_par["control_renyi2_metrics"]["poetry_pooled"]["global_c2"] = [11, 100]  # N=10 even, gn=11 odd!
    try:
        call_p1(m_par)
        extra_probes["e04_global_c2_parity_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e04_global_c2_parity_rejected"] = (exc.code == "CONSERVATION_ERROR")

    # E5: Disjoint CAUS_INTENS and REFL_RECIP transition bounds
    m_ref = copy.deepcopy(fx)
    m_ref["op_class_counts"]["GROUND_I"] += 1505 - 118
    m_ref["op_class_counts"]["REFL_RECIP_V_VI_VII_VIII"] = 118  # 40+12+67 = 119 > 118!
    try:
        call_p1(m_ref)
        extra_probes["e05_refl_recip_bound_118_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e05_refl_recip_bound_118_rejected"] = (exc.code == "CONSERVATION_ERROR")

    # E6: Pillar 2 Jaccard inter_all < inter_odd + inter_even while total sum matches!
    cm_j = copy.deepcopy(fx["context_metrics"])
    cm_j["ctx_jaccard_all"] = [15374, 112057 - 15374]
    try:
        O.audit_context_neighborhood_topology_exact(cm_j)
        extra_probes["e06_jaccard_inter_subadd_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e06_jaccard_inter_subadd_rejected"] = (exc.code == "SPLIT_SUM_MISMATCH")

    # E7: Pillar 4 hollow boolean-only shell rejected
    hollow_p1 = {
        "passed": True, "agency_matrix_nontrivial": True, "within_root_wazn_beats_nulls": True,
        "shared_prose_renyi2_lift": True, "poetry_higher_effective_diversity": True,
    }
    try:
        O.certify_arabic_lexicon_own_terms_gate(
            "live_readonly", live_cert["pinned_corpus_sha256"], A.AUDIT_FEATURES,
            hollow_p1, live_cert["pillar2_context_neighborhood_topology"],
            live_cert["pillar3_two_layer_projection_defect"], axes_ok,
        )
        extra_probes["e07_p4_hollow_p1_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e07_p4_hollow_p1_rejected"] = (exc.code == "PILLAR_CONTRADICTION")

    # E8: Pillar 4 tampered Pillar 2 & Pillar 3 dec6 / strict count rejected
    fake_p2 = copy.deepcopy(live_cert["pillar2_context_neighborhood_topology"])
    fake_p2["ctx_r2_lifts_dec6"]["all"] = "9.999999"
    try:
        O.certify_arabic_lexicon_own_terms_gate(
            "live_readonly", live_cert["pinned_corpus_sha256"], A.AUDIT_FEATURES,
            live_cert["pillar1_wazn_agency_and_renyi2"], fake_p2,
            live_cert["pillar3_two_layer_projection_defect"], axes_ok,
        )
        extra_probes["e08_p4_tampered_p2_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e08_p4_tampered_p2_rejected"] = (exc.code == "PILLAR_CONTRADICTION")

    fake_p3 = copy.deepcopy(live_cert["pillar3_two_layer_projection_defect"])
    fake_p3["sahih_overall_loss_dec6"] = "0.000000"
    try:
        O.certify_arabic_lexicon_own_terms_gate(
            "live_readonly", live_cert["pinned_corpus_sha256"], A.AUDIT_FEATURES,
            live_cert["pillar1_wazn_agency_and_renyi2"], live_cert["pillar2_context_neighborhood_topology"],
            fake_p3, axes_ok,
        )
        extra_probes["e09_p4_tampered_p3_rejected"] = False
    except O.LexiconOracleError as exc:
        extra_probes["e09_p4_tampered_p3_rejected"] = (exc.code == "PILLAR_CONTRADICTION")

    # E10: NFKC fullwidth base10 / code19 / gematria rejected
    nfkc_all_blocked = True
    for tok in ("root_\uff42\uff41\uff53\uff45\uff11\uff10", "x_\uff43\uff4f\uff44\uff45\uff11\uff19", "y_\uff47\uff45\uff4d\uff41\uff54\uff52\uff49\uff41"):
        try:
            O.enforce_zero_numerology_policy([tok])
            nfkc_all_blocked = False
        except O.LexiconOracleError as exc:
            if exc.code != "NUMEROLOGY_FORBIDDEN":
                nfkc_all_blocked = False
    extra_probes["e10_nfkc_all_forbidden_blocked"] = nfkc_all_blocked

    return {
        "live_vs_standalone_body_parity": body_parity,
        "standalone_certificate_sha256": st_cert["certificate_sha256"],
        "bypasses": bypasses,
        "bypasses_found": sum(1 for v in bypasses.values() if v),
        "extra_probes": extra_probes,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
    }


def check_report(cert, standalone_sha):
    with open(os.path.join(WORK_DIR, "ARABIC_LEXICON_TOPOLOGY_REPORT.md"), "r", encoding="utf-8") as f:
        text = f.read()
    required = (
        cert["certificate_sha256"],
        standalone_sha,
        "1,642", "19,347", "349/942", "0.926980",
        "1.811516", "1.689581", "477.682941",
        "131,343", "77,081", "54,262", "63,362", "75,196",
        "1,519", "1,361", "12 / 12",
    )
    missing = [s for s in required if s not in text]
    return {"report_all_anchors_present": len(missing) == 0, "missing": missing}


def main():
    file_sha256s = {fn: sha256_file(os.path.join(WORK_DIR, fn)) for fn in EXPECTED_FILES}
    with open(os.path.join(WORK_DIR, "arabic_lexicon_certificate.json"), "r", encoding="utf-8") as f:
        cert = json.load(f)
    float_hits = find_floats(cert)
    raw_res = verify_raw_corpora_and_sympy(cert)
    adv_res = run_adversarial_probes()
    rep_res = check_report(cert, adv_res["standalone_certificate_sha256"])

    out = {
        "check_id": "check_085_audit094_arabic_lexicon",
        "audit_id": "AUDIT-094",
        "deliverable_sha256s": file_sha256s,
        "cert_float_count": len(float_hits),
        "raw_corpus_and_sympy": raw_res,
        "report_check": rep_res,
        "adversarial_red_team": adv_res,
        "overall_clean": (
            len(float_hits) == 0
            and raw_res["corpora_sha256_all_ok"]
            and raw_res["tanzil_keys_match"]
            and raw_res["pillar1_exact_match"]
            and raw_res["pillar2_exact_match"]
            and raw_res["pillar3_exact_match"]
            and rep_res["report_all_anchors_present"]
            and adv_res["live_vs_standalone_body_parity"]
            and adv_res["bypasses_found"] == 0
            and adv_res["extra_probes_passed"] == adv_res["extra_probes_total"]
        ),
    }
    if find_floats(out):
        raise RuntimeError("FLOAT_IN_CHECK_OUTPUT")
    payload = json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    sys.stdout.write(payload + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
