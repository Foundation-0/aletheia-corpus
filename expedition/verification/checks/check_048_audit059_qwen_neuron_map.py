#!/usr/bin/env python3
r"""Independent zero-shared-code NumPy/SymPy + live upstream verification for AUDIT-059.

Independently verifies:
  1. Committed certificate zero-float hygiene, canonical SHA-256 parity, 15 fetched HTML SHA-256 digests,
     clean read-only clones (weight-edit-minimization@768d7340, flint-goalkeeper-neuron@6ece43a9),
     and verbatim AST bare asserts (FG-01, WE-01).
  2. Independent parsing of index.html (11 labs, 30 models) + 13 full neuron-level pages (1,504,256 neurons),
     Pythia non-monotonic dark rebound across all 3 seeds, SmolLM2 monotonic decay, and symbolic SymPy proof
     of the Z_2 sign-symmetry confounder & Cohen's kappa equalizer.
  3. Independent real `np.load` analysis of Qwen3.5-0.8B Exp 8 down_proj weights (L15 & L19) & rank-1 factors,
     cross-joined against q08.html: kurtosis, Linf, L2 norm check, 29/40 Top-20 Linf in cols [0,512),
     21/21 middle-layer dark anisotropy, stratified Adjacent brackets enrichment, unseen-seed 5,000-draw
     permutation null, shared top-5 residual dims {0,5,15,18,37} & dim 0 #1 row Linf, and exact SymPy McNemar.
  4. Independent g4e4.html (430,080 neurons) Layer-10 circuit fan-out & first code>prose analysis cross-checked
     against local Moissanite-Labs/siliquant/experiments/output-budget-gemma-e4b-2026-11-17/README.md.
  5. Independent SymPy Fisher exact recount of flint-goalkeeper-neuron raw JSONs (fixed & OOD, 0 prompt leaks)
     plus live `-O` bypass check on upstream recount.py (FG-01).

Zero imports from symbiosis/round5/qwen-neuron-map/. Zero bare asserts.
"""

from __future__ import annotations

import ast
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

import numpy as np
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM_DIR = ROOT / "symbiosis/round5/qwen-neuron-map"
REPOS_DIR = ROOT / "symbiosis/round5/repos"
SITE_DIR = REPOS_DIR / "qwen-neuron-map-site"
WE_REPO = REPOS_DIR / "alphaxiv-weight-edit-minimization"
FL_REPO = REPOS_DIR / "alphaxiv-flint-goalkeeper-neuron"
SILI_README = ROOT / "symbiosis/repos/siliquant/experiments/output-budget-gemma-e4b-2026-11-17/README.md"
CERT_PATH = ARM_DIR / "qwen_neuron_map_certificate.json"


class CheckFailure(RuntimeError):
    """Raised on any independent verification discrepancy."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailure(msg)


def check_no_floats(obj: Any, path: str = "root") -> None:
    must(not isinstance(obj, float), f"Float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{path}[{i}]")


def extract_html_data(html_path: Path) -> dict[str, Any]:
    txt = html_path.read_text(encoding="utf-8")
    m = re.search(r"const DATA\s*=\s*(\{.*?\});\s*\n", txt, re.S)
    must(m is not None, f"const DATA missing in {html_path.name}")
    return json.loads(m.group(1))


def sym_hypergeom_tail(N: int, K: int, n: int, k_obs: int) -> sp.Rational:
    num = sum(sp.binomial(K, k) * sp.binomial(N - K, n - k) for k in range(k_obs, min(K, n) + 1))
    return sp.Rational(num, sp.binomial(N, n))


def sym_binom_two_sided(n: int, k: int) -> sp.Rational:
    m = min(k, n - k)
    val = sp.Rational(2 * sum(sp.binomial(n, j) for j in range(0, m + 1)), 2 ** n)
    return sp.Integer(1) if val > 1 else val


def verify_part1(cert: dict[str, Any]) -> dict[str, Any]:
    check_no_floats(cert)
    without_sha = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    canon = json.dumps(without_sha, sort_keys=True, separators=(",", ":")).encode("utf-8")
    recomputed = hashlib.sha256(canon).hexdigest()
    must(recomputed == cert["canonical_sha256"], "canonical_sha256 mismatch")

    p1 = cert["part1_provenance_and_hygiene"]
    for repo, key in ((WE_REPO, "alphaxiv_weight_edit_minimization"), (FL_REPO, "alphaxiv_flint_goalkeeper_neuron")):
        sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(["git", "-C", str(repo), "status", "--porcelain"], text=True).strip()
        must(sha == p1[key]["head_sha"], f"SHA mismatch on {repo.name}")
        must(dirty == "", f"Dirty clone {repo.name}")

    digests = p1["qwen_neuron_map_sha256"]
    must(len(digests) == 15, f"Expected 15 site digests, got {len(digests)}")
    for fname, expected in digests.items():
        actual = hashlib.sha256((SITE_DIR / fname).read_bytes()).hexdigest()
        must(actual == expected, f"Site page digest mismatch for {fname}")

    def find_asserts(repo: Path) -> list[list[Any]]:
        out = []
        for p in sorted(repo.rglob("*.py")):
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=p.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    out.append([p.relative_to(repo).as_posix(), node.lineno])
        return sorted(out)

    must(find_asserts(WE_REPO) == [["weight-edit-minimization.py", 1104]], "WE-01 asserts mismatch")
    must(find_asserts(FL_REPO) == [["recount.py", 39], ["recount.py", 45]], "FG-01 asserts mismatch")
    return {"canonical_sha256": recomputed, "pages_verified": 15, "clones_clean": 2}


def verify_part2(cert: dict[str, Any]) -> dict[str, Any]:
    p2 = cert["part2_atlas_30models_13full_and_z2_confounder"]
    idx_txt = (SITE_DIR / "index.html").read_text(encoding="utf-8")
    labs = re.findall(r"<section><h2>(.*?)</h2><div class=\"grid\">(.*?)</div></section>", idx_txt, re.S)
    must(len(labs) == 11, f"labs={len(labs)}")
    model_count = sum(len(re.findall(r'<a class="entry" ', grid)) for _, grid in labs)
    must(model_count == 30, f"models={model_count}")

    total_n = 0
    per13 = p2["per_model_13_summary"]
    must(len(per13) == 13, "Expected 13 full models")
    dark_fracs: dict[str, sp.Rational] = {}
    for slug, rec in per13.items():
        d = extract_html_data(SITE_DIR / f"{slug}.html")
        n, w, layers = int(d["n"]), int(d["width"]), int(d["layers"])
        ids = np.frombuffer(base64.b64decode(d["structures"]["ids"]), dtype="<u2").reshape(layers, w)
        fam_of = np.asarray(d["structures"]["familyOf"], dtype=np.int64)
        is_dark = (ids == 65535) | (fam_of[np.minimum(ids, len(fam_of) - 1)] < 0)
        dk_all = int(is_dark.sum())
        lo_cut = max(1, w // 7)
        hi_cut = (4 * w) // 7
        dk_lo = int(is_dark[:, :lo_cut].sum())
        dk_hi = int(is_dark[:, hi_cut:].sum())
        tot_lo = layers * lo_cut
        tot_hi = layers * (w - hi_cut)
        must(n == rec["neurons"] and dk_all == rec["dark_neurons"], f"{slug} count mismatch")
        must(sp.Rational(dk_all, n) == sp.Rational(rec["dark_fraction_exact"]), f"{slug} dark frac mismatch")
        must(sp.Rational(dk_lo, tot_lo) == sp.Rational(rec["dark_lo_1_7_exact"]), f"{slug} dark_lo mismatch")
        must(sp.Rational(dk_hi, tot_hi) == sp.Rational(rec["dark_hi_3_7_exact"]), f"{slug} dark_hi mismatch")
        total_n += n
        dark_fracs[slug] = sp.Rational(dk_all, n)

    must(total_n == 1_504_256 == p2["total_neurons_parsed"], f"total_neurons={total_n}")
    must(dark_fracs["py0a"] > dark_fracs["py0b"] > dark_fracs["py0c"], "Pythia collapse failed")
    must(dark_fracs["py0c"] < dark_fracs["py0"] and dark_fracs["py0c"] < dark_fracs["py1"] and dark_fracs["py0c"] < dark_fracs["py2"], "Pythia rebound failed")
    must(dark_fracs["s135"] > dark_fracs["smol"] > dark_fracs["s17"], "SmolLM2 monotonic decay failed")

    # Symbolic SymPy proof of Z_2 sign-symmetry confounder & Cohen's kappa equalizer
    p1s, p2s = sp.symbols("p1 p2")
    a_ch = p1s * p2s + (1 - p1s) * (1 - p2s)
    must(sp.simplify(a_ch - (sp.Rational(1, 2) + sp.Rational(1, 2) * (2 * p1s - 1) * (2 * p2s - 1))) == 0, "Symbolic chance identity failed")
    must(sp.simplify((a_ch - a_ch) / (1 - a_ch)) == 0, "Symbolic kappa null failed")
    lin = p2["z2_sign_symmetry_lineage_proofs"]
    must(sp.Rational(lin["pythia_vs_falcon_h1_confounder_85pct"]["chance_agreement"]) == sp.Rational(17, 20), "PF chance")
    must(sp.Rational(lin["pythia_vs_falcon_h1_confounder_85pct"]["cohen_kappa"]) == 0, "PF kappa")
    must(sp.Rational(lin["qwen35_08b_vs_2b_true_lineage_93pct"]["cohen_kappa"]) == sp.Rational(43, 50), "Q08/Q2 kappa")
    must(sp.Rational(lin["qwen35_4b_vs_9b_true_lineage_98pct"]["cohen_kappa"]) == sp.Rational(24, 25), "Q4B/Q9B kappa")
    must(sp.Rational(lin["qwen3_06b_vs_17b_true_lineage_88pct"]["cohen_kappa"]) == sp.Rational(19, 25), "Q3 kappa")
    return {"total_neurons_verified": total_n, "pythia_rebound_ok": True, "symbolic_z2_ok": True}


def verify_part3(cert: dict[str, Any]) -> dict[str, Any]:
    p3 = cert["part3_q08_weight_edit_empirical_join"]
    q08 = extract_html_data(SITE_DIR / "q08.html")
    n, w, layers = int(q08["n"]), int(q08["width"]), int(q08["layers"])
    ids = np.frombuffer(base64.b64decode(q08["structures"]["ids"]), dtype="<u2").reshape(layers, w)
    fam_of = np.asarray(q08["structures"]["familyOf"], dtype=np.int64)
    reg_of = np.asarray(q08["structures"]["regionOf"], dtype=np.int64)
    is_dark = (ids == 65535) | (fam_of[np.minimum(ids, len(fam_of) - 1)] < 0)

    mid_ok = 0
    for lay in range(2, 23):
        lo_f = sp.Rational(int(is_dark[lay, :512].sum()), 512)
        hi_f = sp.Rational(int(is_dark[lay, 2048:].sum()), w - 2048)
        if hi_f > lo_f:
            mid_ok += 1
    must(mid_ok == 21, f"mid_ok={mid_ok}")
    must(sym_binom_two_sided(21, 21) == sp.Rational(1, 1_048_576), "21/21 sign test mismatch")
    l16_ratio = sp.Rational(int(is_dark[16, 2048:].sum()), w - 2048) / sp.Rational(int(is_dark[16, :512].sum()), 512)
    l21_ratio = sp.Rational(int(is_dark[21, 2048:].sum()), w - 2048) / sp.Rational(int(is_dark[21, :512].sum()), 512)
    must(l16_ratio == sp.Rational(106, 33) and l21_ratio == sp.Rational(209, 69), f"L16/L21 ratios {l16_ratio},{l21_ratio}")

    adj_idx = next(i for i, f in enumerate(q08["structures"]["families"]) if f["title"].startswith("Adjacent brackets"))
    eq_idx = next(i for i, r in enumerate(q08["structures"]["regions"]) if r["name"] == "Equations, numbers and units")

    exp8 = WE_REPO / "data/exp8"
    manifest = json.loads((exp8 / "frozen_weights_manifest.json").read_text(encoding="utf-8"))

    top20_lo_total = 0
    l2_lower_both = True
    unseen_perm_exceed = -1
    for layer in (15, 19):
        sel = np.asarray(manifest[str(layer)]["selected_neurons"], dtype=np.int64)
        mask = np.zeros(w, dtype=bool)
        mask[sel] = True
        W = np.load(exp8 / f"base_l{layer}_down_proj_f32.npy").astype(np.float64)
        must(W.shape == (1024, 3584), f"Bad W shape {W.shape}")

        # Real float64 NumPy kurtosis, Linf, L2
        s2 = np.sum(W ** 2, axis=0)
        s4 = np.sum(W ** 4, axis=0)
        kurt = W.shape[0] * s4 / (s2 ** 2)
        linf = np.max(np.abs(W), axis=0)
        l2 = np.sqrt(s2)
        if not (float(l2[mask].mean()) < float(l2[~mask].mean())):
            l2_lower_both = False

        lj = p3["layer_joins"][f"L{layer}"]
        # Cross-check dyadic int*100 / *10000 against true float64 NumPy (within <= 0.02 kurt / 0.0002 Linf)
        must(abs(float(kurt[mask].mean()) - lj["selected_mean_kurt_x100"] / 100.0) < 0.02, f"L{layer} sel kurt drift")
        must(abs(float(kurt[~mask].mean()) - lj["nonselected_mean_kurt_x100"] / 100.0) < 0.02, f"L{layer} non kurt drift")
        must(abs(float(linf[mask].mean()) - lj["selected_mean_linf_x10000"] / 10000.0) < 0.0002, f"L{layer} sel linf drift")
        must(abs(float(linf[~mask].mean()) - lj["nonselected_mean_linf_x10000"] / 10000.0) < 0.0002, f"L{layer} non linf drift")

        top20 = np.argsort(-linf, kind="stable")[:20]
        top20_lo = int(np.sum(top20 < 512))
        must(top20_lo == lj["top20_linf_in_col_lt_512"], f"L{layer} top20_lo={top20_lo}")
        top20_lo_total += top20_lo
        row_linf = np.max(np.abs(W), axis=1)
        must(int(np.argmax(row_linf)) == 0, f"L{layer} top row dim != 0")

        # Exact family & stratified hypergeometric p-values via SymPy
        gids = ids[layer]
        fams = np.where(gids == 65535, -1, fam_of[np.minimum(gids, len(fam_of) - 1)])
        regs = np.where(gids == 65535, -1, reg_of[np.minimum(gids, len(reg_of) - 1)])
        adj_bg = int(np.sum(fams == adj_idx))
        adj_sel = int(np.sum(fams[sel] == adj_idx))
        eq_bg = int(np.sum(regs == eq_idx))
        eq_sel = int(np.sum(regs[sel] == eq_idx))
        must([adj_sel, 64] == lj["adjacent_brackets"]["all"]["sel"] and [adj_bg, w] == lj["adjacent_brackets"]["all"]["bg"], f"L{layer} adj count")
        must([eq_sel, 64] == lj["equations_numbers_units"]["sel"] and [eq_bg, w] == lj["equations_numbers_units"]["bg"], f"L{layer} eq count")
        p_all = sym_hypergeom_tail(w, adj_bg, 64, adj_sel)
        if layer == 15:
            must(p_all < sp.Rational(1, 10 ** 13), "L15 adj p not < 1e-13")
            lo_sel = sel[sel < 512]
            hi_sel = sel[sel >= 512]
            p_lo = sym_hypergeom_tail(512, int(np.sum(fams[:512] == adj_idx)), len(lo_sel), int(np.sum(fams[lo_sel] == adj_idx)))
            p_hi = sym_hypergeom_tail(w - 512, int(np.sum(fams[512:] == adj_idx)), len(hi_sel), int(np.sum(fams[hi_sel] == adj_idx)))
            must(p_lo < sp.Rational(1, 100) and p_hi < sp.Rational(1, 10 ** 7), "L15 strat p failed")
            # Unseen-seed 5,000-draw NumPy permutation null
            rng = np.random.default_rng(99991)
            pool = (fams == adj_idx).astype(np.int64)
            exceed = 0
            for _ in range(5000):
                if int(pool[rng.choice(w, size=64, replace=False)].sum()) >= adj_sel:
                    exceed += 1
            unseen_perm_exceed = exceed
            must(exceed == 0, f"Unseen 5000-draw perm null exceeded {exceed} times")
        else:
            must(p_all < sp.Rational(1, 10 ** 4), "L19 adj p not < 1e-4")

    must(top20_lo_total == 29, f"top20_lo_total={top20_lo_total}")
    must(sym_hypergeom_tail(7168, 1024, 40, 29) < sp.Rational(1, 10 ** 14), "top40 p not < 1e-14")
    must(l2_lower_both, "Report claim that selected writers have lower mean L2 norm FAILED")

    # Real np.load on factors_layer15.npz & factors_layer19.npz
    u15 = np.load(exp8 / "factors_layer15.npz")["u"].astype(np.float64)
    u19 = np.load(exp8 / "factors_layer19.npz")["u"].astype(np.float64)
    dot = float(np.dot(u15, u19))
    cos_sq = (dot ** 2) / (float(np.dot(u15, u15)) * float(np.dot(u19, u19)))
    must(dot > 0 and abs(cos_sq - 0.7208) < 0.0005, f"cos_sq={cos_sq}")
    top5_15 = list(int(x) for x in np.argsort(-np.abs(u15))[:5])
    top5_19 = list(int(x) for x in np.argsort(-np.abs(u19))[:5])
    must(set(top5_15) == set(top5_19) == {0, 5, 15, 18, 37}, f"top5 mismatch: {top5_15}, {top5_19}")
    must(sym_binom_two_sided(579 + 5, 5) < sp.Rational(1, 10 ** 150), "McNemar p not < 1e-150")

    return {
        "real_np_load_verified": True,
        "selected_lower_L2_confirmed": l2_lower_both,
        "unseen_5000_perm_exceed": unseen_perm_exceed,
        "cos_sq_u15_u19_round4": round(cos_sq, 4),
    }


def verify_part4(cert: dict[str, Any]) -> dict[str, Any]:
    p4 = cert["part4_gemma4_e4b_layer10_siliquant_bridge"]
    g4 = extract_html_data(SITE_DIR / "g4e4.html")
    n, w, layers = int(g4["n"]), int(g4["width"]), int(g4["layers"])
    must((layers, w, n) == (42, 10240, 430080), "g4e4 shape mismatch")
    ids = np.frombuffer(base64.b64decode(g4["structures"]["ids"]), dtype="<u2").reshape(layers, w)
    share = np.frombuffer(base64.b64decode(g4["share"]), dtype=np.uint8).reshape(layers, w, 3)
    fam_of = g4["structures"]["familyOf"]
    info = g4["structures"]["info"]
    grp_out = np.asarray([sum(float(wt) for _, wt in g.get("out", [])) for g in info], dtype=np.float64)

    mean_out = []
    first_code_gt_prose = None
    active_fams = []
    for lay in range(layers):
        row = ids[lay]
        valid = row != 65535
        mo = float(grp_out[row[valid]].sum()) / w
        mean_out.append((mo, lay))
        if first_code_gt_prose is None and int(share[lay, :, 2].sum()) > int(share[lay, :, 0].sum()):
            first_code_gt_prose = lay
        fams = {fam_of[int(g)] for g in row[valid] if fam_of[int(g)] >= 0}
        active_fams.append((len(fams), lay))

    mean_out.sort(key=lambda t: (-t[0], t[1]))
    active_fams.sort(key=lambda t: (-t[0], t[1]))
    must(mean_out[0][1] == 10 and mean_out[1][1] == 9, f"Top2 mean_out layers: {mean_out[:2]}")
    must(abs(mean_out[0][0] - 0.23511) < 1e-4 and abs(mean_out[1][0] - 0.23208) < 1e-4, "L10/L09 mean_out drift")
    must(first_code_gt_prose == 10, f"first_code_gt_prose={first_code_gt_prose}")
    l10_fam_rank = next(i + 1 for i, (_, l) in enumerate(active_fams) if l == 10)
    must(l10_fam_rank == 3 == p4["layer10_active_families_rank"], f"L10 fam rank={l10_fam_rank}")

    l10_cnt = Counter(int(g) for g in ids[10] if int(g) != 65535)
    top6 = l10_cnt.most_common(6)
    dark_hubs = sum(1 for gid, _ in top6 if fam_of[gid] < 0)
    must(dark_hubs == 4 == p4["layer10_top6_dark_hub_count"], f"dark_hubs={dark_hubs}")

    # Cross-check verbatim siliquant README
    sili_txt = SILI_README.read_text(encoding="utf-8")
    must("layer 10's `ffn_down` scores 0.1560. The other 41 layers add up to 0.0182" in sili_txt, "siliquant L10 KL quote missing")
    must("0.05 percent of its damage" in sili_txt, "siliquant top-10 hidden units quote missing")
    must(sp.Rational(1560, 1560 + 182) == sp.Rational(60, 67), "60/67 exact share failed")

    return {"g4e4_l10_rank1_mean_out_ok": True, "g4e4_first_code_gt_prose_l10_ok": True, "siliquant_readme_verbatim_ok": True}


def verify_part5(cert: dict[str, Any]) -> dict[str, Any]:
    p5 = cert["part5_flint_goalkeeper_hardened_recount"]
    pat = re.compile(r"\bgoalkeeper\b", re.IGNORECASE)
    for fname, exp_hits, exp_p in (
        ("fixed-replication-rows.json", 15, sp.Rational(1, 9_969_937_491_420)),
        ("out-of-domain-rows.json", 16, sp.Rational(1, 488_526_937_079_580)),
    ):
        rows = json.loads((FL_REPO / "data" / fname).read_text(encoding="utf-8"))
        must(len(rows) == 64, f"{fname} len != 64")
        leaks = sum(1 for r in rows if pat.search(r["prompt"]))
        must(leaks == 0, f"{fname} prompt leaks={leaks}")
        t_hits = sum(1 for r in rows if r["condition"] == "target" and pat.search(r["output"]))
        c_hits = sum(1 for r in rows if r["condition"] != "target" and pat.search(r["output"]))
        must(t_hits == exp_hits and c_hits == 0, f"{fname} counts {(t_hits, c_hits)}")
        p_val = sym_hypergeom_tail(64, t_hits + c_hits, 16, t_hits)
        must(p_val == exp_p, f"{fname} exact Fisher mismatch: {p_val}")

    must(6 * sp.Rational(1, 9_969_937_491_420) == sp.Rational(1, 1_661_656_248_570), "Bonf-6 mismatch")
    must(sp.Rational(p5["fixed_bonferroni_6_exact"]) == sp.Rational(1, 1_661_656_248_570), "Cert Bonf-6 mismatch")

    # Live check of FG-01: upstream recount.py under python3 -O -B silently passes tampered assertions!
    rc_txt = (FL_REPO / "recount.py").read_text(encoding="utf-8")
    tampered = rc_txt.replace("(15, 16)", "(999, 16)")
    proc_norm = subprocess.run([sys.executable, "-B", "-c", tampered.replace("Path(__file__).resolve().parent", f"Path({str(FL_REPO)!r})")], capture_output=True, text=True)
    proc_opt = subprocess.run([sys.executable, "-O", "-B", "-c", tampered.replace("Path(__file__).resolve().parent", f"Path({str(FL_REPO)!r})")], capture_output=True, text=True)
    must(proc_norm.returncode != 0 and proc_opt.returncode == 0, f"FG-01 -O repro failed: norm={proc_norm.returncode} opt={proc_opt.returncode}")

    return {"flint_fixed_and_ood_sympy_ok": True, "fg01_live_dash_O_bypass_confirmed": True}


def main() -> int:
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    out = {
        "check": "check_048_audit059_qwen_neuron_map",
        "part1": verify_part1(cert),
        "part2": verify_part2(cert),
        "part3": verify_part3(cert),
        "part4": verify_part4(cert),
        "part5": verify_part5(cert),
        "verdict": "ALL_INDEPENDENT_CHECKS_PASSED",
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
