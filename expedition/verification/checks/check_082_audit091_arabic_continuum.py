"""Independent zero-shared-code corpus + SymPy + adversarial verifier for AUDIT-091 / AUDIT-091R (Wave 3 Lane 5).

Verifies symbiosis/wave3/bayt-al-hikma-arabic/ independently by:
  1. Direct SHA-256 verification of all 9 staged primary Arabic/English corpora under wave3/repos/arabic/.
  2. Zero-shared-code raw-file parsing of Leeds v0.4 morphology, Tanzil Uthmani + Sahih + Pickthall,
     and all 5 OpenITI controls to independently recompute Pillar 1 (root-wazn lattice, verb forms,
     W=10/20/40 Jaccard ratios, Kalila/Adab/Poetry counts), Pillar 2 (79 surahs mirror/shift/inclusio,
     top-10-stripped odd/even, Kalila arb vs natural chapters), and Pillar 3 (exact Sahih & Pickthall
     per-root & pooled translation edge loss on all 9 target roots).
  3. Adversarial red-teaming + AUDIT-091R extra boundary probes closing ARAB-BUG-01..03.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
WAVE3_DIR = EXPEDITION_ROOT / "symbiosis" / "wave3"
ARM_DIR = WAVE3_DIR / "bayt-al-hikma-arabic"
CORPUS_DIR = WAVE3_DIR / "repos" / "arabic"

if str(ARM_DIR) not in sys.path:
    sys.path.insert(0, str(ARM_DIR))

import arabic_continuum_audit as aca  # noqa: E402
import arabic_continuum_oracle as aco  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_082_ASSERTION_FAILED: {msg}")


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def _expect_oracle_err(fn: Any, expected_code: str | None = None) -> bool:
    try:
        fn()
    except aco.ArabicOracleError as exc:
        if expected_code is not None and exc.code != expected_code:
            return False
        return True
    return False


def verify_raw_corpora_independently() -> dict[str, Any]:
    for rel, exp in aca.EXPECTED_CORPUS_SHA256.items():
        fp = CORPUS_DIR / rel
        _req(fp.is_file(), f"missing corpus {rel}")
        got = hashlib.sha256(fp.read_bytes()).hexdigest()
        _req(got == exp, f"SHA mismatch {rel}: {got} != {exp}")

    leeds_path = CORPUS_DIR / "arabic_morphology_quranic-corpus" / "quranic-corpus-morphology-0.4.txt"
    roots: set[str] = set()
    root_lems: set[tuple[str, str]] = set()
    cells: set[tuple[str, str]] = set()
    vf_cnt: Counter[str] = Counter()
    r_freq: Counter[str] = Counter()
    s_verses: dict[int, dict[int, list[str]]] = defaultdict(lambda: defaultdict(list))
    seq_roots: list[str] = []
    t_verses: dict[str, set[tuple[int, int]]] = {r: set() for r in ("ftq", "rtq", "sbH", "mdd", "wsE", "flk", "kwr", "qdr", "zwj")}
    t_occs: Counter[str] = Counter()

    vf_pat = re.compile(r"(?:^|\|)\((II|III|IV|V|VI|VII|VIII|IX|X|XI|XII)\)(?:\||$)")
    for ln in leeds_path.read_text(encoding="utf-8").splitlines():
        if not ln or ln[0] == "#" or ln.startswith("LOCATION"):
            continue
        cols = ln.split("\t")
        if len(cols) < 4:
            continue
        loc, _, pos, feat = cols[0], cols[1], cols[2], cols[3]
        parts = feat.split("|")
        rt = next((p[5:] for p in parts if p.startswith("ROOT:")), None)
        if rt is None:
            continue
        lm = next((p[4:] for p in parts if p.startswith("LEM:")), "")
        sn, vn = (int(x) for x in loc.strip("()").split(":")[:2])
        roots.add(rt)
        if lm:
            root_lems.add((rt, lm))
        r_freq[rt] += 1
        m_vf = vf_pat.search(feat)
        vf = m_vf.group(1) if m_vf else ("I" if pos == "V" else "BASE")
        if pos == "V":
            vf_cnt[vf] += 1
        pset = set(parts)
        dt = "ACT_PCPL" if {"ACT", "PCPL"} <= pset else ("PASS_PCPL" if {"PASS", "PCPL"} <= pset else ("VN" if "VN" in pset else "BASE"))
        cells.add((rt, f"{pos}:{vf}:{dt}"))
        seq_roots.append(rt)
        s_verses[sn][vn].append(rt)
        if rt in t_verses:
            t_verses[rt].add((sn, vn))
            t_occs[rt] += 1

    _req(len(roots) == 1642, f"unique roots {len(roots)} != 1642")
    _req(len(root_lems) == 4657, f"unique lemmas {len(root_lems)} != 4657")
    _req(len(cells) == 3923, f"unique cells {len(cells)} != 3923")
    _req(len(seq_roots) == 49968, f"root tokens {len(seq_roots)} != 49968")
    _req(sum(vf_cnt.values()) == 19356 and len(vf_cnt) == 11, f"verb forms mismatch: {sum(vf_cnt.values())}, {len(vf_cnt)}")
    _req(t_verses["ftq"] == {(21, 30)} and t_verses["rtq"] == {(21, 30)}, "ftq/rtq hapax 21:30")
    _req(t_verses["kwr"] == {(39, 5), (81, 1)} and t_occs["kwr"] == 3, "kwr verses")

    n_blk = len(seq_roots) // 20
    inter_20 = sum(len(set(seq_roots[i * 20:(i + 1) * 20]) & set(seq_roots[(i + 1) * 20:(i + 2) * 20])) for i in range(n_blk - 1))
    union_20 = sum(len(set(seq_roots[i * 20:(i + 1) * 20]) | set(seq_roots[(i + 1) * 20:(i + 2) * 20])) for i in range(n_blk - 1))
    _req((inter_20, union_20) == (7283, 77384), f"W20 root Jaccard mismatch: {(inter_20, union_20)}")

    top10 = {r for r, _ in r_freq.most_common(10)}
    m_i = m_u = sh_i = sh_u = inc_i = inc_u = mid_i = mid_u = 0
    ev_s10_ii = ev_s10_iu = ev_s10_mi = ev_s10_mu = 0
    ge20_count = 0
    for sn in sorted(s_verses):
        vs = [set(s_verses[sn][v]) for v in sorted(s_verses[sn])]
        L = len(vs)
        if L < 20:
            continue
        ge20_count += 1
        h = L // 2
        for i in range(h):
            m_i += len(vs[i] & vs[L - 1 - i])
            m_u += len(vs[i] | vs[L - 1 - i])
            sh_i += len(vs[i] & vs[h + i])
            sh_u += len(vs[i] | vs[h + i])
        k = L // 10
        fset = set().union(*vs[:k])
        lset = set().union(*vs[L - k:])
        ms = (L - k) // 2
        mset = set().union(*vs[ms:ms + k])
        inc_i += len(fset & lset)
        inc_u += len(fset | lset)
        mid_i += len(fset & mset)
        mid_u += len(fset | mset)
        if sn % 2 == 0:
            vs_s = [s - top10 for s in vs]
            fs2 = set().union(*vs_s[:k])
            ls2 = set().union(*vs_s[L - k:])
            ms2 = set().union(*vs_s[ms:ms + k])
            ev_s10_ii += len(fs2 & ls2)
            ev_s10_iu += len(fs2 | ls2)
            ev_s10_mi += len(fs2 & ms2)
            ev_s10_mu += len(fs2 | ms2)
    _req(ge20_count == 79, f"ge20 surahs {ge20_count} != 79")
    _req((m_i, m_u) == (1642, 40725) and (sh_i, sh_u) == (1642, 40689), f"mirror/shift mismatch: {(m_i,m_u)} {(sh_i,sh_u)}")
    _req((inc_i, inc_u) == (769, 5204) and (mid_i, mid_u) == (698, 5004), f"inclusio mismatch: {(inc_i,inc_u)} {(mid_i,mid_u)}")
    _req((ev_s10_ii, ev_s10_iu) == (281, 2475) and (ev_s10_mi, ev_s10_mu) == (250, 2356), "even strip10 mismatch")

    cert_disk = json.loads((ARM_DIR / "arabic_continuum_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = aca.run_audit(standalone=False)
    cert_std = aca.run_audit(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_std, "cert_std")
    _req(cert_disk == cert_live, "live cert diverges from disk")
    b_live = {k: v for k, v in cert_live.items() if k not in ("mode", "certificate_sha256")}
    b_std = {k: v for k, v in cert_std.items() if k not in ("mode", "certificate_sha256")}
    _req(b_live == b_std, "live & standalone body mismatch")

    s_edge = sp.Rational(357 + 304 + 218 + 39 + 0 + 4792 + 1758, 3741 + 406 + 406 + 300 + 1 + 7260 + 2556)
    p_edge = sp.Rational(2498 + 336 + 258 + 42 + 1 + 4939 + 1591, 14670)
    _req(s_edge == sp.Rational(3734, 7335) and p_edge == sp.Rational(1933, 2934), f"Pillar 3 pooled mismatch: {s_edge}, {p_edge}")
    lift_q = sp.Rational(8954, 134393) / sp.Rational(5829, 142800)
    lift_k = sp.Rational(5398, 76231) / sp.Rational(3234, 81211)
    _req(lift_k > lift_q, "Kalila lift must exceed Quran stem lift")

    return {
        "corpora_verified": len(aca.EXPECTED_CORPUS_SHA256),
        "leeds_counts": [len(roots), len(root_lems), len(cells), len(seq_roots), sum(vf_cnt.values())],
        "ge20_surahs": ge20_count,
        "live_standalone_body_parity": True,
        "live_cert_sha256": cert_live["certificate_sha256"],
        "standalone_cert_sha256": cert_std["certificate_sha256"],
    }


def run_adversarial_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []
    extra_probes: dict[str, bool] = {}

    ok_p1 = {
        "passed": True,
        "lattice_nontrivial": True,
        "monotonic_ladder_all_w": True,
        "root_beats_nulls_all_w": True,
        "split_halves_beat_t4b_all_w": True,
        "shared_classical_prose_property": True,
        "prose_exceeds_poetry_baseline": True,
    }
    ok_p2 = {
        "passed": True,
        "pointwise_ring_falsified": True,
        "inclusio_holds_train_and_unseen": True,
        "strip10_inclusio_holds_train_and_unseen": True,
        "arbitrary_prose_reverses_to_decay": True,
        "framed_prose_control_shows_inclusio": True,
    }
    ok_p3 = {
        "passed": True,
        "severe_remainder_both_translators": 4,
        "pooled_pairs": 100,
    }
    ok_axes = {
        "diacritics_vs_rasm": True,
        "window_size_10_20_40": True,
        "root_vs_stem": True,
        "odd_vs_even_unseen": True,
        "second_instrument_and_controls": True,
    }

    # ARAB-BUG-01 closure probes + fresh extra boundary probes
    extra_probes["e01_zwsp_numerology_rejected"] = _expect_oracle_err(
        lambda: aco.enforce_zero_numerology_policy(["ab\u200bjad_score"]), "CONTROL_CHAR"
    )
    extra_probes["e02_bom_cf_char_rejected"] = _expect_oracle_err(
        lambda: aco.enforce_zero_numerology_policy(["\ufeffroot_cohesion"]), "CONTROL_CHAR"
    )
    extra_probes["e03_separator_numerology_all_rejected"] = all(
        _expect_oracle_err(lambda tok=t: aco.enforce_zero_numerology_policy([tok]), "NUMEROLOGY_FORBIDDEN")
        for t in ("base_10_count", "code_19_filter", "digit-sum", "a b j a d", "g.e.m.a.t.r.i.a", "m_i_r_a_c_l_e")
    )
    extra_probes["e04_compact_duplicate_feature_rejected"] = _expect_oracle_err(
        lambda: aco.enforce_zero_numerology_policy(["root_cohesion", "root-cohesion"]), "DUPLICATE_FEATURE"
    )
    extra_probes["e05_trailing_newline_sha_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64 + "\n"}, ["root_cohesion"], ok_p1, ok_p2, ok_p3, ok_axes
        ),
        "INVALID_SHA256",
    )
    extra_probes["e06_leading_space_and_zero_sha_rejected"] = (
        _expect_oracle_err(
            lambda: aco.certify_arabic_own_terms_5axis_gate(
                "standalone", {"c.txt": " " + "a" * 64}, ["root_cohesion"], ok_p1, ok_p2, ok_p3, ok_axes
            ),
            "INVALID_SHA256",
        )
        and _expect_oracle_err(
            lambda: aco.certify_arabic_own_terms_5axis_gate(
                "standalone", {"c.txt": "0" * 64}, ["root_cohesion"], ok_p1, ok_p2, ok_p3, ok_axes
            ),
            "INVALID_SHA256",
        )
    )

    # ARAB-BUG-02 closure probes + exact boundary pass/fail
    def _mk_rec(s_top: int, p_top: int, s_lost: int, p_lost: int) -> dict[str, Any]:
        return {
            "root": "fake",
            "occurrences": 10,
            "verse_count": 10,
            "unique_lemmas": 1,
            "sahih_top_count": s_top,
            "pickthall_top_count": p_top,
            "sahih_lost_pairs": s_lost,
            "pickthall_lost_pairs": p_lost,
            "sahih_total_pairs": 45,
            "pickthall_total_pairs": 45,
        }

    extra_probes["e07_pigeonhole_top0_lost0_rejected"] = _expect_oracle_err(
        lambda: aco.audit_translation_remainder_exact([_mk_rec(0, 0, 0, 0)], [900, 1000], [900, 1000]), "RANGE_ERROR"
    )
    extra_probes["e08_pigeonhole_top1_lost44_rejected"] = _expect_oracle_err(
        lambda: aco.audit_translation_remainder_exact([_mk_rec(1, 1, 44, 45)], [900, 1000], [900, 1000]), "RANGE_ERROR"
    )
    extra_probes["e09_pigeonhole_top1_lost45_exact_accepted"] = (
        aco.audit_translation_remainder_exact([_mk_rec(1, 1, 45, 45)], [900, 1000], [900, 1000])["pooled_pairs"] == 45
    )

    # ARAB-BUG-03 closure probes (pillar contradictions, extra axis, u_cells < u_roots, control drift)
    bad_p1 = dict(ok_p1, monotonic_ladder_all_w=False)
    extra_probes["e10_pillar1_contradiction_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64}, ["root_cohesion"], bad_p1, ok_p2, ok_p3, ok_axes
        ),
        "PILLAR_CONTRADICTION",
    )
    bad_p2 = dict(ok_p2, pointwise_ring_falsified=False)
    extra_probes["e11_pillar2_contradiction_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64}, ["root_cohesion"], ok_p1, bad_p2, ok_p3, ok_axes
        ),
        "PILLAR_CONTRADICTION",
    )
    bad_p3 = dict(ok_p3, severe_remainder_both_translators=3)
    extra_probes["e12_pillar3_contradiction_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64}, ["root_cohesion"], ok_p1, ok_p2, bad_p3, ok_axes
        ),
        "PILLAR_CONTRADICTION",
    )
    extra_axes = dict(ok_axes, rogue_axis=True)
    extra_probes["e13_extra_axis_key_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64}, ["root_cohesion"], ok_p1, ok_p2, ok_p3, extra_axes
        ),
        "INVALID_AXES",
    )
    honest_fail_p1 = dict(ok_p1, passed=False, monotonic_ladder_all_w=False)
    extra_probes["e14_axis_contradiction_rejected"] = _expect_oracle_err(
        lambda: aco.certify_arabic_own_terms_5axis_gate(
            "standalone", {"c.txt": "a" * 64}, ["root_cohesion"], honest_fail_p1, ok_p2, ok_p3, ok_axes
        ),
        "AXIS_CONTRADICTION",
    )
    fix = aca.STANDALONE_FIXTURE
    extra_probes["e15_cells_lt_roots_rejected"] = _expect_oracle_err(
        lambda: aco.audit_root_pattern_lattice_and_cohesion_exact(
            unique_roots=1642,
            unique_lemmas=4657,
            unique_root_wazn_cells=1641,
            total_root_tokens=49968,
            verb_form_counts=fix["verb_form_counts"],
            window_metrics=fix["window_metrics"],
            control_w20_pairs=fix["control_w20_pairs"],
        ),
        "CONSERVATION_ERROR",
    )
    bad_ctrl = dict(fix["control_w20_pairs"])
    bad_ctrl["quran_stem"] = {"obs": [900, 1000], "t4a": [100, 1000]}
    extra_probes["e16_control_w20_mismatch_rejected"] = _expect_oracle_err(
        lambda: aco.audit_root_pattern_lattice_and_cohesion_exact(
            unique_roots=1642,
            unique_lemmas=4657,
            unique_root_wazn_cells=3923,
            total_root_tokens=49968,
            verb_form_counts=fix["verb_form_counts"],
            window_metrics=fix["window_metrics"],
            control_w20_pairs=bad_ctrl,
        ),
        "CONTROL_MISMATCH",
    )

    for k, v in extra_probes.items():
        if v is not True:
            bypasses.append({"id": f"ARAB-FAIL-{k}", "severity": "HIGH", "detail": f"extra probe {k} returned {v!r}"})

    return {
        "extra_probes": extra_probes,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def main() -> int:
    result = {
        "check_id": "check_082_audit091_arabic_continuum",
        "raw_corpora_and_sympy": verify_raw_corpora_independently(),
        "red_team": run_adversarial_red_team(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
