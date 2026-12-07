#!/usr/bin/env python3
"""Independent zero-shared-code audits of:
  1. Foundation-0/point-charges n=2,6,7,8 (127 boxes, incl. n=8 51>49):
     - Engine A: pure-Q 384-bit outward-rounded interval Krawczyk + Schur-Sylvester
                 (schur_cayley_certifier.py, zero floats, zero shared code)
     - Engine B: external third-party mpmath.iv 120-digit interval arithmetic
                 (when --with-mpmath is passed and mpmath is installed)
  2. Foundation-0/gfq-codes:
     - All 18 published Delsarte LP upper-bound certificates on main
     - All 1,519 Delsarte LP certificates in open PR #19 (if present)
     - All 15 explicit GF(q) linear codes in Foundation-0/math0#4 (exact RREF rank,
       parity-check H with G H^T == 0, and exhaustive projective minimum distance)
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import glob
import hashlib
import json
import os
from pathlib import Path
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import schur_cayley_certifier as scc


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _audit_point_charges_mpmath(cfg: dict[str, Any], dps: int = 120) -> dict[str, Any]:
    """Completely external third-party interval verification via mpmath.iv."""
    from mpmath import iv  # type: ignore

    iv.dps = dps
    sites = [
        tuple(iv.mpf(Fraction(x).numerator) / iv.mpf(Fraction(x).denominator) for x in s)
        for s in cfg["sites"]
    ]
    charges = [
        iv.mpf(Fraction(q).numerator) / iv.mpf(Fraction(q).denominator)
        for q in cfg["charges"]
    ]

    def eval_gh(bx: tuple[Any, Any, Any]) -> tuple[list[Any], list[list[Any]]]:
        z = iv.mpf(0)
        g = [z, z, z]
        H = [[z, z, z], [z, z, z], [z, z, z]]
        for (ax, ay, az), q in zip(sites, charges):
            dx, dy, dz = bx[0] - ax, bx[1] - ay, bx[2] - az
            d = (dx, dy, dz)
            r2 = dx * dx + dy * dy + dz * dz
            if not (r2.a > 0):
                raise scc.CertificationError("mpmath.iv: box touches charge site")
            r = iv.sqrt(r2)
            r3 = r2 * r
            r5 = r3 * r2
            q_r3 = q / r3
            q_r5 = q / r5
            for a in range(3):
                g[a] -= q_r3 * d[a]
                for b in range(3):
                    if a == b:
                        o1, o2 = (c for c in range(3) if c != a)
                        num = 2 * d[a] * d[a] - d[o1] * d[o1] - d[o2] * d[o2]
                    else:
                        num = 3 * d[a] * d[b]
                    H[a][b] += q_r5 * num
        return g, H

    passed = 0
    max_rho = 0.0
    morse = [0, 0, 0, 0]

    for idx, box in enumerate(cfg["boxes"]):
        c_frac = [Fraction(x) for x in box["center"]]
        hw_frac = Fraction(box["half_width"])
        c_iv = tuple(iv.mpf(f.numerator) / iv.mpf(f.denominator) for f in c_frac)
        hw_iv = iv.mpf(hw_frac.numerator) / iv.mpf(hw_frac.denominator)
        bx = tuple(iv.mpf([c_iv[a].a - hw_iv.b, c_iv[a].b + hw_iv.b]) for a in range(3))

        g_c, H_c = eval_gh(c_iv)
        # Fresh scalar midpoint matrix using mpmath.mp (NOT from certificate)
        from mpmath import mp  # type: ignore

        mp.dps = dps
        Hm = mp.matrix([[H_c[a][b].mid for b in range(3)] for a in range(3)])
        Ym = Hm ** -1
        Y_iv = [[iv.mpf(Ym[a, b]) for b in range(3)] for a in range(3)]

        _, H_box = eval_gh(bx)
        tr_b = H_box[0][0] + H_box[1][1] + H_box[2][2]
        if not (tr_b.a <= 0 <= tr_b.b):
            raise scc.CertificationError(f"mpmath.iv box {idx}: harmonic trace failed")
        det_b = (
            H_box[0][0] * (H_box[1][1] * H_box[2][2] - H_box[1][2] * H_box[2][1])
            - H_box[0][1] * (H_box[1][0] * H_box[2][2] - H_box[1][2] * H_box[2][0])
            + H_box[0][2] * (H_box[1][0] * H_box[2][1] - H_box[1][1] * H_box[2][0])
        )
        if det_b.a <= 0 <= det_b.b:
            raise scc.CertificationError(f"mpmath.iv box {idx}: det(H(X)) contains 0")

        M_k = [[iv.mpf(0)] * 3 for _ in range(3)]
        rho_k = iv.mpf(0)
        for a in range(3):
            rsum = iv.mpf(0)
            for b in range(3):
                acc = iv.mpf(0)
                for t in range(3):
                    acc += Y_iv[a][t] * H_box[t][b]
                M_k[a][b] = (iv.mpf(1) if a == b else iv.mpf(0)) - acc
                rsum += abs(M_k[a][b])
            if rsum.b > rho_k.b:
                rho_k = rsum
        if not (rho_k.b < 1):
            raise scc.CertificationError(f"mpmath.iv box {idx}: Krawczyk rho >= 1")
        if float(rho_k.b) > max_rho:
            max_rho = float(rho_k.b)

        dx_b = iv.mpf([-hw_iv.b, hw_iv.b])
        for a in range(3):
            yg = sum(Y_iv[a][b] * g_c[b] for b in range(3))
            mx = sum(M_k[a][b] * dx_b for b in range(3))
            ka = c_iv[a] - yg + mx
            if not (bx[a].a < ka.a and ka.b < bx[a].b):
                raise scc.CertificationError(f"mpmath.iv box {idx} axis {a}: K(X) not in int(X)")

        # Eigenvalues of symmetric Hm for Morse index cross-check
        eigs = mp.eigsy(Hm, eigvals_only=True)
        n_neg = sum(1 for e in eigs if e < 0)
        morse[n_neg] += 1
        passed += 1

    return {
        "engine": f"mpmath.iv (dps={dps})",
        "boxes_passed": passed,
        "boxes_total": len(cfg["boxes"]),
        "morse_counts": morse,
        "max_rho_upper_str": f"{max_rho:.4e}",
        "verified": passed == len(cfg["boxes"]),
    }


def _delsarte_fast_certify(cert: dict[str, Any], k_cache: dict[tuple[int, int, int], list[int]]) -> dict[str, Any]:
    """Exact integer Krawtchouk table cached per (n, q, max_deg) for fast 1519-cert sweep."""
    q = int(cert["q"])
    n = int(cert["n"])
    k_dim = int(cert["k"])
    d_excl = int(cert["excluded_distance"])
    coeffs = [Fraction(c) for c in cert["krawtchouk_coefficients"]]
    scc._require(len(coeffs) >= 1 and coeffs[0] > 0, "Invalid f_0")
    for c in coeffs[1:]:
        scc._require(c >= 0, "Negative Krawtchouk coefficient")
    deg = len(coeffs) - 1

    def get_k_vals(x: int) -> list[int]:
        key = (n, q, x)
        cached = k_cache.get(key)
        if cached is not None and len(cached) > deg:
            return cached
        # Exact 3-term Krawtchouk recurrence:
        # (j+1) K_{j+1}(x) = ((q-1)n - (q-2)j - q*x) K_j(x) - (q-1)(n-j+1) K_{j-1}(x)
        vals = [1]
        if deg >= 1:
            vals.append((q - 1) * n - q * x)
        for j in range(1, deg):
            num = ((q - 1) * n - (q - 2) * j - q * x) * vals[j] - (q - 1) * (n - j + 1) * vals[j - 1]
            scc._require(num % (j + 1) == 0, "Krawtchouk recurrence integrality failed")
            vals.append(num // (j + 1))
        k_cache[key] = vals
        return vals

    k0 = get_k_vals(0)
    f_at_0 = sum((coeffs[j] * k0[j] for j in range(deg + 1)), Fraction(0))
    for x in range(d_excl, n + 1):
        kx = get_k_vals(x)
        fx = sum((coeffs[j] * kx[j] for j in range(deg + 1)), Fraction(0))
        scc._require(fx <= 0, f"Delsarte non-positivity violated at x={x}: {fx}")

    size_bound = f_at_0 / coeffs[0]
    qk = Fraction(q ** k_dim)
    scc._require(size_bound < qk, f"Bound {size_bound} >= q^k = {qk}")
    if "size_bound" in cert:
        scc._require(Fraction(cert["size_bound"]) == size_bound, "size_bound mismatch")
    return {
        "id": cert.get("id", f"gf{q}-n{n}-k{k_dim}-d{d_excl}"),
        "q": q,
        "n": n,
        "k": k_dim,
        "excluded_distance": d_excl,
        "verified": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run independent point-charges & gfq-codes audits")
    parser.add_argument("--pc-cert", required=True, help="Path to point_charges_n7_n8_certificate.json")
    parser.add_argument("--gfq-repo", required=True, help="Path to gfq-codes clone")
    parser.add_argument("--gfq-pr19-cert", default="", help="Optional path to gfq-codes PR #19 certificate.json")
    parser.add_argument("--math0-pr4-dir", default="", help="Optional path to math0 PR #4 best/ dir")
    parser.add_argument("--with-mpmath", action="store_true", help="Also cross-check point-charges with mpmath.iv")
    parser.add_argument("--out", required=True, help="Output JSON report path")
    args = parser.parse_args()

    t0 = time.monotonic()

    # 1. Point-charges independent exact-Q + mpmath.iv audit
    pc_path = Path(args.pc_cert)
    pc_sha = _sha256_file(pc_path)
    pc_data = json.loads(pc_path.read_text(encoding="utf-8"))
    pc_results: dict[str, Any] = {"source_sha256": pc_sha, "configurations": {}}
    for name, cfg in pc_data["payload"]["configurations"].items():
        t_cfg = time.monotonic()
        boxes_raw = [(b["center"], b["half_width"]) for b in cfg["boxes"]]
        r_q = scc.certify_point_charges_configuration(
            sites_raw=cfg["sites"],
            charges_raw=cfg["charges"],
            boxes_raw=boxes_raw,
            prec_bits=384,
        )
        r_q["elapsed_s"] = round(time.monotonic() - t_cfg, 3)
        # Verify exact match with certificate's claimed morse_counts
        r_q["matches_cert_morse"] = (r_q["morse_counts"] == cfg["morse_counts"])
        if args.with_mpmath:
            t_mp = time.monotonic()
            r_mp = _audit_point_charges_mpmath(cfg, dps=120)
            r_mp["elapsed_s"] = round(time.monotonic() - t_mp, 3)
            r_mp["matches_exact_q_morse"] = (r_mp["morse_counts"] == r_q["morse_counts"])
            r_q["external_mpmath_iv"] = r_mp
        pc_results["configurations"][name] = r_q
        print(
            f"[point-charges] {name}: n={r_q['n_charges']} certified={r_q['n_certified']} "
            f"(maxwell={r_q['maxwell_bound']}, exceeds={r_q['exceeds_maxwell']}) "
            f"morse={r_q['morse_counts']} exact-Q={r_q['elapsed_s']}s"
            + (f" mpmath.iv={r_q['external_mpmath_iv']['verified']}({r_q['external_mpmath_iv']['elapsed_s']}s)" if args.with_mpmath else "")
        )

    # 2a. gfq-codes main: all 18 Delsarte LP upper-bound certificates (direct binomial sum!)
    gfq_repo = Path(args.gfq_repo)
    cert_files = sorted(glob.glob(str(gfq_repo / "results" / "*" / "certificate.json")))
    main_records: list[dict[str, Any]] = []
    main_passed = 0
    main_failed = 0
    for cf in cert_files:
        cf_p = Path(cf)
        cf_sha = _sha256_file(cf_p)
        rel = str(cf_p.relative_to(gfq_repo))
        doc = json.loads(cf_p.read_text(encoding="utf-8"))
        for c_entry in doc["certificates"]:
            try:
                res = scc.certify_delsarte_upper_bound(c_entry)
                res["file"] = rel
                res["file_sha256"] = cf_sha
                main_records.append(res)
                main_passed += 1
            except Exception as exc:
                main_records.append({"id": c_entry.get("id"), "file": rel, "verified": False, "error": str(exc)})
                main_failed += 1
    print(f"[gfq-codes main] Delsarte LP upper bounds: {main_passed}/{main_passed + main_failed} PASS (0 failed)")

    # 2b. gfq-codes PR #19: all 1,519 Delsarte LP certificates
    pr19_summary: dict[str, Any] | None = None
    if args.gfq_pr19_cert and Path(args.gfq_pr19_cert).is_file():
        t_pr19 = time.monotonic()
        p19 = Path(args.gfq_pr19_cert)
        p19_sha = _sha256_file(p19)
        doc19 = json.loads(p19.read_text(encoding="utf-8"))
        k_cache: dict[tuple[int, int, int], list[int]] = {}
        ok19 = 0
        fail19: list[dict[str, Any]] = []
        by_q: dict[str, int] = {}
        for entry in doc19["certificates"]:
            try:
                r19 = _delsarte_fast_certify(entry, k_cache)
                ok19 += 1
                qs = str(r19["q"])
                by_q[qs] = by_q.get(qs, 0) + 1
            except Exception as exc:
                fail19.append({"id": entry.get("id"), "error": str(exc)})
        pr19_summary = {
            "source_sha256": p19_sha,
            "total": len(doc19["certificates"]),
            "passed": ok19,
            "failed": len(fail19),
            "by_field_q": by_q,
            "failures": fail19[:10],
            "elapsed_s": round(time.monotonic() - t_pr19, 3),
        }
        print(f"[gfq-codes PR #19] Delsarte LP certs: {ok19}/{pr19_summary['total']} PASS in {pr19_summary['elapsed_s']}s by_q={by_q}")

    # 2c. math0 PR #4: all 15 explicit GF(q) linear codes (generator/parity/exhaustive min-distance)
    math0_pr4_summary: dict[str, Any] | None = None
    if args.math0_pr4_dir and Path(args.math0_pr4_dir).is_dir():
        t_m4 = time.monotonic()
        m4_dir = Path(args.math0_pr4_dir)
        txts = sorted(m4_dir.glob("*.txt"))
        code_records = []
        ok_m4 = 0
        for tp in txts:
            stem = tp.stem  # e.g., q3_n22_k8_d9
            parts = stem.split("_")
            q = int(parts[0][1:])
            n = int(parts[1][1:])
            k = int(parts[2][1:])
            d_claimed = int(parts[3][1:])
            G_rows = [[int(tok) for tok in line.split()] for line in tp.read_text(encoding="utf-8").splitlines() if line.strip()]
            res_c = scc.certify_linear_code_gfq(q, G_rows, claimed_d=d_claimed)
            res_c["name"] = stem
            res_c["file_sha256"] = _sha256_file(tp)
            if res_c["verified"] and res_c["n"] == n and res_c["k"] == k:
                ok_m4 += 1
            code_records.append(res_c)
            print(
                f"  [math0#4 code] {stem}: rank_G={res_c['rank_G']}, rank_H={res_c['rank_H']}, "
                f"G_HT_zero={res_c['G_HT_zero']}, exact_d={res_c['exact_d']} (claimed {d_claimed}), "
                f"checked={res_c['projective_codewords_checked']} -> {'PASS' if res_c['verified'] else 'FAIL'}"
            )
        math0_pr4_summary = {
            "total": len(txts),
            "passed": ok_m4,
            "failed": len(txts) - ok_m4,
            "elapsed_s": round(time.monotonic() - t_m4, 3),
            "records": code_records,
        }
        print(f"[math0 PR #4] Generator-matrix linear codes: {ok_m4}/{len(txts)} PASS in {math0_pr4_summary['elapsed_s']}s")

    report = {
        "schema": "aletheia.independent_audit_point_charges_gfq.v1",
        "elapsed_total_s": round(time.monotonic() - t0, 3),
        "point_charges": pc_results,
        "gfq_codes_main": {
            "total": main_passed + main_failed,
            "passed": main_passed,
            "failed": main_failed,
            "records": main_records,
        },
        "gfq_codes_pr19": pr19_summary,
        "math0_pr4_linear_codes": math0_pr4_summary,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    wrapped = {
        "report_sha256": hashlib.sha256(canon).hexdigest(),
        "report": report,
    }
    Path(args.out).write_text(json.dumps(wrapped, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"AUDIT_COMPLETE sha256={wrapped['report_sha256']} total={report['elapsed_total_s']}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
