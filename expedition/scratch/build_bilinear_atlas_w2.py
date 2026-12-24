#!/usr/bin/env python3
"""Assemble studies/frontier-math-certificates-w2/certificates/bilinear_atlas_w2.json
from verified Wave-2 F_2 flip-graph witnesses, exact de Groote sparsification,
exact {-1, 0, +1} Z-lifts, and exact mod-4 Farkas dual obstruction certificates.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")
import check_z_lift as czl  # noqa: E402

SEEDS_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/_tmp_vec3w2/seeds")
OUT_PATH = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3-w2/"
    "studies/frontier-math-certificates-w2/certificates/bilinear_atlas_w2.json"
)


def terms_nnz(terms: list[tuple[int, int, int]]) -> int:
    return sum(u.bit_count() + v.bit_count() + w.bit_count() for u, v, w in terms)


def main() -> None:
    specs = [
        ("f2_234_r20_sparse", "z_234_r20", "fin_234.txt",
         "Optimal rank-20 <2,3,4> F_2 witness after de Groote GL_2xGL_3xGL_4 descent; lifts directly to {-1,0,+1} over Z."),
        ("f2_245_r33_sparse", "z_245_r33", "fin_245.txt",
         "Optimal rank-33 <2,4,5> F_2 witness after de Groote descent (330->254 NNZ); gauge-fixing removes sign obstruction and yields exact {-1,0,+1} Z scheme."),
        ("f2_255_r40_sparse", "z_255_r40", "fin_255.txt",
         "Rank-40 <2,5,5> F_2 witness discovered via bridge search (42->40 in 0.82s) and de Groote sparsified (515->360 NNZ); lifts directly to {-1,0,+1} over Z."),
        ("f2_344_r39_pre_degroote", None, "br_344_a.txt",
         "Pre-de-Groote rank-39 <3,4,4> witness (486 NNZ): support-preserving sign-lift obstructed mod 4 (71-triple Farkas cert), yet unrestricted Hensel-liftable."),
        ("f2_344_r39_sparse", "z_344_r39", "fin_344.txt",
         "De Groote sparsified rank-39 <3,4,4> witness (600->297 NNZ, -50.5%); gauge-fixing unlocks exact {-1,0,+1} Z scheme on first mod-4 linear solve."),
        ("f2_345_r48_sparse", "z_345_r48", "fin_345.txt",
         "Rank-48 <3,4,5> witness discovered via bridge search (49->48 in 0.63s) and de Groote sparsified (555->350 NNZ); lifts directly to {-1,0,+1} over Z."),
        ("f2_444_r47_sparse", None, "fin_444.txt",
         "Rank-47 <4,4,4> F_2 witness after de Groote GL_4^3 descent (728->480 NNZ, -34.1%); isolated flip-graph vertex with exact 237-triple unrestricted mod-4 Farkas obstruction proving no Z or 2-adic lift exists."),
        ("f2_445_r63_sparse", None, "fin_445.txt",
         "Rank-63 <4,4,5> F_2 witness (528 NNZ, matching AlphaTensor rank 63) inheriting the gauge-invariant 237-triple unrestricted mod-4 Farkas obstruction."),
        ("f2_455_r80_sparse", "z_455_r80", "fin_455.txt",
         "Rank-80 <4,5,5> witness (720 NNZ, -20% vs naive 100) from twin <2,5,5> R=40 composition; lifts directly to exact {-1,0,+1} integer scheme over Z."),
    ]

    integer_schemes = []
    f2_schemes = []

    for f2_name, z_name, fname, note in specs:
        m, n, p, terms = czl.load_txt(str(SEEDS_DIR / fname))
        nnz = terms_nnz(terms)
        sign_res = czl.analyze_mod4_lift(m, n, p, terms, support_only=True)
        hensel_res = czl.analyze_mod4_lift(m, n, p, terms, support_only=False)

        if sign_res["liftable_mod4"]:
            sign_status = "liftable_exact_z" if sign_res["z_errs_initial"] == 0 else "liftable_mod4"
            sign_cert = None
        else:
            if not czl.verify_dual_cert_independent(m, n, p, terms, True, sign_res["dual_cert"]):
                raise RuntimeError(f"Sign dual cert check failed for {f2_name}")
            sign_status = "obstructed_mod4"
            sign_cert = sign_res["dual_cert"]

        if hensel_res["liftable_mod4"]:
            hensel_status = "liftable_mod4"
            hensel_cert = None
        else:
            if not czl.verify_dual_cert_independent(m, n, p, terms, False, hensel_res["dual_cert"]):
                raise RuntimeError(f"Hensel dual cert check failed for {f2_name}")
            hensel_status = "obstructed_mod4_no_2adic_lift"
            hensel_cert = hensel_res["dual_cert"]

        f2_schemes.append({
            "name": f2_name,
            "format": [m, n, p],
            "rank": len(terms),
            "nnz": nnz,
            "entries": (m * n) * (n * p) * (m * p),
            "mod4_sign_status": sign_status,
            "mod4_hensel_status": hensel_status,
            "mod4_sign_dual_cert": sign_cert,
            "mod4_unrestricted_dual_cert": hensel_cert,
            "terms_bitmask": [[u, v, w] for u, v, w in terms],
            "notes": note,
        })

        if z_name is not None:
            if not sign_res["liftable_mod4"] or sign_res["z_errs_initial"] != 0:
                raise RuntimeError(f"Expected exact Z lift for {z_name}, got {sign_res}")
            integer_schemes.append({
                "name": z_name,
                "format": [m, n, p],
                "rank": len(terms),
                "nnz": nnz,
                "entries": (m * n) * (n * p) * (m * p),
                "coeff_alphabet": [-1, 0, 1],
                "source_f2_scheme": f2_name,
                "U": sign_res["U4"],
                "V": sign_res["V4"],
                "W": sign_res["W4"],
            })

    atlas = {
        "schema_version": "bilinear_atlas_w2_v1",
        "zero_floats": True,
        "summary": {
            "integer_scheme_count": len(integer_schemes),
            "f2_scheme_count": len(f2_schemes),
            "total_mod4_dual_certs": sum(
                (1 if s["mod4_sign_dual_cert"] is not None else 0)
                + (1 if s["mod4_unrestricted_dual_cert"] is not None else 0)
                for s in f2_schemes
            ),
        },
        "integer_schemes": integer_schemes,
        "f2_schemes": f2_schemes,
    }
    OUT_PATH.write_text(json.dumps(atlas, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH} ({OUT_PATH.stat().st_size} bytes)")
    print(f"  integer_schemes: {len(integer_schemes)}")
    print(f"  f2_schemes:      {len(f2_schemes)}")
    print(f"  dual_certs:      {atlas['summary']['total_mod4_dual_certs']}")


if __name__ == "__main__":
    main()
