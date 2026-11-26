#!/usr/bin/env python3
"""Primary Arabic Corpus Pure-Q Verification Engines (Track S140).

Certifies four classical Arabic mathematical and astronomical engines from
primary corpus files on disk using strictly exact rational arithmetic
(fractions.Fraction, zero AST float literals, zero float() calls, zero bare
asserts, CPU-only Python 3 stdlib):

  - Engine A (Al-Biruni's Isti'ab al-Wujuh al-Mumkina fi San'at al-Asturlab
    & Ptolemy's Kitab Tastih Basit al-Kura): Exact rational stereographic
    projection S^2 \\ {N} <-> R^2, circle-to-circle / polar-circle-to-line
    preservation, conformal metric 4 / (1 + u^2 + v^2)^2, and exact algebraic
    isomorphism to the 3D-to-S^3 rational Cayley spinor lift in H_Q.
  - Engine B (Sharaf al-Din al-Tusi's al-Mu'adalat): Exact algebraic maximum
    M = 4a^3 / 27 at x_max = 2a / 3 for x^3 + c = a x^2 (a > 0), polynomial
    deficit factorization M - x^2(a - x) = ((3x - 2a)^2 (3x + a)) / 27 >= 0
    for x > 0, formal algebraic h-quotient derivative 2ax - 3x^2, and exact
    positive-root count trichotomy (c > M -> 0, c = M -> 1, 0 < c < M -> 2).
  - Engine C (Nasir al-Din al-Tusi's Kitab Shakl al-Qatta'): Exact planar
    Menelaus transversal signed product -1/1 (unsigned 1/1) from 2D Cartesian
    line intersections, and autonomous pure-Q Spherical Law of Sines
    sin(a)/sin(A) = sin(b)/sin(B) = sin(c)/sin(C) across right-angled (Book 4)
    and strictly oblique (Book 5) rational Pythagorean spherical triangles.
  - Engine D (Al-Battani's al-Zij al-Sabi'): Exact sexagesimal maximum solar
    equation ratio 1;59,10 / 60 = 715/21600 = 143/4320, Arabic primary-text
    center-offset 2;04,45 / 60 = 499/14400 (with 30-deg half-chord 1;02,22,30
    = 499/480), pure-Q polynomial arcsin + rational pi bounds bracketing
    arcsin(499/14400) within 1 arcsecond of 1 deg 59' 10'', and strict accuracy
    improvement over Ptolemy's 2;30 / 60 = 1/24 toward modern 2*e_earth = 167/5000.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import sys
from typing import Any


TRACK_ID = "S140"
SCHEMA_VERSION = "s140-primary-heritage-engines-v1"
CORPUS_NAMESPACE = "islamic-scientific-heritage-text"
SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CERT_PATH = SCRIPT_DIR / "s140_primary_heritage_certificate.json"
PREREG_REL_PATH = "notes/portals_wave17_2026_11_26/PREREG_W17_HERITAGE_FRACTALS_CONVERGENCE.md"
PREREG_PINNED_SHA256 = "5d603e54e88215bb626c57044875cd55755eed6b1b44d16e55825a5d4862eef3"

HEX_LOWER_CHARS = frozenset("0123456789abcdef")

PRIMARY_SOURCE_SPECS: tuple[dict[str, Any], ...] = (
    {
        "source_id": "engine_a_biruni_istiab",
        "engine": "A",
        "rel_path": (
            "islamic-scientific-heritage-text/02_astronomy/"
            "openiti_classical_astronomy/full_texts/"
            "02_استيعاب_الوجوه_الممكنة_في_صنعة_الأس.md"
        ),
        "bytes": 155978,
        "lines": 1704,
        "sha256": "be393fecf6d0394af949c305d5c31e9621abd48d61b5537d6e83547d87eba666",
    },
    {
        "source_id": "engine_a_ptolemy_tastih",
        "engine": "A",
        "rel_path": (
            "islamic-scientific-heritage-text/02_astronomy/"
            "ptolemaeus_arabus_corpus/full_texts/"
            "01_A.6.1_Kitāb_Tasṭīḥ_basīṭ_al-kura.md"
        ),
        "bytes": 74210,
        "lines": 209,
        "sha256": "452cf84124f5b4bb94352b2679fb4614a675e6b39cae35cbb83121235e95948b",
    },
    {
        "source_id": "engine_b_sharaf_readme",
        "engine": "B",
        "rel_path": (
            "islamic-scientific-heritage-text/03_mathematics/"
            "sharaf_al_din_al_tusi_d609h/al_muadilat_al_jabr_wa_al_handasa/README.md"
        ),
        "bytes": 1423,
        "lines": 18,
        "sha256": "bee943340dc50a7b7e7aff15c458f8eed95f2faee8007c3feee03d4ed430e218",
    },
    {
        "source_id": "engine_b_rashed_schema",
        "engine": "B",
        "rel_path": (
            "islamic-scientific-heritage-text/03_mathematics/"
            "sharaf_al_din_al_tusi_d609h/al_muadilat_al_jabr_wa_al_handasa/"
            "02_critical_arabic_edition/roshdi_rashed_al_muadilat_1986/schema_metadata.json"
        ),
        "bytes": 1721,
        "lines": 23,
        "sha256": "f766d65830fb34f02940bc50313d9287ea56d4385c5e05f29237a124e9f507db",
    },
    {
        "source_id": "engine_b_sezgin_gas_vol5",
        "engine": "B",
        "rel_path": (
            "islamic-scientific-heritage-text/03_mathematics/"
            "fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md"
        ),
        "bytes": 1611304,
        "lines": 12013,
        "sha256": "fd657393de70569f005e64188b1f103938904e61bc021d94c5989dd6e34fdfd4",
    },
    {
        "source_id": "engine_c_nasir_qatta_readme",
        "engine": "C",
        "rel_path": (
            "islamic-scientific-heritage-text/03_mathematics/"
            "nasir_al_din_al_tusi_597_672h/kitab_shakl_al_qatta/README.md"
        ),
        "bytes": 1416,
        "lines": 16,
        "sha256": "8f459ac01d431c40c40dbc7747edb7f8f7bebacb3fc6e721ffce38893cf1c7a9",
    },
    {
        "source_id": "engine_c_nasir_qatta_catalog",
        "engine": "C",
        "rel_path": (
            "islamic-scientific-heritage-text/03_mathematics/"
            "nasir_al_din_al_tusi_597_672h/kitab_shakl_al_qatta/"
            "shakl_al_qatta_catalog.jsonl"
        ),
        "bytes": 1470,
        "lines": 5,
        "sha256": "e1cf7f06df13b8a758a04aa48079a435713f8b4ec3fec97581d6dcbd9e826f7d",
    },
    {
        "source_id": "engine_d_battani_zij_text",
        "engine": "D",
        "rel_path": (
            "islamic-scientific-heritage-text/02_astronomy/"
            "openiti_classical_astronomy/full_texts/01_زيج_الصابئ__الزيج_.md"
        ),
        "bytes": 699110,
        "lines": 4727,
        "sha256": "1c5574ab55377c827e6258b0572ed8b26575ac2f14f33e435bf6f073a1d2c799",
    },
    {
        "source_id": "engine_d_battani_zij_catalog",
        "engine": "D",
        "rel_path": (
            "islamic-scientific-heritage-text/02_astronomy/"
            "abu_abdallah_al_battani_244_317h/al_zij_al_sabi/"
            "al_zij_al_sabi_catalog.jsonl"
        ),
        "bytes": 1562,
        "lines": 5,
        "sha256": "6b967392e11b8e9a3562c008bb307e4dda1c7544bf3b397d19d0fe627e346e64",
    },
)

PRIMARY_SLICE_SPECS: tuple[dict[str, Any], ...] = (
    {
        "slice_id": "biruni_istiab_planisphere_header_l17",
        "source_id": "engine_a_biruni_istiab",
        "line_anchor": "L17",
        "byte_start": 1064,
        "byte_end": 1253,
        "slice_sha256": "19c93b07a6a1c1666303c001332e9d671ae57cfab0ed8b686e01c76ec3499b4b",
    },
    {
        "slice_id": "ptolemy_tastih_title_l17",
        "source_id": "engine_a_ptolemy_tastih",
        "line_anchor": "L17",
        "byte_start": 518,
        "byte_end": 554,
        "slice_sha256": "e779cfd30da4b3af30ba57d06a7672c5303862d2e74a262fc99fbbb5fd4fddaa",
    },
    {
        "slice_id": "battani_solar_eccentricity_proof_l1441_1449",
        "source_id": "engine_d_battani_zij_text",
        "line_anchor": "L1441-L1449",
        "byte_start": 208311,
        "byte_end": 209749,
        "slice_sha256": "7bfabf0cf491dece6a20033b989232d0cf877f7a641b37fbd01741602fc2c04f",
    },
)


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed runtime invariant guard surviving python3 -O."""
    if not cond:
        raise ValueError(msg)


def require_fraction(val: Any, name: str) -> Fraction:
    """Require an exact fractions.Fraction instance (rejects int/bool/float/str)."""
    require_ok(isinstance(val, Fraction), f"{name} must be Fraction")
    return val


def is_exact_int(val: Any) -> bool:
    """Return True iff val is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def is_sha256_hex(val: Any) -> bool:
    """Return True iff val is a 64-character lowercase hexadecimal string."""
    return isinstance(val, str) and len(val) == 64 and set(val) <= HEX_LOWER_CHARS


def is_strict_open_bracket_q(lo: Fraction, val: Fraction, hi: Fraction) -> bool:
    """Return True iff lo < val < hi in exact Q."""
    require_fraction(lo, "lo")
    require_fraction(val, "val")
    require_fraction(hi, "hi")
    return lo < val and val < hi


def is_valid_sexagesimal_tail_digit(digit: Any) -> bool:
    """Return True iff digit is an exact int in [0, 59]."""
    return is_exact_int(digit) and 0 <= digit and digit < 60


def has_strict_sign_change_bracket_q(g0: Fraction, g_mid: Fraction, g1: Fraction) -> bool:
    """Return True iff g0 > 0, g_mid < 0, and g1 > 0 in exact Q."""
    require_fraction(g0, "g0")
    require_fraction(g_mid, "g_mid")
    require_fraction(g1, "g1")
    zero = Fraction(0, 1)
    return g0 > zero and g_mid < zero and g1 > zero


def is_oblique_spherical_cosines_q(
    cos_big_a: Fraction, cos_big_b: Fraction, cos_big_c: Fraction
) -> bool:
    """Return True iff all three spherical vertex angle cosines are non-zero."""
    require_fraction(cos_big_a, "cos_big_a")
    require_fraction(cos_big_b, "cos_big_b")
    require_fraction(cos_big_c, "cos_big_c")
    zero = Fraction(0, 1)
    return cos_big_a != zero and cos_big_b != zero and cos_big_c != zero


def all_four_engines_certified(a_ok: bool, b_ok: bool, c_ok: bool, d_ok: bool) -> bool:
    """Return True iff all four heritage engine predicates hold simultaneously."""
    return bool(a_ok) and bool(b_ok) and bool(c_ok) and bool(d_ok)


def q_to_str(val: Fraction) -> str:
    """Serialize Fraction canonically as 'num/den'."""
    require_fraction(val, "val")
    return f"{val.numerator}/{val.denominator}"


def str_to_q(text: Any, name: str) -> Fraction:
    """Parse canonical 'num/den' string into exact reduced Fraction."""
    require_ok(isinstance(text, str), f"{name} must be str")
    num_s, _, den_s = text.partition("/")
    num = int(num_s, 10)
    den = int(den_s, 10)
    require_ok(den > 0, f"{name} denominator must be positive")
    frac = Fraction(num, den)
    require_ok(q_to_str(frac) == text, f"{name} must be in canonical reduced form")
    return frac


def exact_sqrt_q(val: Fraction, name: str) -> Fraction:
    """Return exact non-negative rational square root of val or raise ValueError."""
    require_fraction(val, name)
    require_ok(val >= Fraction(0, 1), f"{name} must be non-negative for sqrt")
    num = val.numerator
    den = val.denominator
    root_num = math.isqrt(num)
    root_den = math.isqrt(den)
    require_ok(root_num * root_num == num, f"{name} numerator is not a perfect square")
    require_ok(root_den * root_den == den, f"{name} denominator is not a perfect square")
    return Fraction(root_num, root_den)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON serialization."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    """Return lowercase SHA-256 hex digest of bytes."""
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Primary Source Corpus Provenance Verification
# ---------------------------------------------------------------------------


def verify_corpus_against_root(
    corpus_root: Path,
    source_specs: tuple[dict[str, Any], ...] = PRIMARY_SOURCE_SPECS,
    slice_specs: tuple[dict[str, Any], ...] = PRIMARY_SLICE_SPECS,
) -> list[dict[str, Any]]:
    """Verify every primary file byte length, line count, SHA-256, and slice SHA-256."""
    require_ok(corpus_root.is_dir(), "corpus_root directory does not exist")
    prefix = CORPUS_NAMESPACE + "/"
    raw_by_id: dict[str, bytes] = {}
    verified_records: list[dict[str, Any]] = []

    for spec in source_specs:
        rel_path = spec["rel_path"]
        require_ok(isinstance(rel_path, str), "rel_path must be str")
        require_ok(rel_path.startswith(prefix), "rel_path must start with corpus namespace")
        sub_rel = rel_path[len(prefix) :]
        require_ok(".." not in Path(sub_rel).parts, "rel_path must not traverse upward")
        full_path = corpus_root / sub_rel
        require_ok(full_path.is_file(), f"missing primary corpus file: {rel_path}")
        raw = full_path.read_bytes()
        line_count = len(raw.decode("utf-8").splitlines())
        digest = sha256_bytes(raw)
        require_ok(len(raw) == spec["bytes"], f"byte count mismatch for {spec['source_id']}")
        require_ok(line_count == spec["lines"], f"line count mismatch for {spec['source_id']}")
        require_ok(digest == spec["sha256"], f"sha256 mismatch for {spec['source_id']}")
        raw_by_id[spec["source_id"]] = raw
        verified_records.append(
            {
                "source_id": spec["source_id"],
                "engine": spec["engine"],
                "rel_path": rel_path,
                "bytes": len(raw),
                "lines": line_count,
                "sha256": digest,
            }
        )

    for sl in slice_specs:
        src_id = sl["source_id"]
        require_ok(src_id in raw_by_id, f"unknown source_id in slice spec: {src_id}")
        raw = raw_by_id[src_id]
        start = sl["byte_start"]
        end = sl["byte_end"]
        require_ok(is_exact_int(start), "byte_start must be int")
        require_ok(is_exact_int(end), "byte_end must be int")
        require_ok(0 <= start, "byte_start must be non-negative")
        require_ok(start < end, "byte_start must be < byte_end")
        require_ok(end <= len(raw), "byte_end exceeds source byte length")
        excerpt_bytes = raw[start:end]
        excerpt_bytes.decode("utf-8")
        slice_digest = sha256_bytes(excerpt_bytes)
        require_ok(
            slice_digest == sl["slice_sha256"],
            f"slice_sha256 mismatch for {sl['slice_id']}",
        )

    return verified_records


def resolve_prereg_sha256(prereg_path: Path | None = None) -> str:
    """Verify sibling pre-registration file when present and return its SHA-256."""
    candidate = prereg_path if prereg_path is not None else (SCRIPT_DIR.parent / PREREG_REL_PATH)
    if candidate.is_file():
        digest = sha256_bytes(candidate.read_bytes())
        require_ok(digest == PREREG_PINNED_SHA256, "pre-registration SHA-256 mismatch")
        return digest
    return PREREG_PINNED_SHA256


def build_provenance_manifest(corpus_root: Path | None = None) -> dict[str, Any]:
    """Build canonical primary-source provenance manifest, live-checking disk when present."""
    prereg_sha = resolve_prereg_sha256()
    resolved_root = corpus_root
    if resolved_root is None:
        home_env = os.environ.get("HOME", "")
        if home_env:
            candidate = Path(home_env) / "hf-datasets" / CORPUS_NAMESPACE
            if candidate.is_dir():
                resolved_root = candidate

    if resolved_root is not None:
        sources = verify_corpus_against_root(resolved_root)
    else:
        sources = [dict(spec) for spec in PRIMARY_SOURCE_SPECS]

    slices = [dict(sl) for sl in PRIMARY_SLICE_SPECS]
    return {
        "corpus_namespace": CORPUS_NAMESPACE,
        "prereg_rel_path": PREREG_REL_PATH,
        "prereg_sha256": prereg_sha,
        "primary_sources": sources,
        "primary_excerpt_slices": slices,
    }


# ---------------------------------------------------------------------------
# Engine A: Al-Biruni & Ptolemy Stereographic Projection + Cayley Spinor Lift
# ---------------------------------------------------------------------------


def stereographic_inverse_s2_q(u: Fraction, v: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Inverse stereographic map Phi: Q^2 -> S^2(Q) \\ {(0, 0, 1)} from North Pole."""
    require_fraction(u, "u")
    require_fraction(v, "v")
    r_sq = u * u + v * v
    denom = Fraction(1, 1) + r_sq
    two = Fraction(2, 1)
    x = (two * u) / denom
    y = (two * v) / denom
    z = (r_sq - Fraction(1, 1)) / denom
    return (x, y, z)


def stereographic_forward_r2_q(x: Fraction, y: Fraction, z: Fraction) -> tuple[Fraction, Fraction]:
    """Forward stereographic map Pi: S^2(Q) \\ {(0, 0, 1)} -> Q^2 from North Pole."""
    require_fraction(x, "x")
    require_fraction(y, "y")
    require_fraction(z, "z")
    require_ok(x * x + y * y + z * z == Fraction(1, 1), "point must lie on unit sphere S^2")
    require_ok(z != Fraction(1, 1), "North Pole (0, 0, 1) is excluded from domain")
    one_minus_z = Fraction(1, 1) - z
    return (x / one_minus_z, y / one_minus_z)


def stereographic_conformal_metric_q(
    u: Fraction, v: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return pullback metric tensor (g_uu, g_uv, g_vv) of Phi(u, v) in exact Q."""
    require_fraction(u, "u")
    require_fraction(v, "v")
    one = Fraction(1, 1)
    two = Fraction(2, 1)
    four = Fraction(4, 1)
    denom_sq = (one + u * u + v * v) * (one + u * u + v * v)

    du_x = (two * (one - u * u + v * v)) / denom_sq
    du_y = (-four * u * v) / denom_sq
    du_z = (four * u) / denom_sq

    dv_x = (-four * u * v) / denom_sq
    dv_y = (two * (one + u * u - v * v)) / denom_sq
    dv_z = (four * v) / denom_sq

    g_uu = du_x * du_x + du_y * du_y + du_z * du_z
    g_uv = du_x * dv_x + du_y * dv_y + du_z * dv_z
    g_vv = dv_x * dv_x + dv_y * dv_y + dv_z * dv_z
    return (g_uu, g_uv, g_vv)


def spherical_plane_circle_image_q(
    a_coef: Fraction,
    b_coef: Fraction,
    c_coef: Fraction,
    d_coef: Fraction,
) -> dict[str, Any]:
    """Map spherical circle {Ax + By + Cz + D = 0} cap S^2 to planar circle or line."""
    require_fraction(a_coef, "a_coef")
    require_fraction(b_coef, "b_coef")
    require_fraction(c_coef, "c_coef")
    require_fraction(d_coef, "d_coef")
    norm_sq = a_coef * a_coef + b_coef * b_coef + c_coef * c_coef
    require_ok(norm_sq > d_coef * d_coef, "plane does not intersect S^2 in a non-degenerate circle")
    polar_sum = c_coef + d_coef
    if polar_sum == Fraction(0, 1):
        return {
            "kind": "line",
            "line_a": a_coef,
            "line_b": b_coef,
            "line_rhs": c_coef,
        }
    center_u = -a_coef / polar_sum
    center_v = -b_coef / polar_sum
    radius_sq = (norm_sq - d_coef * d_coef) / (polar_sum * polar_sum)
    return {
        "kind": "circle",
        "center_u": center_u,
        "center_v": center_v,
        "radius_sq": radius_sq,
    }


def quat_mul_q(
    p: tuple[Fraction, Fraction, Fraction, Fraction],
    q: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact Hamilton product in H_Q."""
    p0, p1, p2, p3 = p
    q0, q1, q2, q3 = q
    return (
        p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3,
        p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
        p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1,
        p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0,
    )


def cayley_ray_and_s3_spinor_q(
    w1: Fraction, w2: Fraction, w3: Fraction
) -> dict[str, tuple[Fraction, Fraction, Fraction, Fraction]]:
    """Compute rational Cayley ray C(w) = (1, w)/(1 + ||w||^2) and S^3 spinor (1+w)^2/(1+||w||^2)."""
    require_fraction(w1, "w1")
    require_fraction(w2, "w2")
    require_fraction(w3, "w3")
    one = Fraction(1, 1)
    norm_sq = w1 * w1 + w2 * w2 + w3 * w3
    denom = one + norm_sq
    ray = (one / denom, w1 / denom, w2 / denom, w3 / denom)
    raw = (one, w1, w2, w3)
    raw_sq = quat_mul_q(raw, raw)
    spinor_s3 = (
        raw_sq[0] / denom,
        raw_sq[1] / denom,
        raw_sq[2] / denom,
        raw_sq[3] / denom,
    )
    return {"ray": ray, "spinor_s3": spinor_s3}


def cayley_s3_inverse_q(
    q0: Fraction, q1: Fraction, q2: Fraction, q3: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Inverse 3D-from-S^3 stereographic projection from South Pole (-1, 0, 0, 0)."""
    require_fraction(q0, "q0")
    require_fraction(q1, "q1")
    require_fraction(q2, "q2")
    require_fraction(q3, "q3")
    require_ok(
        q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3 == Fraction(1, 1),
        "quaternion must lie on S^3",
    )
    require_ok(q0 != Fraction(-1, 1), "South Pole (-1, 0, 0, 0) excluded from domain")
    one_plus_q0 = Fraction(1, 1) + q0
    return (q1 / one_plus_q0, q2 / one_plus_q0, q3 / one_plus_q0)


def run_engine_a() -> dict[str, Any]:
    """Execute Engine A (Al-Biruni & Ptolemy stereographic + Cayley S^3 isomorphism)."""
    grid_points = (
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(3, 4), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(2, 3)),
        (Fraction(-5, 3), Fraction(7, 4)),
    )
    witness_rows: list[dict[str, Any]] = []
    roundtrip_checks: list[bool] = []
    conformal_checks: list[bool] = []
    iso_checks: list[bool] = []

    for u, v in grid_points:
        x, y, z = stereographic_inverse_s2_q(u, v)
        u_back, v_back = stereographic_forward_r2_q(x, y, z)
        norm_s2 = x * x + y * y + z * z
        g_uu, g_uv, g_vv = stereographic_conformal_metric_q(u, v)
        expected_g = Fraction(4, 1) / ((Fraction(1, 1) + u * u + v * v) ** 2)

        cayley = cayley_ray_and_s3_spinor_q(u, v, Fraction(0, 1))
        ray = cayley["ray"]
        spinor = cayley["spinor_s3"]
        ray_scaled_norm = (Fraction(1, 1) + u * u + v * v) * sum(c * c for c in ray)
        spinor_norm = sum(c * c for c in spinor)
        w_back = cayley_s3_inverse_q(*spinor)

        roundtrip_checks.extend((norm_s2 == Fraction(1, 1), u_back == u, v_back == v))
        conformal_checks.extend((g_uu == expected_g, g_vv == expected_g, g_uv == Fraction(0, 1)))
        iso_checks.extend(
            (
                ray_scaled_norm == Fraction(1, 1),
                spinor_norm == Fraction(1, 1),
                spinor == (-z, x, y, Fraction(0, 1)),
                w_back == (u, v, Fraction(0, 1)),
            )
        )
        witness_rows.append(
            {
                "uv": [q_to_str(u), q_to_str(v)],
                "xyz": [q_to_str(x), q_to_str(y), q_to_str(z)],
                "conformal_factor": q_to_str(g_uu),
                "cayley_spinor_s3": [q_to_str(c) for c in spinor],
            }
        )

    w3d = (Fraction(1, 2), Fraction(-2, 3), Fraction(3, 4))
    c3d = cayley_ray_and_s3_spinor_q(*w3d)
    sp3d = c3d["spinor_s3"]
    sp3d_norm = sum(c * c for c in sp3d)
    w3d_back = cayley_s3_inverse_q(*sp3d)
    iso_checks.extend((sp3d_norm == Fraction(1, 1), w3d_back == w3d))

    circ = spherical_plane_circle_image_q(
        Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(0, 1)
    )
    circle_checks: list[bool] = [
        circ["kind"] == "circle",
        circ["center_u"] == Fraction(-1, 2),
        circ["center_v"] == Fraction(-1, 1),
        circ["radius_sq"] == Fraction(9, 4),
    ]
    for t_param in (Fraction(0, 1), Fraction(1, 2), Fraction(-2, 1)):
        one_p_t2 = Fraction(1, 1) + t_param * t_param
        u_c = circ["center_u"] + Fraction(3, 2) * (Fraction(1, 1) - t_param * t_param) / one_p_t2
        v_c = circ["center_v"] + Fraction(3, 2) * (Fraction(2, 1) * t_param) / one_p_t2
        xc, yc, zc = stereographic_inverse_s2_q(u_c, v_c)
        planar_eq = (u_c - circ["center_u"]) ** 2 + (v_c - circ["center_v"]) ** 2
        plane_eq = xc + Fraction(2, 1) * yc + Fraction(2, 1) * zc
        circle_checks.extend((planar_eq == circ["radius_sq"], plane_eq == Fraction(0, 1)))

    polar_line = spherical_plane_circle_image_q(
        Fraction(3, 1), Fraction(4, 1), Fraction(5, 1), Fraction(-5, 1)
    )
    u_line = Fraction(1, 1)
    v_line = Fraction(1, 2)
    xl, yl, zl = stereographic_inverse_s2_q(u_line, v_line)
    polar_plane_val = Fraction(3, 1) * xl + Fraction(4, 1) * yl + Fraction(5, 1) * zl - Fraction(5, 1)
    circle_checks.extend(
        (
            polar_line["kind"] == "line",
            polar_line["line_a"] * u_line + polar_line["line_b"] * v_line == polar_line["line_rhs"],
            polar_plane_val == Fraction(0, 1),
        )
    )

    roundtrip_ok = all(roundtrip_checks)
    circle_ok = all(circle_checks)
    conformal_ok = all(conformal_checks)
    isomorphism_ok = all(iso_checks)
    passed = all((roundtrip_ok, circle_ok, conformal_ok, isomorphism_ok))
    return {
        "engine_id": "A",
        "novelty_tier": "N0_classical_theorem_plus_N1_cayley_spinor_bridge",
        "roundtrip_bijection_verified": roundtrip_ok,
        "circle_preservation_verified": circle_ok,
        "conformal_metric_verified": conformal_ok,
        "cayley_s3_isomorphism_verified": isomorphism_ok,
        "non_polar_circle": {
            "plane_abcd": ["1/1", "2/1", "2/1", "0/1"],
            "center_uv": [q_to_str(circ["center_u"]), q_to_str(circ["center_v"])],
            "radius_sq": q_to_str(circ["radius_sq"]),
        },
        "witness_3d_cayley_spinor": {
            "w": [q_to_str(c) for c in w3d],
            "spinor_s3": [q_to_str(c) for c in sp3d],
        },
        "witness_points": witness_rows,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Engine B: Sharaf al-Din al-Tusi's Cubic Maximum & Deficit Factorization
# ---------------------------------------------------------------------------


def sharaf_cubic_maximum_q(a_param: Fraction) -> tuple[Fraction, Fraction]:
    """Return (x_max, M) = (2a/3, 4a^3/27) for f_a(x) = x^2 (a - x), a > 0."""
    require_fraction(a_param, "a_param")
    require_ok(a_param > Fraction(0, 1), "a_param must be strictly positive")
    x_max = (Fraction(2, 1) * a_param) / Fraction(3, 1)
    m_max = (Fraction(4, 1) * a_param * a_param * a_param) / Fraction(27, 1)
    return (x_max, m_max)


def sharaf_cubic_deficit_q(a_param: Fraction, x_val: Fraction) -> dict[str, Fraction]:
    """Evaluate f_a(x), M - f_a(x), and factored deficit ((3x - 2a)^2 (3x + a)) / 27."""
    x_max, m_max = sharaf_cubic_maximum_q(a_param)
    require_fraction(x_val, "x_val")
    f_val = x_val * x_val * (a_param - x_val)
    direct_deficit = m_max - f_val
    factor_sq = (Fraction(3, 1) * x_val - Fraction(2, 1) * a_param) ** 2
    factor_pos = Fraction(3, 1) * x_val + a_param
    factored_deficit = (factor_sq * factor_pos) / Fraction(27, 1)
    return {
        "x_max": x_max,
        "m_max": m_max,
        "f_val": f_val,
        "direct_deficit": direct_deficit,
        "factored_deficit": factored_deficit,
    }


def sharaf_formal_h_quotient_q(a_param: Fraction, x_val: Fraction, h_step: Fraction) -> dict[str, Fraction]:
    """Exact algebraic difference quotient (f_a(x+h) - f_a(x))/h = (2ax - 3x^2) + (a - 3x)h - h^2."""
    require_fraction(a_param, "a_param")
    require_fraction(x_val, "x_val")
    require_fraction(h_step, "h_step")
    require_ok(a_param > Fraction(0, 1), "a_param must be strictly positive")
    require_ok(h_step != Fraction(0, 1), "h_step must be non-zero for difference quotient")
    f_xh = (x_val + h_step) ** 2 * (a_param - (x_val + h_step))
    f_x = x_val * x_val * (a_param - x_val)
    diff_quotient = (f_xh - f_x) / h_step
    formal_derivative = Fraction(2, 1) * a_param * x_val - Fraction(3, 1) * x_val * x_val
    poly_expansion = formal_derivative + (a_param - Fraction(3, 1) * x_val) * h_step - h_step * h_step
    return {
        "diff_quotient": diff_quotient,
        "poly_expansion": poly_expansion,
        "formal_derivative": formal_derivative,
    }


def sharaf_positive_root_count_q(a_param: Fraction, c_param: Fraction) -> dict[str, Any]:
    """Certify positive real root count of x^3 + c = a x^2 (a > 0, c > 0) purely in Q."""
    x_max, m_max = sharaf_cubic_maximum_q(a_param)
    require_fraction(c_param, "c_param")
    require_ok(c_param > Fraction(0, 1), "c_param must be strictly positive")

    def g_poly(x_pt: Fraction) -> Fraction:
        return x_pt * x_pt * x_pt - a_param * x_pt * x_pt + c_param

    g_zero = g_poly(Fraction(0, 1))
    g_xmax = g_poly(x_max)
    g_a = g_poly(a_param)

    if c_param > m_max:
        count = 0
    elif c_param == m_max:
        count = 1
    else:
        count = 2

    return {
        "positive_root_count": count,
        "x_max": x_max,
        "m_max": m_max,
        "g_at_0": g_zero,
        "g_at_xmax": g_xmax,
        "g_at_a": g_a,
    }


def run_engine_b() -> dict[str, Any]:
    """Execute Engine B (Sharaf al-Din al-Tusi cubic maximum & root trichotomy)."""
    a_witness = Fraction(3, 1)
    x_max, m_max = sharaf_cubic_maximum_q(a_witness)

    sample_xs = (
        Fraction(1, 2),
        Fraction(1, 1),
        Fraction(2, 1),
        Fraction(5, 2),
        Fraction(4, 1),
    )
    deficit_checks: list[bool] = [x_max == Fraction(2, 1), m_max == Fraction(4, 1)]
    for x_pt in sample_xs:
        res = sharaf_cubic_deficit_q(a_witness, x_pt)
        non_neg = res["factored_deficit"] >= Fraction(0, 1)
        zero_iff_xmax = (res["factored_deficit"] == Fraction(0, 1)) == (x_pt == x_max)
        deficit_checks.extend(
            (res["direct_deficit"] == res["factored_deficit"], non_neg, zero_iff_xmax)
        )

    hq_at_xmax = sharaf_formal_h_quotient_q(a_witness, x_max, Fraction(1, 7))
    hq_off = sharaf_formal_h_quotient_q(a_witness, Fraction(1, 1), Fraction(1, 5))
    derivative_ok = all(
        (
            hq_at_xmax["diff_quotient"] == hq_at_xmax["poly_expansion"],
            hq_at_xmax["formal_derivative"] == Fraction(0, 1),
            hq_off["diff_quotient"] == hq_off["poly_expansion"],
            hq_off["formal_derivative"] == Fraction(3, 1),
        )
    )

    case_zero = sharaf_positive_root_count_q(a_witness, Fraction(5, 1))
    case_one = sharaf_positive_root_count_q(a_witness, Fraction(4, 1))
    case_two = sharaf_positive_root_count_q(a_witness, Fraction(3, 1))
    trichotomy_ok = all(
        (
            case_zero["positive_root_count"] == 0,
            case_zero["g_at_xmax"] == Fraction(1, 1),
            case_one["positive_root_count"] == 1,
            case_one["g_at_xmax"] == Fraction(0, 1),
            case_two["positive_root_count"] == 2,
            has_strict_sign_change_bracket_q(
                case_two["g_at_0"], case_two["g_at_xmax"], case_two["g_at_a"]
            ),
            case_two["g_at_0"] == Fraction(3, 1),
            case_two["g_at_xmax"] == Fraction(-1, 1),
            case_two["g_at_a"] == Fraction(3, 1),
        )
    )

    deficit_ok = all(deficit_checks)
    passed = all((deficit_ok, derivative_ok, trichotomy_ok))
    return {
        "engine_id": "B",
        "novelty_tier": "N0_classical_algebraic_analysis",
        "witness_a": q_to_str(a_witness),
        "witness_x_max": q_to_str(x_max),
        "witness_m_max": q_to_str(m_max),
        "deficit_identity_verified": deficit_ok,
        "formal_derivative_verified": derivative_ok,
        "trichotomy_verified": trichotomy_ok,
        "trichotomy_cases": {
            "c_gt_m": {"c": "5/1", "positive_roots": case_zero["positive_root_count"]},
            "c_eq_m": {"c": "4/1", "positive_roots": case_one["positive_root_count"]},
            "c_lt_m": {
                "c": "3/1",
                "positive_roots": case_two["positive_root_count"],
                "sign_bracket_0_xmax_a": [
                    q_to_str(case_two["g_at_0"]),
                    q_to_str(case_two["g_at_xmax"]),
                    q_to_str(case_two["g_at_a"]),
                ],
            },
        },
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Engine C: Nasir al-Din al-Tusi's Kitab Shakl al-Qatta' (Menelaus & Sine Law)
# ---------------------------------------------------------------------------


def cross2_q(
    u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]
) -> Fraction:
    """2D Cartesian cross product u_x v_y - u_y v_x."""
    return u[0] * v[1] - u[1] * v[0]


def menelaus_planar_transversal_q(
    pt_a: tuple[Fraction, Fraction],
    pt_b: tuple[Fraction, Fraction],
    pt_c: tuple[Fraction, Fraction],
    lam: Fraction,
    mu: Fraction,
) -> dict[str, Any]:
    """Compute Cartesian transversal intersection F = DE cap CA and Menelaus product."""
    for label, pt in (("pt_a", pt_a), ("pt_b", pt_b), ("pt_c", pt_c)):
        require_fraction(pt[0], f"{label}[0]")
        require_fraction(pt[1], f"{label}[1]")
    require_fraction(lam, "lam")
    require_fraction(mu, "mu")
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    require_ok(lam != zero, "lam must be non-zero")
    require_ok(lam != one, "lam must not equal 1")
    require_ok(mu != zero, "mu must be non-zero")
    require_ok(mu != one, "mu must not equal 1")
    require_ok(lam + mu != one, "transversal DE is parallel to side CA when lam + mu == 1")

    ab = (pt_b[0] - pt_a[0], pt_b[1] - pt_a[1])
    ac = (pt_c[0] - pt_a[0], pt_c[1] - pt_a[1])
    require_ok(cross2_q(ab, ac) != zero, "triangle vertices A, B, C must not be collinear")

    pt_d = ((one - lam) * pt_a[0] + lam * pt_b[0], (one - lam) * pt_a[1] + lam * pt_b[1])
    pt_e = ((one - mu) * pt_b[0] + mu * pt_c[0], (one - mu) * pt_b[1] + mu * pt_c[1])

    ca_vec = (pt_a[0] - pt_c[0], pt_a[1] - pt_c[1])
    de_vec = (pt_e[0] - pt_d[0], pt_e[1] - pt_d[1])
    cd_vec = (pt_d[0] - pt_c[0], pt_d[1] - pt_c[1])
    denom_cross = cross2_q(ca_vec, de_vec)
    nu = cross2_q(cd_vec, de_vec) / denom_cross
    pt_f = (pt_c[0] + nu * ca_vec[0], pt_c[1] + nu * ca_vec[1])

    df_vec = (pt_f[0] - pt_d[0], pt_f[1] - pt_d[1])
    collinear_det = cross2_q(de_vec, df_vec)

    ratio_ad_db = lam / (one - lam)
    ratio_be_ec = mu / (one - mu)
    ratio_cf_fa = nu / (one - nu)
    signed_product = ratio_ad_db * ratio_be_ec * ratio_cf_fa
    unsigned_product = abs(signed_product)

    return {
        "pt_d": pt_d,
        "pt_e": pt_e,
        "pt_f": pt_f,
        "nu": nu,
        "collinear_det": collinear_det,
        "signed_product": signed_product,
        "unsigned_product": unsigned_product,
    }


def dot3_q(
    u: tuple[Fraction, Fraction, Fraction],
    v: tuple[Fraction, Fraction, Fraction],
) -> Fraction:
    """3D Euclidean dot product in Q^3."""
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3_q(
    p1: tuple[Fraction, Fraction, Fraction],
    p2: tuple[Fraction, Fraction, Fraction],
    p3: tuple[Fraction, Fraction, Fraction],
) -> Fraction:
    """3x3 determinant det(p1, p2, p3) in Q."""
    return (
        p1[0] * (p2[1] * p3[2] - p2[2] * p3[1])
        - p1[1] * (p2[0] * p3[2] - p2[2] * p3[0])
        + p1[2] * (p2[0] * p3[1] - p2[1] * p3[0])
    )


def spherical_law_of_sines_q(
    p1: tuple[Fraction, Fraction, Fraction],
    p2: tuple[Fraction, Fraction, Fraction],
    p3: tuple[Fraction, Fraction, Fraction],
) -> dict[str, Fraction]:
    """Compute all 6 arc/angle sines & cosines intrinsically via exact_sqrt_q on S^2(Q)."""
    one = Fraction(1, 1)
    for label, pt in (("p1", p1), ("p2", p2), ("p3", p3)):
        for idx in range(3):
            require_fraction(pt[idx], f"{label}[{idx}]")
        require_ok(dot3_q(pt, pt) == one, f"{label} must have unit norm on S^2(Q)")

    vol = det3_q(p1, p2, p3)
    require_ok(vol > Fraction(0, 1), "spherical triangle (p1, p2, p3) must have positive orientation")

    cos_a = dot3_q(p2, p3)
    cos_b = dot3_q(p3, p1)
    cos_c = dot3_q(p1, p2)

    sin_a = exact_sqrt_q(one - cos_a * cos_a, "sin_a_sq")
    sin_b = exact_sqrt_q(one - cos_b * cos_b, "sin_b_sq")
    sin_c = exact_sqrt_q(one - cos_c * cos_c, "sin_c_sq")

    cos_big_a = (cos_a - cos_b * cos_c) / (sin_b * sin_c)
    cos_big_b = (cos_b - cos_c * cos_a) / (sin_c * sin_a)
    cos_big_c = (cos_c - cos_a * cos_b) / (sin_a * sin_b)

    sin_big_a = exact_sqrt_q(one - cos_big_a * cos_big_a, "sin_A_sq")
    sin_big_b = exact_sqrt_q(one - cos_big_b * cos_big_b, "sin_B_sq")
    sin_big_c = exact_sqrt_q(one - cos_big_c * cos_big_c, "sin_C_sq")

    ratio_a = sin_a / sin_big_a
    ratio_b = sin_b / sin_big_b
    ratio_c = sin_c / sin_big_c
    polar_modulus = (sin_a * sin_b * sin_c) / vol

    return {
        "cos_a": cos_a,
        "cos_b": cos_b,
        "cos_c": cos_c,
        "sin_a": sin_a,
        "sin_b": sin_b,
        "sin_c": sin_c,
        "cos_A": cos_big_a,
        "cos_B": cos_big_b,
        "cos_C": cos_big_c,
        "sin_A": sin_big_a,
        "sin_B": sin_big_b,
        "sin_C": sin_big_c,
        "ratio_a": ratio_a,
        "ratio_b": ratio_b,
        "ratio_c": ratio_c,
        "polar_modulus": polar_modulus,
    }


def run_engine_c() -> dict[str, Any]:
    """Execute Engine C (Nasir al-Din al-Tusi Menelaus & Spherical Law of Sines)."""
    men1 = menelaus_planar_transversal_q(
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(6, 1), Fraction(0, 1)),
        (Fraction(1, 1), Fraction(5, 1)),
        Fraction(2, 5),
        Fraction(3, 4),
    )
    men2 = menelaus_planar_transversal_q(
        (Fraction(-2, 1), Fraction(1, 3)),
        (Fraction(4, 1), Fraction(-1, 2)),
        (Fraction(3, 2), Fraction(7, 2)),
        Fraction(-1, 3),
        Fraction(2, 3),
    )
    menelaus_ok = all(
        (
            men1["collinear_det"] == Fraction(0, 1),
            men1["signed_product"] == Fraction(-1, 1),
            men1["unsigned_product"] == Fraction(1, 1),
            men2["collinear_det"] == Fraction(0, 1),
            men2["signed_product"] == Fraction(-1, 1),
            men2["unsigned_product"] == Fraction(1, 1),
        )
    )

    spherical_specs = (
        (
            "book4_right_triangle_1",
            (Fraction(56, 65), Fraction(0, 1), Fraction(33, 65)),
            (Fraction(0, 1), Fraction(15, 17), Fraction(8, 17)),
            (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)),
            Fraction(1073, 1105),
            True,
        ),
        (
            "book4_right_triangle_2",
            (Fraction(13, 85), Fraction(0, 1), Fraction(84, 85)),
            (Fraction(0, 1), Fraction(9, 41), Fraction(40, 41)),
            (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)),
            Fraction(185, 697),
            True,
        ),
        (
            "book5_oblique_scalene",
            (Fraction(9, 41), Fraction(0, 1), Fraction(40, 41)),
            (Fraction(-104, 185), Fraction(0, 1), Fraction(153, 185)),
            (Fraction(0, 1), Fraction(-13, 85), Fraction(84, 85)),
            Fraction(1, 1),
            False,
        ),
        (
            "book5_oblique_nonunit_ratio",
            (Fraction(9, 41), Fraction(0, 1), Fraction(40, 41)),
            (Fraction(-9, 41), Fraction(0, 1), Fraction(40, 41)),
            (Fraction(0, 1), Fraction(-13, 85), Fraction(84, 85)),
            Fraction(171125, 371501),
            False,
        ),
    )

    spherical_rows: list[dict[str, Any]] = []
    sph_checks: list[bool] = []
    for name, p1, p2, p3, expected_ratio, is_right in spherical_specs:
        res = spherical_law_of_sines_q(p1, p2, p3)
        sph_checks.extend(
            (
                res["ratio_a"] == expected_ratio,
                res["ratio_b"] == expected_ratio,
                res["ratio_c"] == expected_ratio,
                res["polar_modulus"] == expected_ratio,
            )
        )
        if is_right:
            sph_checks.extend((res["cos_C"] == Fraction(0, 1), res["sin_C"] == Fraction(1, 1)))
        else:
            sph_checks.append(
                is_oblique_spherical_cosines_q(res["cos_A"], res["cos_B"], res["cos_C"])
            )
        spherical_rows.append(
            {
                "witness_id": name,
                "is_right_angled": is_right,
                "sin_abc": [q_to_str(res["sin_a"]), q_to_str(res["sin_b"]), q_to_str(res["sin_c"])],
                "sin_ABC": [q_to_str(res["sin_A"]), q_to_str(res["sin_B"]), q_to_str(res["sin_C"])],
                "common_sine_law_ratio": q_to_str(res["ratio_a"]),
            }
        )

    spherical_ok = all(sph_checks)
    passed = all((menelaus_ok, spherical_ok))
    return {
        "engine_id": "C",
        "novelty_tier": "N0_classical_spherical_trigonometry",
        "menelaus_transversal_verified": menelaus_ok,
        "menelaus_signed_product": q_to_str(men1["signed_product"]),
        "menelaus_unsigned_product": q_to_str(men1["unsigned_product"]),
        "spherical_law_of_sines_verified": spherical_ok,
        "spherical_witnesses": spherical_rows,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Engine D: Al-Battani's al-Zij al-Sabi' Sexagesimal Solar Eccentricity
# ---------------------------------------------------------------------------


def sexagesimal_to_q(parts: tuple[int, ...]) -> Fraction:
    """Convert non-negative sexagesimal tuple (d0, d1, ..., dk) to exact Fraction."""
    require_ok(isinstance(parts, tuple), "parts must be tuple")
    require_ok(len(parts) >= 1, "parts must be non-empty")
    head = parts[0]
    require_ok(is_exact_int(head), "leading sexagesimal place must be int")
    require_ok(head >= 0, "leading sexagesimal place must be non-negative")
    total = Fraction(head, 1)
    scale = Fraction(1, 1)
    for digit in parts[1:]:
        require_ok(
            is_valid_sexagesimal_tail_digit(digit),
            "fractional sexagesimal digit must be int in [0, 59]",
        )
        scale = scale / Fraction(60, 1)
        total = total + Fraction(digit, 1) * scale
    return total


def arcsin_poly_bounds_q(x_val: Fraction) -> tuple[Fraction, Fraction]:
    """Return strict rational bounds (lo, hi) on arcsin(x) for 0 < x < 1/2."""
    require_fraction(x_val, "x_val")
    require_ok(
        is_strict_open_bracket_q(Fraction(0, 1), x_val, Fraction(1, 2)),
        "x_val must lie strictly in (0, 1/2)",
    )
    x2 = x_val * x_val
    x3 = x2 * x_val
    x5 = x3 * x2
    lo = x_val + x3 / Fraction(6, 1)
    hi = lo + (Fraction(3, 1) * x5) / (Fraction(40, 1) * (Fraction(1, 1) - x2))
    return (lo, hi)


def run_engine_d() -> dict[str, Any]:
    """Execute Engine D (Al-Battani sexagesimal solar eccentricity & modern comparison)."""
    r_base = Fraction(60, 1)

    qmax_deg = sexagesimal_to_q((1, 59, 10))
    battani_qmax_over_60 = qmax_deg / r_base

    center_offset_parts = sexagesimal_to_q((2, 4, 45))
    battani_sin_qmax = center_offset_parts / r_base
    half_chord_30_deg = sexagesimal_to_q((1, 2, 22, 30))

    rad_lo, rad_hi = arcsin_poly_bounds_q(battani_sin_qmax)
    pi_lo = Fraction(333, 106)
    pi_hi = Fraction(355, 113)
    deg_lo = (Fraction(180, 1) / pi_hi) * rad_lo
    deg_hi = (Fraction(180, 1) / pi_lo) * rad_hi
    one_arcsec = Fraction(1, 3600)

    arc_link_ok = all(
        (
            is_strict_open_bracket_q(qmax_deg - one_arcsec, deg_lo, qmax_deg),
            is_strict_open_bracket_q(deg_lo, deg_hi, qmax_deg),
        )
    )

    ptolemy_ecc = sexagesimal_to_q((2, 30)) / r_base
    modern_two_e = Fraction(167, 5000)

    err_ptolemy = abs(ptolemy_ecc - modern_two_e)
    err_battani_qmax = abs(battani_qmax_over_60 - modern_two_e)
    err_battani_ecc = abs(battani_sin_qmax - modern_two_e)

    battani_obliquity = sexagesimal_to_q((23, 35))
    ptolemy_obliquity = sexagesimal_to_q((23, 51, 20))

    exact_ratios_ok = all(
        (
            qmax_deg == Fraction(143, 72),
            battani_qmax_over_60 == Fraction(143, 4320),
            center_offset_parts == Fraction(499, 240),
            battani_sin_qmax == Fraction(499, 14400),
            Fraction(1, 2) * center_offset_parts == half_chord_30_deg,
            half_chord_30_deg == Fraction(499, 480),
            ptolemy_ecc == Fraction(1, 24),
            battani_obliquity == Fraction(283, 12),
            ptolemy_obliquity == Fraction(2147, 90),
            err_ptolemy == Fraction(31, 3750),
            err_battani_qmax == Fraction(161, 540000),
            err_battani_ecc == Fraction(451, 360000),
        )
    )
    improvement_ok = all((err_battani_qmax < err_ptolemy, err_battani_ecc < err_ptolemy))

    passed = all((exact_ratios_ok, arc_link_ok, improvement_ok))
    return {
        "engine_id": "D",
        "novelty_tier": "N0_classical_sexagesimal_astronomy",
        "qmax_deg": q_to_str(qmax_deg),
        "battani_qmax_over_60": q_to_str(battani_qmax_over_60),
        "center_offset_parts_r60": q_to_str(center_offset_parts),
        "battani_eccentricity_r60": q_to_str(battani_sin_qmax),
        "half_chord_30deg_parts": q_to_str(half_chord_30_deg),
        "arcsin_deg_lower": q_to_str(deg_lo),
        "arcsin_deg_upper": q_to_str(deg_hi),
        "ptolemy_eccentricity_r60": q_to_str(ptolemy_ecc),
        "modern_two_e_ref": q_to_str(modern_two_e),
        "abs_err_ptolemy": q_to_str(err_ptolemy),
        "abs_err_battani_qmax": q_to_str(err_battani_qmax),
        "abs_err_battani_eccentricity": q_to_str(err_battani_ecc),
        "battani_obliquity_deg": q_to_str(battani_obliquity),
        "ptolemy_obliquity_deg": q_to_str(ptolemy_obliquity),
        "exact_ratios_verified": exact_ratios_ok,
        "arcsin_bracket_within_one_arcsec": arc_link_ok,
        "strict_improvement_over_ptolemy": improvement_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Certificate Assembly & Fail-Closed Validation
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    """Fail-closed validator checking mathematical invariants & SHA-256 bindings."""
    require_ok(isinstance(cert, dict), "certificate root must be dict")
    require_ok(cert.get("track_id") == TRACK_ID, "track_id mismatch")
    require_ok(cert.get("schema_version") == SCHEMA_VERSION, "schema_version mismatch")
    require_ok(cert.get("arithmetic_domain") == "exact_rational_Q_stdlib_only", "arithmetic_domain mismatch")

    prov = cert.get("provenance")
    require_ok(isinstance(prov, dict), "provenance must be dict")
    require_ok(prov.get("corpus_namespace") == CORPUS_NAMESPACE, "corpus_namespace mismatch")
    require_ok(prov.get("prereg_rel_path") == PREREG_REL_PATH, "prereg_rel_path mismatch")
    require_ok(prov.get("prereg_sha256") == PREREG_PINNED_SHA256, "prereg_sha256 mismatch")
    require_ok(prov.get("primary_sources") == list(PRIMARY_SOURCE_SPECS), "primary_sources manifest mismatch")
    require_ok(
        prov.get("primary_excerpt_slices") == list(PRIMARY_SLICE_SPECS),
        "primary_excerpt_slices manifest mismatch",
    )

    engines = cert.get("engines")
    require_ok(isinstance(engines, dict), "engines must be dict")

    # Validate Engine A invariants
    eng_a = engines.get("engine_a")
    require_ok(isinstance(eng_a, dict), "engine_a must be dict")
    require_ok(eng_a.get("passed") is True, "engine_a passed must be True")
    require_ok(eng_a.get("roundtrip_bijection_verified") is True, "engine_a roundtrip flag must be True")
    require_ok(eng_a.get("circle_preservation_verified") is True, "engine_a circle flag must be True")
    require_ok(eng_a.get("conformal_metric_verified") is True, "engine_a conformal flag must be True")
    require_ok(eng_a.get("cayley_s3_isomorphism_verified") is True, "engine_a cayley flag must be True")
    w_rows = eng_a.get("witness_points")
    require_ok(isinstance(w_rows, list), "engine_a witness_points must be list")
    require_ok(len(w_rows) == 5, "engine_a must contain 5 witness points")
    for row in w_rows:
        u_q = str_to_q(row["uv"][0], "uv[0]")
        v_q = str_to_q(row["uv"][1], "uv[1]")
        x_q = str_to_q(row["xyz"][0], "xyz[0]")
        y_q = str_to_q(row["xyz"][1], "xyz[1]")
        z_q = str_to_q(row["xyz"][2], "xyz[2]")
        cf_q = str_to_q(row["conformal_factor"], "conformal_factor")
        sp_q = tuple(str_to_q(s, "cayley_spinor_s3") for s in row["cayley_spinor_s3"])
        require_ok(x_q * x_q + y_q * y_q + z_q * z_q == Fraction(1, 1), "engine_a xyz off S^2")
        require_ok((x_q / (Fraction(1, 1) - z_q), y_q / (Fraction(1, 1) - z_q)) == (u_q, v_q), "engine_a forward mismatch")
        require_ok(cf_q == Fraction(4, 1) / ((Fraction(1, 1) + u_q * u_q + v_q * v_q) ** 2), "engine_a conformal mismatch")
        require_ok(sp_q == (-z_q, x_q, y_q, Fraction(0, 1)), "engine_a equatorial spinor mismatch")

    # Validate Engine B invariants
    eng_b = engines.get("engine_b")
    require_ok(isinstance(eng_b, dict), "engine_b must be dict")
    require_ok(eng_b.get("passed") is True, "engine_b passed must be True")
    require_ok(eng_b.get("deficit_identity_verified") is True, "engine_b deficit flag must be True")
    require_ok(eng_b.get("formal_derivative_verified") is True, "engine_b derivative flag must be True")
    require_ok(eng_b.get("trichotomy_verified") is True, "engine_b trichotomy flag must be True")
    a_b = str_to_q(eng_b.get("witness_a"), "witness_a")
    xm_b = str_to_q(eng_b.get("witness_x_max"), "witness_x_max")
    mm_b = str_to_q(eng_b.get("witness_m_max"), "witness_m_max")
    require_ok(xm_b == (Fraction(2, 1) * a_b) / Fraction(3, 1), "engine_b x_max formula mismatch")
    require_ok(mm_b == (Fraction(4, 1) * a_b ** 3) / Fraction(27, 1), "engine_b m_max formula mismatch")
    tri = eng_b.get("trichotomy_cases")
    require_ok(isinstance(tri, dict), "engine_b trichotomy_cases must be dict")
    require_ok(tri["c_gt_m"]["positive_roots"] == 0, "engine_b c_gt_m count must be 0")
    require_ok(tri["c_eq_m"]["positive_roots"] == 1, "engine_b c_eq_m count must be 1")
    require_ok(tri["c_lt_m"]["positive_roots"] == 2, "engine_b c_lt_m count must be 2")

    # Validate Engine C invariants
    eng_c = engines.get("engine_c")
    require_ok(isinstance(eng_c, dict), "engine_c must be dict")
    require_ok(eng_c.get("passed") is True, "engine_c passed must be True")
    require_ok(eng_c.get("menelaus_transversal_verified") is True, "engine_c menelaus flag must be True")
    require_ok(eng_c.get("spherical_law_of_sines_verified") is True, "engine_c spherical flag must be True")
    require_ok(str_to_q(eng_c.get("menelaus_signed_product"), "signed_product") == Fraction(-1, 1), "menelaus signed != -1")
    require_ok(str_to_q(eng_c.get("menelaus_unsigned_product"), "unsigned_product") == Fraction(1, 1), "menelaus unsigned != 1")
    sph_rows = eng_c.get("spherical_witnesses")
    require_ok(isinstance(sph_rows, list), "spherical_witnesses must be list")
    require_ok(len(sph_rows) == 4, "engine_c must contain 4 spherical witnesses")
    for srow in sph_rows:
        s_abc = [str_to_q(v, "sin_abc") for v in srow["sin_abc"]]
        s_big = [str_to_q(v, "sin_ABC") for v in srow["sin_ABC"]]
        common_r = str_to_q(srow["common_sine_law_ratio"], "common_sine_law_ratio")
        for idx in range(3):
            require_ok(s_abc[idx] / s_big[idx] == common_r, "spherical sine law ratio mismatch")

    # Validate Engine D invariants
    eng_d = engines.get("engine_d")
    require_ok(isinstance(eng_d, dict), "engine_d must be dict")
    require_ok(eng_d.get("passed") is True, "engine_d passed must be True")
    require_ok(eng_d.get("exact_ratios_verified") is True, "engine_d exact_ratios flag must be True")
    require_ok(eng_d.get("arcsin_bracket_within_one_arcsec") is True, "engine_d arcsin flag must be True")
    require_ok(eng_d.get("strict_improvement_over_ptolemy") is True, "engine_d improvement flag must be True")
    require_ok(str_to_q(eng_d.get("battani_qmax_over_60"), "qmax_over_60") == Fraction(143, 4320), "143/4320 mismatch")
    require_ok(str_to_q(eng_d.get("battani_eccentricity_r60"), "ecc_r60") == Fraction(499, 14400), "499/14400 mismatch")
    require_ok(str_to_q(eng_d.get("half_chord_30deg_parts"), "half_chord") == Fraction(499, 480), "499/480 mismatch")
    require_ok(str_to_q(eng_d.get("ptolemy_eccentricity_r60"), "ptolemy_ecc") == Fraction(1, 24), "1/24 mismatch")
    err_pt = str_to_q(eng_d.get("abs_err_ptolemy"), "abs_err_ptolemy")
    err_bq = str_to_q(eng_d.get("abs_err_battani_qmax"), "abs_err_battani_qmax")
    err_be = str_to_q(eng_d.get("abs_err_battani_eccentricity"), "abs_err_battani_eccentricity")
    require_ok(err_bq < err_pt, "battani qmax error not strictly below ptolemy")
    require_ok(err_be < err_pt, "battani eccentricity error not strictly below ptolemy")

    require_ok(cert.get("overall_passed") is True, "overall_passed must be True")

    payload_sha = cert.get("payload_sha256")
    cert_sha = cert.get("certificate_sha256")
    require_ok(is_sha256_hex(payload_sha), "payload_sha256 must be 64-hex")
    require_ok(is_sha256_hex(cert_sha), "certificate_sha256 must be 64-hex")

    unsigned_core = {
        k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")
    }
    expected_payload_sha = sha256_bytes(canonical_json_bytes(unsigned_core))
    require_ok(payload_sha == expected_payload_sha, "payload_sha256 digest mismatch")

    with_payload = dict(unsigned_core)
    with_payload["payload_sha256"] = payload_sha
    expected_cert_sha = sha256_bytes(canonical_json_bytes(with_payload))
    require_ok(cert_sha == expected_cert_sha, "certificate_sha256 digest mismatch")


def build_s140_certificate(corpus_root: Path | None = None) -> dict[str, Any]:
    """Run all 4 primary heritage engines and seal canonical certificate."""
    provenance = build_provenance_manifest(corpus_root=corpus_root)
    eng_a = run_engine_a()
    eng_b = run_engine_b()
    eng_c = run_engine_c()
    eng_d = run_engine_d()

    overall_passed = all_four_engines_certified(
        eng_a["passed"],
        eng_b["passed"],
        eng_c["passed"],
        eng_d["passed"],
    )
    core: dict[str, Any] = {
        "track_id": TRACK_ID,
        "schema_version": SCHEMA_VERSION,
        "arithmetic_domain": "exact_rational_Q_stdlib_only",
        "provenance": provenance,
        "engines": {
            "engine_a": eng_a,
            "engine_b": eng_b,
            "engine_c": eng_c,
            "engine_d": eng_d,
        },
        "overall_passed": overall_passed,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(core))
    sealed = dict(core)
    sealed["payload_sha256"] = payload_sha
    sealed["certificate_sha256"] = sha256_bytes(canonical_json_bytes(sealed))
    validate_certificate_payload(sealed)
    return sealed


def format_canonical_certificate_json(cert: dict[str, Any]) -> str:
    """Format validated certificate deterministically with 2-space indent + trailing newline."""
    validate_certificate_payload(cert)
    return json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def check_certificate_file(cert_path: Path) -> dict[str, Any]:
    """Read on-disk certificate, validate invariants, and verify exact match to live oracle."""
    require_ok(cert_path.is_file(), f"certificate file not found: {cert_path.name}")
    raw_text = cert_path.read_text(encoding="utf-8")
    loaded = json.loads(raw_text)
    validate_certificate_payload(loaded)
    recomputed = build_s140_certificate()
    require_ok(loaded == recomputed, "on-disk certificate diverges from live pure-Q oracle")
    require_ok(
        raw_text == format_canonical_certificate_json(recomputed),
        "on-disk certificate formatting is not canonical",
    )
    return loaded


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint supporting --write, --check, and --json."""
    parser = argparse.ArgumentParser(
        description="Verify four classical Arabic mathematical/astronomical engines in pure Q."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Compute and write canonical certificate JSON.")
    mode.add_argument("--check", action="store_true", help="Validate existing certificate JSON against oracle.")
    mode.add_argument("--json", action="store_true", help="Print canonical certificate JSON to stdout.")
    parser.add_argument(
        "--cert-path",
        type=Path,
        default=DEFAULT_CERT_PATH,
        help="Path to certificate JSON file.",
    )
    args = parser.parse_args(argv)

    if args.write:
        cert = build_s140_certificate()
        args.cert_path.write_text(format_canonical_certificate_json(cert), encoding="utf-8")
        print(f"WROTE {args.cert_path.name} certificate_sha256={cert['certificate_sha256']}")
        return 0
    if args.check:
        cert = check_certificate_file(args.cert_path)
        print(f"PASS {args.cert_path.name} certificate_sha256={cert['certificate_sha256']}")
        return 0
    cert = build_s140_certificate()
    sys.stdout.write(format_canonical_certificate_json(cert))
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
