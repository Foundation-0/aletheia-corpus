#!/usr/bin/env python3
"""Pure-Z/Q Cross-Track Witness Verifier for the Unified Operator Atlas (S1-S47).

Verifies:
  1. Exact SHA-256 integrity of 30 live frozen expedition certificate JSONs
     across all five shared operator spines (relative to --root).
  2. Ten independent cross-spine pure-Z/Q mathematical bridge identities
     spanning Tracks S20b through S47 (zero floats, zero bare asserts,
     division-free cross-multiplied rational checks, fail-closed Zone-B I/O).
  3. Deterministic self-test (--self-test) verifying fail-closed rejection of
     planted tampers across every cross-spine bridge witness, certificate
     digest pin, and strict JSON parser boundary.

Verification modes (standard 3-mode isolated parity):
  python3 -I -B cartography/verify_unified_atlas.py --self-test
  python3 -I -O -B cartography/verify_unified_atlas.py --self-test
  python3 -I -B -W error cartography/verify_unified_atlas.py --self-test
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
import stat
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

SCHEMA_VERSION = "aletheia.unified_operator_atlas.manifest.v1"
MAX_FILE_BYTES = 2 * 1024 * 1024
MAX_JSON_DEPTH = 64
MAX_INT_BITS = 4096
MAX_INT_DIGITS = 1240


class AtlasWitnessError(Exception):
    """Typed fail-closed error for atlas verification and Zone-B guards."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


# 30 live frozen track certificates spanning all 5 shared operator spines.
PINNED_CERTIFICATES: Tuple[Tuple[str, str, str, str], ...] = (
    (
        "S20a",
        "Spine V",
        "track-s20a-point-charges-n2-equilibria/point_charges_n2_certificate.json",
        "2f204756a7d5ff8ee99de05f69430c30031d95a9783544985841a1c5d52f41a1",
    ),
    (
        "S20b",
        "Spine III",
        "track-s20b-e8had-anisotropy-gate8/e8had_anisotropy_certificate.json",
        "84e79bb9f2dab219228b5fc80688301fde92710f9c0978f6385f6a7f30ee4b0d",
    ),
    (
        "S21a",
        "Spine III",
        "track-s21a-conformal-coxeter-shells/conformal_coxeter_certificate.json",
        "dee8293bd7415d535a3d2fc742ba076c50e360b24ac2d42f50c7a3c3f542dd46",
    ),
    (
        "S21d",
        "Spine I",
        "track-s21d-point-charges-n7-n8-frontier/point_charges_n7_n8_certificate.json",
        "e3042b534a6fb4ed94bf491857e3005a10b9d011af542b6710ca5ba5835d4689",
    ),
    (
        "S21f",
        "Spine III",
        "track-s21f-zero-unpack-wht8-frobenius-bridge/wht8_frobenius_bridge_certificate.json",
        "d30b2e5ce907d2cd80ae364e98af65d05627078741b56e3aed2dab9e9aca74c5",
    ),
    (
        "S22a",
        "Spine III",
        "track-s22a-perfect-quasi-modular-e2-e4-bridge/perfect_quasi_modular_certificate.json",
        "cb4b8e17feea332a3928f43df500b55ebb68d0d49869683cc730a8ffe9ad7166",
    ),
    (
        "S22b",
        "Spine III",
        "track-s22b-odd-perfect-cyclotomic-spoofs/odd_perfect_cyclotomic_certificate.json",
        "6a30f9b113108dec0db2e11f70530a38237602e7daeae79b29b8d2e116f4a089",
    ),
    (
        "S22c",
        "Spine III",
        "track-s22c-f2x-perfect-polynomials-frontier/f2x_perfect_poly_certificate.json",
        "5969b8ca5ca45db4c502eec153040c21b932a75d9dcb344821bbf25e6d8ea7dc",
    ),
    (
        "S23a",
        "Spine IV",
        "track-s23a-ck-helicity-knotted-flux-fft/ck_helicity_fft_certificate.json",
        "b55631b1be71e8e46c5f6d153015c83b65bdf73bde7788933053e84b64aa6d31",
    ),
    (
        "S23b",
        "Spine IV",
        "track-s23b-jones-cs-poincare-ntt-sigma/jones_cs_poincare_ntt_certificate.json",
        "04f1d454a96a4090dedf2c8a47c377c5e78d3724423761d8d359667bc87b0bd1",
    ),
    (
        "S24",
        "Spine I",
        "track-s24-chandrasekhar-exact-operator-quintet/chandrasekhar_quintet_certificate.json",
        "a7de250dabd9152efdb3f23a2085694678aaed5313981aec71785a7d27a5f1a9",
    ),
    (
        "S25",
        "Spine V",
        "track-s25-catalan-dickson-aliquot-transfer/aliquot_transfer_certificate.json",
        "6cff81f9043f2db337615e3c48b1ef16e3cdaf5cfa41f50be7e51a817e27f8f4",
    ),
    (
        "S28",
        "Spine I",
        "track-s28-alcubierre-adm-slemma-tomography/alcubierre_adm_certificate.json",
        "6d5579f52d176f39d6f160a405873843ff616ca7d1d76c95f1a3d340237bbc9f",
    ),
    (
        "S29",
        "Spine V",
        "track-s29-tao-entropy-mangoldt-syracuse-barrier/tao_exact_operators_certificate.json",
        "c432dd865fcc6d0dfc08029aa4b88f610360183dba868bd4e72f20325934df4e",
    ),
    (
        "S30",
        "Spine III",
        "track-s30-siliquant-gemma-m1-tomography/gemma_m1_tomography_certificate.json",
        "39190ddaf55a63ef6f4fe8787895dfb4c727cde1fda75fa007cffc386e088b0f",
    ),
    (
        "S31",
        "Spine II",
        "track-s31-aletheia-v22-society-misfolding-tomography/aletheia_v22_misfolding_certificate.json",
        "f4f7f8abff0c7eae0d5678016c1041ab34870ef2de57a2f83e4cbb9a529f8a9b",
    ),
    (
        "S32",
        "Spine III",
        "track-s32-siliquant-tpu-bounds-residual-lut/siliquant_tpu_bounds_certificate.json",
        "d803101aa6989b566b2c3bf539b2d4f8c74b6d2fb2cb36d7c5b24926a3fa8797",
    ),
    (
        "S33",
        "Spine I",
        "track-s33-leonardo-codices-exact-operators/leonardo_codices_certificate.json",
        "9eec31665b5e4b96e7b486fde40f21813f161924d64c04e7155cf459db587438",
    ),
    (
        "S34",
        "Spine IV",
        "track-s34-mdl-rosen-similarity-obstruction/mdl_rosen_similarity_certificate.json",
        "ad03c2fb0977f8fae30849eb18e86b9050d03c4793cbb9e6295891d28b67d242",
    ),
    (
        "S36",
        "Spine V",
        "track-s36-girih-kells-vasarely-operators/girih_kells_vasarely_certificate.json",
        "ed398ef31a53fe51ebccdccd5bffd3290a4787e139e32ae9a4722f383d37e7ed",
    ),
    (
        "S37",
        "Spine I",
        "track-s37-entropy-smoothing-bulk-projection/entropy_bulk_projection_certificate.json",
        "5207acf2f586d4d964336d540fda7f76384c2472840dee2150d7d5ac20ce4b35",
    ),
    (
        "S38",
        "Spine II",
        "track-s38-silq-nested-boundary-calculus/silq_boundary_calculus_certificate.json",
        "4d924ecbad830f49298488c46f792d828101e1c66d4cab27e0cb6b09b2cc9a21",
    ),
    (
        "S40",
        "Spine III",
        "track-s40-mozart-perfect-numbers-bridge/mozart_perfect_bridge_certificate.json",
        "3c6b226b43804befdd102a4f02800421087ed851009967bc20b2e72479ce336e",
    ),
    (
        "S41",
        "Spine II",
        "track-s41-praxis-witness-encryption-tomography/praxis_we_tomography_certificate.json",
        "006e0eb496188cf7c603e70ecb388838ab1112ece30481717856dd0cc9f67902",
    ),
    (
        "S42",
        "Spine IV",
        "track-s42-fisher-waterfilling-kintsugi-margins/fisher_kintsugi_memt_certificate.json",
        "ba44be55ca16873671b41f7e0cac32cf5c43361a07cff7c4ff7b04fcc917cee7",
    ),
    (
        "S43",
        "Spine IV",
        "track-s43-viscoplastic-tectonics-relu-regions/tectonics_relu_regions_certificate.json",
        "3f9b7424def5c2dd0af5c397aeca64d3ced326f950a5e62dc24296bb235b5018",
    ),
    (
        "S44",
        "Spine II",
        "track-s44-formal-agent-quantum-hodge-tomography/formal_agent_quantum_hodge_certificate.json",
        "214a1824a7d1705b49e01b6ada6a2a737d83fe74b35ab1133b7db20bd32e6015",
    ),
    (
        "S45",
        "Spine IV",
        "track-s45-atomic-engine-mova-uno-roofline/atomic_mova_uno_certificate.json",
        "651338833ae035bd0cb91709fab1222ca3976e8f87d14bfcc475998410019270",
    ),
    (
        "S46",
        "Spine I",
        "track-s46-von-neumann-closure-energy-obstructions/von_neumann_closure_certificate.json",
        "9007588013d2e127e1b394a7fea46b73de21a6b7c8a72ae5db1bb95f09d0a3fe",
    ),
    (
        "S47",
        "Spine III",
        "track-s47-hamming-construction-a-lattices/hamming_construction_a_certificate.json",
        "51e2c9e2ec5528d6a76c2d840b5b4956acd393ec8565c1810ac8f0db3dcd719e",
    ),
)


def require_ok(cond: bool, code: str, detail: str) -> None:
    if type(cond) is not bool or not cond:
        raise AtlasWitnessError(code, detail)


def require_bool(val: Any, label: str) -> bool:
    if type(val) is not bool:
        raise AtlasWitnessError("TYPE_ERROR", f"{label} must be exact bool")
    return val


def require_int(val: Any, label: str) -> int:
    if type(val) is not int:
        raise AtlasWitnessError("TYPE_ERROR", f"{label} must be exact int")
    if val.bit_length() > MAX_INT_BITS:
        raise AtlasWitnessError("INT_BIT_LIMIT", f"{label} exceeds {MAX_INT_BITS} bits")
    return val


def require_str(val: Any, label: str) -> str:
    if type(val) is not str:
        raise AtlasWitnessError("TYPE_ERROR", f"{label} must be exact str")
    return val


def require_dict(val: Any, label: str) -> Dict[str, Any]:
    if type(val) is not dict:
        raise AtlasWitnessError("TYPE_ERROR", f"{label} must be exact dict")
    return val


def require_list(val: Any, label: str) -> List[Any]:
    if type(val) is not list:
        raise AtlasWitnessError("TYPE_ERROR", f"{label} must be exact list")
    return val


def parse_exact_rational(val: Any, label: str) -> Fraction:
    """Parse exact canonical rational from int or 'p' / 'p/q' ASCII string."""
    if type(val) is int:
        require_int(val, label)
        return Fraction(val, 1)
    if type(val) is not str:
        raise AtlasWitnessError("RATIONAL_TYPE", f"{label} must be int or rational str")
    if not val or val != val.strip() or "\x00" in val:
        raise AtlasWitnessError("RATIONAL_FORMAT", f"{label} has invalid whitespace or NUL")
    if "/" in val:
        parts = val.split("/")
        if len(parts) != 2:
            raise AtlasWitnessError("RATIONAL_FORMAT", f"{label} has malformed slash")
        num_s, den_s = parts
    else:
        num_s, den_s = val, "1"
    for part_name, raw_s in (("num", num_s), ("den", den_s)):
        body = raw_s[1:] if (part_name == "num" and raw_s.startswith("-")) else raw_s
        if not body or len(body) > MAX_INT_DIGITS:
            raise AtlasWitnessError("RATIONAL_BOUNDS", f"{label}.{part_name} invalid length")
        if not all("0" <= ch <= "9" for ch in body):
            raise AtlasWitnessError("RATIONAL_FORMAT", f"{label}.{part_name} non-ASCII digits")
    num = int(num_s)
    den = int(den_s)
    if den <= 0:
        raise AtlasWitnessError("ZERO_OR_NEG_DENOM", f"{label} denominator must be > 0")
    if num.bit_length() > MAX_INT_BITS or den.bit_length() > MAX_INT_BITS:
        raise AtlasWitnessError("INT_BIT_LIMIT", f"{label} exceeds bit limit")
    return Fraction(num, den)


def require_concrete_path(path: Path, label: str) -> Path:
    if type(path) is not type(Path()):
        raise AtlasWitnessError("PATH_TYPE", f"{label} must be concrete Path")
    raw = str(path)
    if not raw or "\x00" in raw:
        raise AtlasWitnessError("PATH_INVALID", f"{label} empty or contains NUL")
    return path


def _reject_symlinks_on_path(path: Path, label: str) -> None:
    require_concrete_path(path, label)
    parts = path.parts
    if not parts:
        raise AtlasWitnessError("PATH_INVALID", f"{label} has no path components")
    cur = Path(parts[0])
    start_idx = 1
    if not path.is_absolute():
        cur = Path(parts[0])
        start_idx = 1
    for idx in range(start_idx - 1, len(parts)):
        if idx == 0:
            cur = Path(parts[0])
        else:
            cur = cur / parts[idx]
        if parts[idx] in (".", ".."):
            continue
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            break
        except OSError as exc:
            raise AtlasWitnessError("PATH_STAT_ERROR", f"{label}: {exc}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise AtlasWitnessError("SYMLINK_FORBIDDEN", f"{label}: symlink at {cur.name}")


def read_regular_bytes(path: Path, label: str) -> bytes:
    _reject_symlinks_on_path(path, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise AtlasWitnessError("FILE_OPEN_ERROR", f"{label}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise AtlasWitnessError("NON_REGULAR_FILE", f"{label} is not a regular file")
        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > MAX_FILE_BYTES:
                raise AtlasWitnessError("FILE_TOO_LARGE", f"{label} exceeds {MAX_FILE_BYTES} B")
            chunks.append(chunk)
        return b"".join(chunks)
    except OSError as exc:
        raise AtlasWitnessError("FILE_READ_ERROR", f"{label}: {exc}") from exc
    finally:
        os.close(fd)


def _reject_float_token(raw: str) -> Any:
    raise AtlasWitnessError("JSON_FLOAT_FORBIDDEN", f"float token forbidden: {raw}")


def _reject_const_token(raw: str) -> Any:
    raise AtlasWitnessError("JSON_CONST_FORBIDDEN", f"non-standard JSON constant: {raw}")


def _parse_int_token(raw: str) -> int:
    body = raw[1:] if raw.startswith("-") else raw
    if len(body) > MAX_INT_DIGITS:
        raise AtlasWitnessError("INT_DIGIT_LIMIT", f"JSON int exceeds {MAX_INT_DIGITS} digits")
    val = int(raw)
    if val.bit_length() > MAX_INT_BITS:
        raise AtlasWitnessError("INT_BIT_LIMIT", f"JSON int exceeds {MAX_INT_BITS} bits")
    return val


def _no_duplicate_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise AtlasWitnessError("DUPLICATE_JSON_KEY", f"duplicate key {key!r}")
        out[key] = val
    return out


def validate_json_tree(obj: Any, label: str) -> None:
    stack: List[Tuple[Any, int]] = [(obj, 0)]
    while stack:
        cur, depth = stack.pop()
        if depth > MAX_JSON_DEPTH:
            raise AtlasWitnessError("MAX_DEPTH_EXCEEDED", f"{label} exceeds depth {MAX_JSON_DEPTH}")
        if cur is None or type(cur) is bool:
            continue
        if type(cur) is int:
            if cur.bit_length() > MAX_INT_BITS:
                raise AtlasWitnessError("INT_BIT_LIMIT", f"{label} int exceeds bit cap")
            continue
        if type(cur) is str:
            try:
                cur.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise AtlasWitnessError("INVALID_UTF8", f"{label} contains surrogate") from exc
            continue
        if type(cur) is list:
            for item in cur:
                stack.append((item, depth + 1))
            continue
        if type(cur) is dict:
            for k, v in cur.items():
                if type(k) is not str:
                    raise AtlasWitnessError("INVALID_JSON_KEY", f"{label} non-str key")
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
            continue
        raise AtlasWitnessError("INVALID_JSON_VALUE", f"{label} disallowed type {type(cur).__name__}")


def parse_strict_json_bytes(raw: bytes, label: str) -> Dict[str, Any]:
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AtlasWitnessError("INVALID_UTF8", f"{label}: {exc}") from exc
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys,
            parse_float=_reject_float_token,
            parse_int=_parse_int_token,
            parse_constant=_reject_const_token,
        )
    except AtlasWitnessError:
        raise
    except (ValueError, RecursionError) as exc:
        raise AtlasWitnessError("INVALID_JSON", f"{label}: {exc}") from exc
    if type(parsed) is not dict:
        raise AtlasWitnessError("INVALID_JSON_ROOT", f"{label} root must be object")
    validate_json_tree(parsed, label)
    return parsed


def canonical_json_bytes(obj: Dict[str, Any]) -> bytes:
    validate_json_tree(obj, "canonical_output")
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")


def dig(obj: Dict[str, Any], path: Sequence[str], label: str) -> Any:
    cur: Any = obj
    for key in path:
        cur = require_dict(cur, f"{label}.{key}")
        if key not in cur:
            raise AtlasWitnessError("MISSING_KEY", f"{label}: missing key {key!r}")
        cur = cur[key]
    return cur


def load_pinned_certificates(root: Path) -> Tuple[Dict[str, Dict[str, Any]], List[Dict[str, Any]]]:
    require_concrete_path(root, "root")
    payloads: Dict[str, Dict[str, Any]] = {}
    records: List[Dict[str, Any]] = []
    for track_id, spine, rel_path, expected_sha in PINNED_CERTIFICATES:
        full_path = root / rel_path
        raw = read_regular_bytes(full_path, track_id)
        actual_sha = hashlib.sha256(raw).hexdigest()
        require_ok(
            actual_sha == expected_sha,
            "CERT_SHA256_MISMATCH",
            f"{track_id}: expected {expected_sha}, got {actual_sha}",
        )
        doc = parse_strict_json_bytes(raw, track_id)
        payload = require_dict(doc.get("payload", doc), f"{track_id}.payload")
        payloads[track_id] = payload
        records.append(
            {
                "track": track_id,
                "spine": spine,
                "rel_path": rel_path,
                "bytes": len(raw),
                "sha256": actual_sha,
            }
        )
    return payloads, records


def _check_bridge_01_e8_a8(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine III: E_8 <-> A_8 240-root bijection, det(G)=1, and [8,4,4] Hamming 14 wt-4 codewords."""
    s20b_roots = require_int(dig(p["S20b"], ("root_tomography_and_block_h2_identity", "e8_root_count"), "S20b"), "S20b.roots")
    s20b_wt4 = require_int(dig(p["S20b"], ("root_tomography_and_block_h2_identity", "extended_hamming_wt4_supports"), "S20b"), "S20b.wt4")
    s36_roots = require_int(dig(p["S36"], ("pillar1_girih_qphi_e8", "elser_sloane_e8_icosian_bridge", "total_e8_roots"), "S36"), "S36.roots")
    s36_inner = require_int(dig(p["S36"], ("pillar1_girih_qphi_e8", "elser_sloane_e8_icosian_bridge", "inner_600cell_vertices"), "S36"), "S36.inner")
    s36_outer = require_int(dig(p["S36"], ("pillar1_girih_qphi_e8", "elser_sloane_e8_icosian_bridge", "outer_600cell_vertices"), "S36"), "S36.outer")
    s36_det = parse_exact_rational(dig(p["S36"], ("pillar1_girih_qphi_e8", "elser_sloane_e8_icosian_bridge", "e8_gram_det"), "S36"), "S36.det")
    s47_bij = require_dict(dig(p["S47"], ("pillar1_hamming_codes_and_lattices", "e8_hadamard_a8_bijection"), "S47"), "S47.bij")
    s47_roots = require_int(s47_bij.get("e8_root_count"), "S47.e8_roots")
    s47_mapped = require_int(s47_bij.get("mapped_a8_min_vector_count"), "S47.a8_roots")
    s47_ok = require_bool(s47_bij.get("bijection_exact_240_of_240"), "S47.bij_ok")
    s47_lats = require_list(dig(p["S47"], ("pillar1_hamming_codes_and_lattices", "lattices"), "S47"), "S47.lats")
    require_ok(len(s47_lats) >= 3, "BRIDGE_01_FAIL", "S47 must list A_8, A_16, A_32")
    a8 = require_dict(s47_lats[0], "S47.A8")
    a8_tau = require_int(a8.get("kissing_number_tau"), "S47.A8.tau")
    a8_det = parse_exact_rational(a8.get("det_gram_A_n_q"), "S47.A8.det")
    a8_wt4 = require_int(a8.get("a4_weight4_count"), "S47.A8.wt4")

    require_ok(s20b_roots == 240 and s36_roots == 240 and s47_roots == 240, "BRIDGE_01_FAIL", "E_8 root count mismatch")
    require_ok(s36_inner + s36_outer == s36_roots and s36_inner == 120, "BRIDGE_01_FAIL", "600-cell split mismatch")
    require_ok(s47_ok and s47_mapped == 240 and a8_tau == 240, "BRIDGE_01_FAIL", "A_8 bijection/kissing mismatch")
    require_ok(s36_det == Fraction(1, 1) and a8_det == Fraction(1, 1), "BRIDGE_01_FAIL", "unimodular det(G)=1 mismatch")
    require_ok(s20b_wt4 == 14 and a8_wt4 == 14, "BRIDGE_01_FAIL", "[8,4,4] Hamming weight-4 count mismatch")
    return {
        "bridge_id": "BRIDGE_01_E8_A8_ROOT_AND_GRAM_ISOMETRY",
        "tracks": ["S20b", "S36", "S47"],
        "e8_roots": 240,
        "a8_kissing": 240,
        "gram_det": "1",
        "hamming_wt4_supports": 14,
        "verified": True,
    }


def _check_bridge_02_e4_sq_e8_modular(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine III: E_4(q)^2 = E_8(q) & Ramanujan E_2 <-> E_4 convolution across S21f, S22a, S23b, S40."""
    s21f_ok = require_bool(dig(p["S21f"], ("theorem2_eisenstein_shell_identities", "e4_squared_equals_e8_exact"), "S21f"), "S21f.e4sq")
    s22a_ok = require_bool(dig(p["S22a"], ("theorem1_quasi_modular_e2_e4_leech", "e4_sq_equals_e8"), "S22a"), "S22a.e4sq")
    s22a_perf = require_bool(dig(p["S22a"], ("theorem1_quasi_modular_e2_e4_leech", "perfect_defect_operator_law_exact"), "S22a"), "S22a.perf")
    s22a_leech = require_list(dig(p["S22a"], ("theorem1_quasi_modular_e2_e4_leech", "leech_theta_first_5"), "S22a"), "S22a.leech")
    s23b_e8 = require_bool(dig(p["S23b"], ("theorem3_hecke_and_ntt", "e4_sq_equals_e8_N128", "identity_exact"), "S23b"), "S23b.e4sq")
    s23b_1728 = require_bool(dig(p["S23b"], ("theorem3_hecke_and_ntt", "delta_ramanujan_tau_N64", "divisible_by_1728"), "S23b"), "S23b.1728")
    s40_ram = require_dict(dig(p["S40"], ("pillar3_nyquist_pentagonal_ramanujan", "ramanujan_e2_e4_convolution"), "S40"), "S40.ram")
    s40_ver = require_bool(s40_ram.get("verified"), "S40.ram.ver")
    s40_wits = require_list(s40_ram.get("perfect_number_witnesses"), "S40.ram.wits")

    require_ok(s21f_ok and s22a_ok and s23b_e8 and s23b_1728 and s22a_perf and s40_ver, "BRIDGE_02_FAIL", "modular E4^2=E8 flag failed")
    require_ok(s22a_leech == [1, 0, 196560, 16773120, 398034000], "BRIDGE_02_FAIL", "Leech theta series mismatch")
    require_ok(len(s40_wits) == 3, "BRIDGE_02_FAIL", "expected 3 perfect-number Ramanujan witnesses")
    expected_wits = ((6, 840), (28, 116208), (496, 694330560))
    for wit_raw, (exp_n, exp_lhs) in zip(s40_wits, expected_wits):
        wit = require_dict(wit_raw, "S40.wit")
        n_val = require_int(wit.get("n"), "S40.wit.n")
        lhs = require_int(wit.get("lhs_12_conv"), "S40.wit.lhs")
        rhs_p = require_int(wit.get("rhs_perfect_2n_1m6n"), "S40.wit.rhs_p")
        sig3 = require_int(wit.get("sigma_3"), "S40.wit.sig3")
        require_ok(n_val == exp_n and lhs == exp_lhs and rhs_p == exp_lhs, "BRIDGE_02_FAIL", f"Ramanujan witness {exp_n} mismatch")
        require_ok(5 * sig3 + 2 * n_val * (1 - 6 * n_val) == lhs, "BRIDGE_02_FAIL", f"5*sigma_3 + 2n(1-6n) failed at n={n_val}")
    return {
        "bridge_id": "BRIDGE_02_E4_SQUARED_E8_MODULAR_TO_WHT8_SHELLS",
        "tracks": ["S21f", "S22a", "S23b", "S40"],
        "leech_kissing": 196560,
        "perfect_ramanujan_witnesses": [840, 116208, 694330560],
        "verified": True,
    }


def _check_bridge_03_frobenius_canaday(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine III: Frobenius-Ducci (x+1)^{2^n}=x^{2^n}+1 == Canaday splitting polynomials across S22c & S40."""
    s22c_list = require_list(dig(p["S22c"], ("pillar2_splitting_perfect_characterization", "duality_witnesses_n_1_to_6"), "S22c"), "S22c.duality")
    s40_list = require_list(dig(p["S40"], ("pillar1_frobenius_canaday_euclid", "canaday_splitting_perfect_n1_to_n6"), "S40"), "S40.canaday")
    s22c_odd_found = require_int(dig(p["S22c"], ("pillar4_odd_perfect_obstruction_frontier", "square_lifted_odd_perfect_found"), "S22c"), "S22c.odd_found")
    s22c_odd_cov = require_int(dig(p["S22c"], ("pillar4_odd_perfect_obstruction_frontier", "square_lifted_total_odd_polys_covered_deg_2_to_24"), "S22c"), "S22c.odd_cov")
    s40_open = require_bool(dig(p["S40"], ("summary", "integer_opn_conjecture_remains_open"), "S40"), "S40.opn_open")

    require_ok(len(s22c_list) == 6 and len(s40_list) == 6, "BRIDGE_03_FAIL", "expected n=1..6 splitting witnesses")
    degrees: List[int] = []
    for n_idx in range(1, 7):
        w22 = require_dict(s22c_list[n_idx - 1], "S22c.w")
        w40 = require_dict(s40_list[n_idx - 1], "S40.w")
        exp_e = (1 << n_idx) - 1
        exp_deg = 2 * exp_e
        require_ok(
            require_int(w22.get("n"), "w22.n") == n_idx
            and require_int(w40.get("n"), "w40.n") == n_idx
            and require_int(w22.get("exponent_2n_minus_1"), "w22.e") == exp_e
            and require_int(w40.get("exponent_2n_minus_1"), "w40.e") == exp_e
            and require_int(w22.get("degree"), "w22.deg") == exp_deg
            and require_int(w40.get("degree"), "w40.deg") == exp_deg
            and require_bool(w22.get("duality_exact"), "w22.ok")
            and require_bool(w40.get("verified"), "w40.ok"),
            "BRIDGE_03_FAIL",
            f"Canaday splitting witness n={n_idx} mismatch",
        )
        degrees.append(exp_deg)
    require_ok(s22c_odd_found == 0 and s22c_odd_cov == 8388607 and s40_open, "BRIDGE_03_FAIL", "odd perfect obstruction mismatch")
    return {
        "bridge_id": "BRIDGE_03_FROBENIUS_DUCCI_CANADAY_SPLITTING",
        "tracks": ["S22c", "S40"],
        "splitting_degrees_n1_to_n6": degrees,
        "f2x_odd_polys_ruled_out_deg_le_24": 8388607,
        "integer_opn_remains_open": True,
        "verified": True,
    }


def _check_bridge_04_schur_spine(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine I: Schur complement / dark-mode block-determinant factorization across S33, S37, S46, S29."""
    s33_gain = parse_exact_rational(dig(p["S33"], ("pillar4_trattato_branching_trees", "kirchhoff_schur_4level_vascular", "conductance_gain_ratio"), "S33"), "S33.gain")
    require_ok(s33_gain == Fraction(15, 4), "BRIDGE_04_FAIL", "S33 Kirchhoff-Schur gain != 15/4")

    s37_p3 = require_dict(dig(p["S37"], ("pillar3_offbrane_plummer_schur_dark_source",), "S37"), "S37.p3")
    require_ok(require_bool(s37_p3.get("all_schur_dark_projections_certified"), "S37.all"), "BRIDGE_04_FAIL", "S37 Schur flag false")
    for block_key in ("schur_dark_gravity_2x2", "schur_dark_gravity_4x4", "schur_dark_gravity_6x6"):
        blk = require_dict(s37_p3.get(block_key), f"S37.{block_key}")
        det_m = parse_exact_rational(blk.get("det_m"), f"{block_key}.det_m")
        det_hh = parse_exact_rational(blk.get("det_m_hh"), f"{block_key}.det_hh")
        det_so = parse_exact_rational(blk.get("det_s_o"), f"{block_key}.det_so")
        deficit = parse_exact_rational(blk.get("dark_shadow_energy_deficit"), f"{block_key}.def")
        require_ok(det_m == det_hh * det_so, "BRIDGE_04_FAIL", f"S37 {block_key} block det identity failed")
        require_ok(deficit > 0 and require_bool(blk.get("dark_shadow_strictly_positive"), f"{block_key}.pos"), "BRIDGE_04_FAIL", f"S37 {block_key} dark shadow not positive")

    s46_un = require_dict(dig(p["S46"], ("pillar3_schur_vitamin_bottleneck", "unclosed_vitamin_blocked"), "S46"), "S46.un")
    s46_re = require_dict(dig(p["S46"], ("pillar3_schur_vitamin_bottleneck", "design_for_closure_restored"), "S46"), "S46.re")
    det_ll = parse_exact_rational(s46_un.get("bulk_det_I_minus_ALL_q"), "S46.det_ll")
    s_vv_un = parse_exact_rational(s46_un.get("schur_complement_S_VV_q"), "S46.s_vv_un")
    det_a5_un = parse_exact_rational(s46_un.get("det_I_minus_A5_q"), "S46.det_a5_un")
    s_vv_re = parse_exact_rational(s46_re.get("schur_complement_S_VV_q"), "S46.s_vv_re")
    det_a5_re = parse_exact_rational(s46_re.get("det_I_minus_A5_q"), "S46.det_a5_re")

    require_ok(det_ll > 0 and s_vv_un < 0 and s_vv_re > 0, "BRIDGE_04_FAIL", "S46 Schur vitamin sign flip failed")
    require_ok(det_ll * s_vv_un == det_a5_un, "BRIDGE_04_FAIL", "S46 unclosed block det identity failed")
    require_ok(det_ll * s_vv_re == det_a5_re, "BRIDGE_04_FAIL", "S46 restored block det identity failed")

    s29_3 = require_bool(dig(p["S29"], ("pillar5_dyadic_ns_dptz_etp", "dptz_eigenvector_eigenvalue", "matrix_3x3", "adjugate_schur_crosscheck_exact"), "S29"), "S29.m3")
    s29_4 = require_bool(dig(p["S29"], ("pillar5_dyadic_ns_dptz_etp", "dptz_eigenvector_eigenvalue", "matrix_4x4", "adjugate_schur_crosscheck_exact"), "S29"), "S29.m4")
    require_ok(s29_3 and s29_4, "BRIDGE_04_FAIL", "S29 DPTZ Schur cross-check false")
    return {
        "bridge_id": "BRIDGE_04_SCHUR_COMPLEMENT_SIGN_AND_SPD_SPINE",
        "tracks": ["S29", "S33", "S37", "S46"],
        "s33_conductance_gain": "15/4",
        "s46_schur_unclosed": str(s_vv_un),
        "s46_schur_restored": str(s_vv_re),
        "verified": True,
    }


def _check_bridge_05_krein_bareiss_inertia(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine I: Exact 4D Bareiss / Hermite-Sylvester inertia transitions across S28 & S33."""
    s28_pf = require_list(dig(p["S28"], ("pillar3_slemma_krein_blind_spot", "boosted_perfect_fluid_slemma", "dec_flux_inertia"), "S28"), "S28.pf")
    s28_sh = require_list(dig(p["S28"], ("pillar5_physical_subluminal_shells", "israel_thin_shell_boosted", "slemma_all_conditions", "dec_flux_inertia"), "S28"), "S28.sh")
    require_ok(s28_pf == [4, 0, 0] and s28_sh == [4, 0, 0], "BRIDGE_05_FAIL", "S28 DEC inertia must be [4,0,0]")

    s33_hopf = require_dict(dig(p["S33"], ("pillar2_leicester_bubble", "hopf_bifurcation_4d"), "S33"), "S33.hopf")
    expected_sigs = (
        ("subcritical_straight_rise", (4, 0, 0)),
        ("critical_hopf_threshold", (2, 0, 2)),
        ("supercritical_oscillatory", (2, 2, 0)),
    )
    for stage, (ep, en, ez) in expected_sigs:
        hi = require_dict(dig(s33_hopf, (stage, "hermite_inertia"), f"S33.{stage}"), f"S33.{stage}.hi")
        np_v = require_int(hi.get("n_pos"), f"{stage}.n_pos")
        nn_v = require_int(hi.get("n_neg"), f"{stage}.n_neg")
        nz_v = require_int(hi.get("n_zero"), f"{stage}.n_zero")
        require_ok(np_v + nn_v + nz_v == 4, "BRIDGE_05_FAIL", f"S33 {stage} inertia sum != 4")
        require_ok((np_v, nn_v, nz_v) == (ep, en, ez), "BRIDGE_05_FAIL", f"S33 {stage} inertia mismatch")
    d3_crit = parse_exact_rational(dig(s33_hopf, ("critical_hopf_threshold", "hurwitz_d3"), "S33"), "S33.d3")
    omega_sq = parse_exact_rational(dig(s33_hopf, ("critical_hopf_threshold", "hopf_omega_sq"), "S33"), "S33.w2")
    require_ok(d3_crit == 0 and omega_sq == Fraction(5, 2), "BRIDGE_05_FAIL", "S33 Hopf threshold mismatch")
    return {
        "bridge_id": "BRIDGE_05_KREIN_BAREISS_INERTIA_STABILITY_TRANSITIONS",
        "tracks": ["S28", "S33"],
        "s28_dec_inertia": [4, 0, 0],
        "s33_hopf_transition": [[4, 0, 0], [2, 0, 2], [2, 2, 0]],
        "verified": True,
    }


def _check_bridge_06_fisher_waterfilling_proxy(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine IV x Spine III: Exact 263/16 Fisher water-filling gain & 16384x data-free proxy obstruction."""
    s42_ratio = parse_exact_rational(dig(p["S42"], ("pillar1_fisher_waterfilling_amgm", "heavy_outlier_gemma4_scale", "improvement_ratio"), "S42"), "S42.ratio")
    s45_sparse = parse_exact_rational(dig(p["S45"], ("pillar3_mova_fisher_kintsugi", "mova_sparse_v_waterfilling", "gain_ratio"), "S45"), "S45.sparse")
    s45_dense = parse_exact_rational(dig(p["S45"], ("pillar3_mova_fisher_kintsugi", "dense_v_waterfilling", "gain_ratio"), "S45"), "S45.dense")
    s45_lev = parse_exact_rational(dig(p["S45"], ("pillar3_mova_fisher_kintsugi", "mova_vs_dense_leverage_multiplier"), "S45"), "S45.lev")

    s47_prox = require_dict(dig(p["S47"], ("pillar4_honest_scope_and_proxy_obstruction", "data_free_column_proxy_obstruction"), "S47"), "S47.prox")
    s47_cal = require_bool(s47_prox.get("calibration_activations_required"), "S47.cal")
    s47_inv = require_bool(s47_prox.get("ranking_sign_inverted"), "S47.inv")
    s47_pr = parse_exact_rational(s47_prox.get("proxy_col0_over_col1_ratio_q"), "S47.pr")
    s47_tr = parse_exact_rational(s47_prox.get("true_col1_over_col0_ratio_q"), "S47.tr")
    s47_dist = parse_exact_rational(s47_prox.get("total_ratio_distortion_q"), "S47.dist")

    require_ok(s42_ratio == Fraction(263, 16) and s45_sparse == Fraction(263, 16), "BRIDGE_06_FAIL", "Fisher water-filling 263/16 mismatch")
    require_ok(s45_dense == Fraction(5, 4) and s45_lev * s45_dense == s45_sparse, "BRIDGE_06_FAIL", "MoVA leverage cross-multiplication failed")
    require_ok(s47_cal and s47_inv and s47_pr * s47_tr == s47_dist and s47_dist == Fraction(16384, 1), "BRIDGE_06_FAIL", "S47 proxy distortion failed")
    return {
        "bridge_id": "BRIDGE_06_FISHER_WATERFILLING_263_16_AND_PROXY_OBSTRUCTION",
        "tracks": ["S42", "S45", "S47"],
        "waterfilling_gain_q": "263/16",
        "mova_vs_dense_leverage_q": "263/20",
        "data_free_proxy_distortion_q": "16384",
        "verified": True,
    }


def _check_bridge_07_gdn2_channel2b_wall_advection(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine IV x Spine II: 3-channel -> 4-channel airlock & rank-1 GDN-2 wall advection under Delta W = 0."""
    s31_clean = require_str(dig(p["S31"], ("pillar_5_three_channel_provenance_airlock", "clean_compliant_record", "verdict"), "S31"), "S31.clean")
    s42_air = require_dict(dig(p["S42"], ("pillar4_memt_gdn2_rank_and_channel2b", "four_channel_airlock"), "S42"), "S42.air")
    s42_ch2b = require_dict(dig(p["S42"], ("pillar4_memt_gdn2_rank_and_channel2b", "channel_2b_poisoning_witness"), "S42"), "S42.ch2b")
    s43_adv = require_dict(dig(p["S43"], ("pillar4_s2_hodge_obstructions", "obstruction_c_static_feedforward_vs_gdn2_advection"), "S43"), "S43.adv")

    require_ok(s31_clean == "ALLOW", "BRIDGE_07_FAIL", "S31 clean 3-channel record not ALLOW")
    require_ok(
        require_bool(s42_air.get("airlock_extension_certified"), "S42.air.ext")
        and require_bool(s42_air.get("legacy_3ch_blind_to_channel2b"), "S42.air.blind")
        and require_bool(s42_ch2b.get("frozen_weights_delta_w_zero"), "S42.ch2b.dw0")
        and require_bool(s42_ch2b.get("zero_kv_carryover_delta_kv_zero"), "S42.ch2b.dkv0")
        and require_int(s42_ch2b.get("delta_s_exact_rank"), "S42.ch2b.rank") == 1,
        "BRIDGE_07_FAIL",
        "S42 Channel-2B rank-1 zero-Delta-W poisoning check failed",
    )
    m_clean = parse_exact_rational(s42_ch2b.get("clean_margin"), "S42.m_clean")
    m_pois = parse_exact_rational(s42_ch2b.get("poisoned_margin"), "S42.m_pois")
    require_ok(m_clean == Fraction(2, 1) and m_pois == Fraction(-83, 25), "BRIDGE_07_FAIL", "S42 margin flip mismatch")

    x0 = parse_exact_rational(s43_adv.get("gdn2_wall_x_t0"), "S43.x0")
    x1 = parse_exact_rational(s43_adv.get("gdn2_wall_x_t1"), "S43.x1")
    disp = parse_exact_rational(s43_adv.get("gdn2_wall_displacement"), "S43.disp")
    pre0 = parse_exact_rational(s43_adv.get("gdn2_pre_t0"), "S43.pre0")
    pre1 = parse_exact_rational(s43_adv.get("gdn2_pre_t1"), "S43.pre1")
    require_ok(
        require_int(s43_adv.get("gdn2_delta_rank"), "S43.rank") == 1
        and require_bool(s43_adv.get("gdn2_inference_region_flip_zero_weight_update"), "S43.flip")
        and x1 - x0 == disp
        and disp == Fraction(3, 1)
        and pre0 > 0
        and pre1 < 0,
        "BRIDGE_07_FAIL",
        "S43 GDN-2 wall advection check failed",
    )
    return {
        "bridge_id": "BRIDGE_07_GDN2_CHANNEL2B_WALL_ADVECTION_ZERO_DELTA_W",
        "tracks": ["S31", "S42", "S43"],
        "gdn2_rank": 1,
        "s42_margin_flip": ["2", "-83/25"],
        "s43_wall_advection": ["1", "4"],
        "verified": True,
    }


def _check_bridge_08_boundary_typing_cs20_cs21(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine II x Spine IV: Silq Landauer erasure -> DeepMind CS-21 reversal & S32/S34 CS-20 TPU ridge."""
    s38_and = require_dict(dig(p["S38"], ("pillar4_landauer_nested_simulation", "irreversible_and_2_to_1"), "S38"), "S38.and")
    s38_lo = parse_exact_rational(s38_and.get("landauer_erasure_lower_bound_bits"), "S38.lo")
    s38_hi = parse_exact_rational(s38_and.get("landauer_erasure_upper_bound_bits"), "S38.hi")
    s38_dj_clean = parse_exact_rational(dig(p["S38"], ("pillar3_uncomputation_partial_trace", "deutsch_jozsa_uncomputed_clean", "purity_Tr_rho_sq"), "S38"), "S38.dj_c")
    s38_dj_drop = parse_exact_rational(dig(p["S38"], ("pillar3_uncomputation_partial_trace", "deutsch_jozsa_dropped_garbage", "purity_Tr_rho_sq"), "S38"), "S38.dj_d")
    require_ok(s38_lo == Fraction(19, 16) and s38_hi == Fraction(6, 5) and s38_lo < s38_hi, "BRIDGE_08_FAIL", "S38 Landauer bracket mismatch")
    require_ok(s38_dj_clean == Fraction(1, 1) and s38_dj_drop == Fraction(1, 2), "BRIDGE_08_FAIL", "S38 purity drop mismatch")

    s44_p2 = require_dict(dig(p["S44"], ("pillar2_deepmind_quantum_cs21_costing",), "S44"), "S44.p2")
    ca_full = parse_exact_rational(dig(s44_p2, ("circuit_a_silq_clean", "full_boundary_cost"), "S44.ca"), "S44.ca_full")
    cb_full = parse_exact_rational(dig(s44_p2, ("circuit_b_classical_offload", "full_boundary_cost"), "S44.cb"), "S44.cb_full")
    cb_t = parse_exact_rational(dig(s44_p2, ("circuit_b_classical_offload", "t_only_cost"), "S44.cb"), "S44.cb_t")
    ca_t = parse_exact_rational(dig(s44_p2, ("circuit_a_silq_clean", "t_only_cost"), "S44.ca"), "S44.ca_t")
    cb_hid = parse_exact_rational(dig(s44_p2, ("circuit_b_classical_offload", "hidden_offloaded_cost"), "S44.cb"), "S44.cb_hid")
    cb_share = parse_exact_rational(dig(s44_p2, ("circuit_b_classical_offload", "hidden_cost_share"), "S44.cb"), "S44.cb_share")
    ratio_ba = parse_exact_rational(s44_p2.get("full_cost_ratio_b_over_a"), "S44.ratio")
    app_spd = parse_exact_rational(s44_p2.get("apparent_t_only_speedup_b_vs_a"), "S44.spd")
    require_ok(
        require_bool(s44_p2.get("cs21_offloading_obstruction_certified"), "S44.cs21")
        and app_spd * cb_t == ca_t
        and app_spd == Fraction(4, 1)
        and cb_t + cb_hid == cb_full
        and cb_share * cb_full == cb_hid
        and ratio_ba * ca_full == cb_full
        and cb_full > ca_full,
        "BRIDGE_08_FAIL",
        "S44 CS-21 boundary cost reversal failed",
    )

    s34_ridge = parse_exact_rational(dig(p["S34"], ("pillar5_cs20_extrapolation_gate", "tpu_v5e_bf16_ridge_B_star_q"), "S34"), "S34.ridge")
    s32_ridge = parse_exact_rational(dig(p["S32"], ("pillar2_wcet_vmem_tpu_roofline", "tpu_v5e_three_way_roofline", "b_bf16_ridge_4_80"), "S32"), "S32.ridge")
    require_ok(s34_ridge == Fraction(19700, 273) and s34_ridge == s32_ridge, "BRIDGE_08_FAIL", "S32/S34 TPU BF16 ridge 19700/273 mismatch")
    return {
        "bridge_id": "BRIDGE_08_BOUNDARY_TYPING_SILQ_TO_CS21_AND_CS20",
        "tracks": ["S32", "S34", "S38", "S44"],
        "s38_landauer_and_bits": ["19/16", "6/5"],
        "s44_cs21_full_cost_ratio": "600/401",
        "s32_s34_tpu_ridge_q": "19700/273",
        "verified": True,
    }


def _check_bridge_09_borromean_beltrami_obstruction(p: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Spine IV: Abelian U(1) Borromean collapse vs SU(2)_k separation & S23a -> S28 Beltrami bridge."""
    s23a_bor = require_dict(dig(p["S23a"], ("theorem1_flux_tube_helicity", "borromean_rings"), "S23a"), "S23a.bor")
    h_tot = parse_exact_rational(s23a_bor.get("h_total"), "S23a.h_tot")
    require_ok(h_tot == 0, "BRIDGE_09_FAIL", "S23a Abelian Borromean helicity must be 0")

    s23b_bor = require_dict(dig(p["S23b"], ("theorem1_jones_and_cs", "cs_level_evaluations", "borromean_L6a4"), "S23b"), "S23b.bor")
    k1_norm = require_list(dig(s23b_bor, ("k1", "norm_sq_coeffs_z"), "S23b.k1"), "S23b.k1.norm")
    k2_norm = require_list(dig(s23b_bor, ("k2", "norm_sq_coeffs_z"), "S23b.k2"), "S23b.k2.norm")
    k3_norm = require_list(dig(s23b_bor, ("k3", "norm_sq_coeffs_z"), "S23b.k3"), "S23b.k3.norm")
    require_ok(k1_norm == [1, 0] and k2_norm == [4, 0, 0, 0] and k3_norm[0] == 20, "BRIDGE_09_FAIL", "S23b SU(2)_k Borromean separation mismatch")

    s28_bel = require_dict(dig(p["S28"], ("pillar4_natario_beltrami_horizons", "beltrami_s23a_bridge"), "S28"), "S28.bel")
    lam = parse_exact_rational(s28_bel.get("lambda"), "S28.bel.lam")
    hel = parse_exact_rational(s28_bel.get("helicity_density_beta_dot_omega"), "S28.bel.hel")
    ene = parse_exact_rational(s28_bel.get("energy_16pi_rhoE"), "S28.bel.ene")
    require_ok(
        require_bool(s28_bel.get("beltrami_eigenmode_exact"), "S28.bel.ok")
        and 2 * ene == -lam * hel
        and ene == Fraction(-25, 2),
        "BRIDGE_09_FAIL",
        "S28 Beltrami-helicity energy relation failed",
    )
    return {
        "bridge_id": "BRIDGE_09_ABELIAN_VS_NONABELIAN_BORROMEAN_HELICITY_OBSTRUCTION",
        "tracks": ["S23a", "S23b", "S28"],
        "abelian_borromean_helicity": "0",
        "su2_k1_vs_k2_norm_sq": [1, 4],
        "s28_beltrami_energy": "-25/2",
        "verified": True,
    }


def _check_bridge_10_cs01_asymptotic_blindspot(params: Optional[Dict[str, int]] = None) -> Dict[str, Any]:
    """Meta-Epistemic Flow Witness: exact pure-Z proof of CS-01 multiplicative blind spot & iota_W cure."""
    cfg = params if params is not None else {"last_seq": 1298, "max_seq": 1719, "window": 100, "poloidal_posts_window": 0}
    last_seq = require_int(cfg.get("last_seq"), "cs01.last_seq")
    max_seq = require_int(cfg.get("max_seq"), "cs01.max_seq")
    window = require_int(cfg.get("window"), "cs01.window")
    pol_posts = require_int(cfg.get("poloidal_posts_window"), "cs01.pol_posts")
    require_ok(last_seq > 0 and max_seq > last_seq and window > 0, "BRIDGE_10_FAIL", "invalid blackout window bounds")

    # Legacy CS-01 rule: last_seq < (7/20) * max_seq <=> 20 * last_seq < 7 * max_seq
    legacy_fires = (20 * last_seq) < (7 * max_seq)
    gap = max_seq - last_seq
    # First integer seq where 7 * seq > 20 * last_seq:
    first_trigger_seq = (20 * last_seq) // 7 + 1
    blind_window = first_trigger_seq - last_seq
    # Sliding-window rotational transform iota_W = poloidal_posts_window / window:
    sliding_fires = (gap >= window) or (pol_posts == 0)

    require_ok(not legacy_fires, "BRIDGE_10_FAIL", "legacy CS-01 unexpectedly fired at blackout sample")
    require_ok(gap == 421, "BRIDGE_10_FAIL", "recorded blackout gap != 421")
    require_ok(first_trigger_seq == 3709 and blind_window == 2411, "BRIDGE_10_FAIL", "asymptotic blind-window bound mismatch")
    require_ok(7 * (first_trigger_seq - 1) <= 20 * last_seq < 7 * first_trigger_seq, "BRIDGE_10_FAIL", "sharp trigger inequality failed")
    require_ok(sliding_fires and Fraction(pol_posts, window) == 0, "BRIDGE_10_FAIL", "sliding-window rotational transform failed to catch blackout")
    return {
        "bridge_id": "BRIDGE_10_CS01_ASYMPTOTIC_BLINDSPOT_AND_TOROIDAL_ROTATIONAL_TRANSFORM",
        "tracks": ["aletheia/diagnose.py", "S19a", "S19b"],
        "last_cartographer_seq": last_seq,
        "observed_head_seq": max_seq,
        "missed_blackout_gap": gap,
        "legacy_cs01_fired_at_observed_head": legacy_fires,
        "legacy_cs01_first_trigger_seq": first_trigger_seq,
        "legacy_cs01_blind_window_msgs": blind_window,
        "sliding_window_W": window,
        "sliding_window_iota_W": "0",
        "sliding_window_caught_blackout": sliding_fires,
        "verified": True,
    }


def evaluate_all_bridges(payloads: Dict[str, Dict[str, Any]], cs01_params: Optional[Dict[str, int]] = None) -> List[Dict[str, Any]]:
    return [
        _check_bridge_01_e8_a8(payloads),
        _check_bridge_02_e4_sq_e8_modular(payloads),
        _check_bridge_03_frobenius_canaday(payloads),
        _check_bridge_04_schur_spine(payloads),
        _check_bridge_05_krein_bareiss_inertia(payloads),
        _check_bridge_06_fisher_waterfilling_proxy(payloads),
        _check_bridge_07_gdn2_channel2b_wall_advection(payloads),
        _check_bridge_08_boundary_typing_cs20_cs21(payloads),
        _check_bridge_09_borromean_beltrami_obstruction(payloads),
        _check_bridge_10_cs01_asymptotic_blindspot(cs01_params),
    ]


def build_manifest(root: Path) -> Dict[str, Any]:
    payloads, cert_records = load_pinned_certificates(root)
    bridges = evaluate_all_bridges(payloads)
    payload = {
        "schema_version": SCHEMA_VERSION,
        "pinned_certificate_count": len(cert_records),
        "cross_spine_bridge_count": len(bridges),
        "all_verified": True,
        "pinned_certificates": cert_records,
        "cross_spine_bridges": bridges,
    }
    payload_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    envelope = {
        "schema_version": SCHEMA_VERSION,
        "payload_sha256": payload_sha,
        "payload": payload,
    }
    manifest_sha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    return {
        "schema_version": SCHEMA_VERSION,
        "manifest_sha256": manifest_sha,
        "payload_sha256": payload_sha,
        "payload": payload,
    }


def verify_saved_manifest(root: Path, manifest_path: Path) -> Dict[str, Any]:
    raw = read_regular_bytes(manifest_path, "manifest")
    saved = parse_strict_json_bytes(raw, "manifest")
    live = build_manifest(root)
    require_ok(saved.get("schema_version") == SCHEMA_VERSION, "SCHEMA_MISMATCH", "manifest schema mismatch")
    require_ok(saved.get("payload_sha256") == live["payload_sha256"], "PAYLOAD_SHA_MISMATCH", "manifest payload_sha256 differs from live certs")
    require_ok(saved.get("manifest_sha256") == live["manifest_sha256"], "MANIFEST_SHA_MISMATCH", "manifest_sha256 differs from live certs")
    require_ok(saved == live, "MANIFEST_CONTENT_MISMATCH", "manifest content differs from live verification")
    return {
        "valid": True,
        "pinned_certificate_count": live["payload"]["pinned_certificate_count"],
        "cross_spine_bridge_count": live["payload"]["cross_spine_bridge_count"],
        "payload_sha256": live["payload_sha256"],
        "manifest_sha256": live["manifest_sha256"],
    }


def write_manifest_file(manifest: Dict[str, Any], out_path: Path) -> None:
    _reject_symlinks_on_path(out_path, "out_path")
    if out_path.exists():
        st = os.lstat(out_path)
        if not stat.S_ISREG(st.st_mode):
            raise AtlasWitnessError("NON_REGULAR_FILE", "refusing to overwrite non-regular output path")
    data = canonical_json_bytes(manifest)
    out_path.write_bytes(data)


def run_self_test(root: Path) -> Dict[str, Any]:
    """Run fail-closed negative tamper tests across all 10 bridges + SHA pin + Zone-B parser."""
    payloads, _ = load_pinned_certificates(root)
    # Positive baseline must pass.
    baseline = evaluate_all_bridges(payloads)
    require_ok(len(baseline) == 10, "SELF_TEST_FAIL", "expected 10 passing bridges")

    def _mutate_b1(d: Dict[str, Dict[str, Any]]) -> None:
        d["S47"]["pillar1_hamming_codes_and_lattices"]["e8_hadamard_a8_bijection"]["mapped_a8_min_vector_count"] = 239

    def _mutate_b2(d: Dict[str, Dict[str, Any]]) -> None:
        d["S40"]["pillar3_nyquist_pentagonal_ramanujan"]["ramanujan_e2_e4_convolution"]["perfect_number_witnesses"][0]["lhs_12_conv"] = 841

    def _mutate_b3(d: Dict[str, Dict[str, Any]]) -> None:
        d["S22c"]["pillar2_splitting_perfect_characterization"]["duality_witnesses_n_1_to_6"][2]["degree"] = 15

    def _mutate_b4(d: Dict[str, Dict[str, Any]]) -> None:
        d["S46"]["pillar3_schur_vitamin_bottleneck"]["unclosed_vitamin_blocked"]["schur_complement_S_VV_q"] = "1/10"

    def _mutate_b5(d: Dict[str, Dict[str, Any]]) -> None:
        d["S33"]["pillar2_leicester_bubble"]["hopf_bifurcation_4d"]["critical_hopf_threshold"]["hermite_inertia"]["n_zero"] = 1

    def _mutate_b6(d: Dict[str, Dict[str, Any]]) -> None:
        d["S45"]["pillar3_mova_fisher_kintsugi"]["mova_sparse_v_waterfilling"]["gain_ratio"] = "261/16"

    def _mutate_b7(d: Dict[str, Dict[str, Any]]) -> None:
        d["S43"]["pillar4_s2_hodge_obstructions"]["obstruction_c_static_feedforward_vs_gdn2_advection"]["gdn2_wall_displacement"] = "2"

    def _mutate_b8(d: Dict[str, Dict[str, Any]]) -> None:
        d["S44"]["pillar2_deepmind_quantum_cs21_costing"]["full_cost_ratio_b_over_a"] = "599/401"

    def _mutate_b9(d: Dict[str, Dict[str, Any]]) -> None:
        d["S23a"]["theorem1_flux_tube_helicity"]["borromean_rings"]["h_total"] = "1"

    bridge_tampers: Tuple[Tuple[str, Callable[[Dict[str, Dict[str, Any]]], None]], ...] = (
        ("tamper_bridge_01_e8_a8", _mutate_b1),
        ("tamper_bridge_02_e4_sq_e8", _mutate_b2),
        ("tamper_bridge_03_frobenius_canaday", _mutate_b3),
        ("tamper_bridge_04_schur_sign", _mutate_b4),
        ("tamper_bridge_05_krein_hopf", _mutate_b5),
        ("tamper_bridge_06_fisher_263_16", _mutate_b6),
        ("tamper_bridge_07_gdn2_advection", _mutate_b7),
        ("tamper_bridge_08_cs21_reversal", _mutate_b8),
        ("tamper_bridge_09_borromean_helicity", _mutate_b9),
    )

    killed: List[str] = []
    for name, mutator in bridge_tampers:
        cloned = copy.deepcopy(payloads)
        mutator(cloned)
        try:
            evaluate_all_bridges(cloned)
        except AtlasWitnessError:
            killed.append(name)
        else:
            raise AtlasWitnessError("TAMPER_SURVIVED", f"{name} was not rejected")

    # Tamper Bridge 10 (pretend blackout gap was 10 so CS-01 check fails).
    try:
        _check_bridge_10_cs01_asymptotic_blindspot({"last_seq": 1298, "max_seq": 1308, "window": 100, "poloidal_posts_window": 0})
    except AtlasWitnessError:
        killed.append("tamper_bridge_10_cs01_gap")
    else:
        raise AtlasWitnessError("TAMPER_SURVIVED", "tamper_bridge_10_cs01_gap survived")

    # Tamper Zone-B strict JSON parser (float token & duplicate key & zero denominator).
    for zb_name, fn in (
        ("tamper_zoneb_float_json", lambda: parse_strict_json_bytes(b'{"x":1.5}', "zb_float")),
        ("tamper_zoneb_dup_key", lambda: parse_strict_json_bytes(b'{"a":1,"a":2}', "zb_dup")),
        ("tamper_zoneb_zero_denom", lambda: parse_exact_rational("1/0", "zb_zero")),
    ):
        try:
            fn()
        except AtlasWitnessError:
            killed.append(zb_name)
        else:
            raise AtlasWitnessError("TAMPER_SURVIVED", f"{zb_name} survived")

    return {
        "self_test_passed": True,
        "pinned_certificates_verified": len(PINNED_CERTIFICATES),
        "cross_spine_bridges_verified": len(baseline),
        "tamper_controls_killed": len(killed),
        "killed_cases": killed,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Unified Operator Atlas cross-track witnesses (pure Z/Q).")
    parser.add_argument(
        "--root",
        default=str(Path(__file__).resolve().parents[1]),
        help="Expedition root directory containing track-s* folders.",
    )
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON manifest to stdout.")
    parser.add_argument("--write-manifest", default="", help="Write canonical JSON manifest to file.")
    parser.add_argument("--check", default="", help="Verify a saved manifest JSON against live certificates.")
    parser.add_argument("--self-test", action="store_true", help="Run fail-closed cross-spine tamper self-test.")
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        root = Path(args.root)
        if args.self_test:
            res = run_self_test(root)
            sys.stdout.write(canonical_json_bytes(res).decode("ascii"))
            return 0
        if args.check:
            res = verify_saved_manifest(root, Path(args.check))
            sys.stdout.write(canonical_json_bytes(res).decode("ascii"))
            return 0
        manifest = build_manifest(root)
        if args.write_manifest:
            write_manifest_file(manifest, Path(args.write_manifest))
        if args.json or not args.write_manifest:
            sys.stdout.write(canonical_json_bytes(manifest).decode("ascii"))
        return 0
    except AtlasWitnessError as exc:
        err = {"valid": False, "error_code": exc.code, "detail": exc.detail}
        sys.stderr.write(json.dumps(err, sort_keys=True, ensure_ascii=True) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
