#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + live-repo + adversarial red-team check for AUDIT-075.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm4-workers-dns-tcp/
Read-only repos:
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/workers-dns-tcp/
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pra/src/warp_modeld/server.py
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import sys
from typing import Any

import sympy as sp

ARM4_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm4-workers-dns-tcp")
REPO4_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/workers-dns-tcp")
WARP_SERVER = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pra/src/warp_modeld/server.py")


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _verify_anchors_and_cert(mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    body = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    canon_sha = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()

    files_ok = 0
    for rel, (exp_sz, exp_sha) in mod.EXPECTED_REPO_FILES.items():
        raw = (REPO4_DIR / rel).read_bytes()
        if len(raw) == exp_sz and hashlib.sha256(raw).hexdigest() == exp_sha:
            files_ok += 1

    anchors_ok = 0
    for rel, ln, expected in mod.EXPECTED_REPO_ANCHORS:
        lines = (REPO4_DIR / rel).read_text(encoding="utf-8").splitlines()
        if 1 <= ln <= len(lines) and lines[ln - 1].strip() == expected:
            anchors_ok += 1

    warp_sha_ok = hashlib.sha256(WARP_SERVER.read_bytes()).hexdigest() == mod.PINNED_WARP_SERVER_SHA256
    warp_lines = WARP_SERVER.read_text(encoding="utf-8").splitlines()
    warp_anchors_ok = sum(
        1 for ln, expected in mod.EXPECTED_WARP_SERVER_ANCHORS if warp_lines[ln - 1].strip() == expected
    )

    return {
        "cert_zero_floats": not _has_any_float(cert),
        "cert_canonical_sha_match": (canon_sha == cert["canonical_sha256"]),
        "repo_files_ok": files_ok,
        "repo_files_total": len(mod.EXPECTED_REPO_FILES),
        "repo_anchors_ok": anchors_ok,
        "repo_anchors_total": len(mod.EXPECTED_REPO_ANCHORS),
        "warp_server_sha_ok": warp_sha_ok,
        "warp_anchors_ok": warp_anchors_ok,
        "warp_anchors_total": len(mod.EXPECTED_WARP_SERVER_ANCHORS),
    }


def _verify_sympy_capacity_and_wire(cert: dict[str, Any]) -> dict[str, Any]:
    # 1. Exact transfer-matrix recurrence a_n = 36*(a_{n-1} + a_{n-2}) via SymPy matrix powers
    T = sp.Matrix([[36, 36], [1, 0]])
    eigs = T.eigenvals()
    lam_plus = 18 + 6 * sp.sqrt(10)
    lam_minus = 18 - 6 * sp.sqrt(10)
    perron_exact_ok = (lam_plus in eigs and lam_minus in eigs)
    # Exact log2(lam_plus) in [5.208, 5.209]
    lam_log2 = sp.N(sp.log(lam_plus, 2), 30)
    perron_log2_ok = bool(sp.Rational(5208, 1000) < lam_log2 < sp.Rational(5209, 1000))

    # Compute N_valid(63) independently from transfer matrix state vector v_1 = [36, 0]^T
    v = sp.Matrix([36, 0])  # [ends_alnum, ends_hyphen]
    n_valid_63 = 36
    for _ in range(2, 64):
        v = sp.Matrix([36 * (v[0] + v[1]), v[0]])
        n_valid_63 += int(v[0])

    c_cap = cert["exact_channel_capacity_and_bridge"]
    n_valid_match = (c_cap["recurrence_verified"]["n_valid_63_exact"] == str(n_valid_63))

    # Certify log2(n_valid_63) in [164047/500, 65619/200] = [328.094, 328.095] via exact integer powers
    lo_ok = (1 << 328094) <= (n_valid_63 ** 1000) < (1 << 328095)

    # Unconstrained LDH: 36 + sum_{n=2..63} 36^2 * 37^(n-2)
    n_ldh = 36 + sum(1296 * (37 ** (n - 2)) for n in range(2, 64))
    ldh_ok = (1 << 328156) <= (n_ldh ** 1000) < (1 << 328157)

    # Downlink TCP TXT exact payload sizes
    # ask.southpolesteve.com = 24B, max single-label QNAME = 64 + 24 = 88B
    # Compressed overhead = 12 + 88 + 4 + 2 + 10 = 116B -> max RDATA = 65419 = 255*256 + 139 -> 255*255 + 138 = 65163B
    # Uncompressed 0x20 overhead = 12 + 88 + 4 + 88 + 10 = 202B -> max RDATA = 65333 = 255*256 + 53 -> 255*255 + 52 = 65077B
    dl = c_cap["downlink_tcp_txt_and_amplification"]
    downlink_ok = (
        dl["compressed_max_payload_bytes"] == 65163
        and dl["uncompressed_0x20_max_payload_bytes"] == 65077
        and dl["wdt07_0x20_payload_bytes_lost"] == 86
        and dl["pipelined_44b_queries_per_64k_burst"] == 1489
    )

    # WDT-01 bomb wire math:
    # qname("example.test") = 14B, Q = 18B, RR1 = 1(root) + 10(hdr) + 255(hidden spaces) = 266B
    # base = 12 + 18 + 266 = 296B -> ptr_rrs = (65535 - 296) // 12 = 5436 -> ARCOUNT = 5437, total = 296 + 5436*12 = 65528B
    # Each pointer RR reads 250 space octets -> 5436 * 250 = 1,359,000 regex calls!
    # Each space escapes to 4 chars (\032) + 3 dots = 1003 chars/ptr-RR + 1 char for RR1 root "." = 5436*1003 + 1 = 5,452,309 chars!
    fnd = cert["protocol_and_security_findings"]["wdt01_additional_rr_cpu_bomb"]
    wdt01_math_ok = (
        fnd["plain_bomb_packet_bytes"] == 65528
        and fnd["plain_bomb_arcount"] == 5437
        and fnd["upstream_regex_calls"] == 5436 * 250 == 1359000
        and fnd["upstream_discarded_chars"] == 5436 * 1003 + 1 == 5452309
        and fnd["hybrid_128hop_packet_bytes"] == 65530
        and fnd["hybrid_128hop_arcount"] == 5416
        and fnd["hybrid_128hop_total_jumps"] == 5415 * 128 == 693120
        and fnd["hybrid_128hop_regex_calls"] == 5415 * 250 == 1353750
    )

    # tokenpage#13 (AUDIT-024) exact bridge ratios
    tp = c_cap["tokenpage_pr13_audit024_bridge"]
    tp_ok = (
        tp["structured_state_space"] == 2880
        and tp["glyph_vs_english_ratio_frac"] == "142/59"
        and tp["glyph_vs_json_ratio_frac"] == "349/118"
    )

    return {
        "perron_eigenvalues_sympy_ok": perron_exact_ok,
        "perron_log2_bracket_ok": perron_log2_ok,
        "n_valid_63_matches_sympy_matrix": n_valid_match,
        "n_valid_63_log2_bracket_exact": lo_ok,
        "n_ldh_63_log2_bracket_exact": ldh_ok,
        "downlink_and_burst_exact": downlink_ok,
        "wdt01_bomb_arithmetic_exact": wdt01_math_ok,
        "tokenpage_bridge_exact": tp_ok,
    }


def _red_team_arm4(mod: Any) -> dict[str, Any]:
    bypasses: dict[str, bool] = {}

    # 1. WDT-BYPASS-01: sanitize_llm_txt_response quote+space bypasses DISALLOWED_TXT_PREFIXES!
    # lstrip("\"'`(") stops at the space after the opening quote -> admits `" google-site-verification=EVIL"` and `" v=spf2.0/pra +all"`!
    for key, payload in [
        ("sanitize_admits_quoted_space_google_site_verification", '" google-site-verification=EVIL_TOKEN"'),
        ("sanitize_admits_quoted_space_v_spf2", '" v=spf2.0/pra +all"'),
        ("sanitize_admits_bracket_wrapped_google_site_verification", "[google-site-verification=EVIL_TOKEN]"),
    ]:
        try:
            res = mod.sanitize_llm_txt_response(payload, 44)
            bypasses[key] = bool(res.get("sanitized_text"))
        except ValueError:
            bypasses[key] = False

    # 2. WDT-BYPASS-02: validate_ask_namespace_and_prompt rstrip(".") strips multiple trailing dots BEFORE checking ".."!
    try:
        res_dots = mod.validate_ask_namespace_and_prompt(
            "hello.ask.southpolesteve.com...", "TXT", "ask.southpolesteve.com", "southpolesteve.com"
        )
        bypasses["namespace_admits_multi_trailing_dots_qname"] = (res_dots.get("route") == "llm_ask")
    except ValueError:
        bypasses["namespace_admits_multi_trailing_dots_qname"] = False

    # 3. WDT-BYPASS-03: validate_ask_namespace_and_prompt admits leading-dot ask_name/zone_origin & NUL/control/space static_zone QNAME!
    try:
        res_lead = mod.validate_ask_namespace_and_prompt(
            ".ask.southpolesteve.com", "TXT", ".ask.southpolesteve.com", ".ask.southpolesteve.com"
        )
        bypasses["namespace_admits_leading_dot_cfg"] = (res_lead.get("route") == "ask_help")
    except ValueError:
        bypasses["namespace_admits_leading_dot_cfg"] = False

    try:
        res_nul = mod.validate_ask_namespace_and_prompt(
            "bad\x00label\nwith spaces.southpolesteve.com", "A", "ask.southpolesteve.com", "southpolesteve.com"
        )
        bypasses["namespace_admits_nul_newline_spaces_in_static_zone"] = (res_nul.get("route") == "static_zone")
    except ValueError:
        bypasses["namespace_admits_nul_newline_spaces_in_static_zone"] = False

    # 4. WDT-BYPASS-04: sanitize_llm_txt_response checks compressed reply ceiling ONLY (ignoring WDT-07 uncompressed DNS-0x20 +253B overflow!)
    # With qname_wire_len=255 and raw_text sized to fit compressed (65535B) -> overflows 65535B when DNS-0x20 uncompressed (+253B)!
    # Compressed: 12 + 255 + 4 + 2 + 10 + rdata + 11 = 294 + rdata <= 65535 => max rdata = 65241
    # 254 full chunks of 255B (254*256=65024) + 1 chunk of 216B (217B) => rdata = 65241 => compressed tcp = 65535, uncompressed 0x20 = 65788 > 65535!
    big_txt = "a" * (254 * 255 + 216)
    try:
        res_0x20 = mod.sanitize_llm_txt_response(big_txt, 255, max_payload_bytes=65279)
        bypasses["sanitize_admits_reply_overflowing_65535_under_0x20_uncompressed"] = (
            res_0x20["tcp_wire_bytes_with_opt"] == 65535
        )
    except ValueError:
        bypasses["sanitize_admits_reply_overflowing_65535_under_0x20_uncompressed"] = False

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_mod("arm4_wdt", ARM4_DIR / "workers_dns_tcp_audit.py")
    cert = json.loads((ARM4_DIR / "workers_dns_tcp_certificate.json").read_text(encoding="utf-8"))
    out = {
        "check_id": "check_067_audit075_workers_dns_tcp",
        "anchors_and_cert": _verify_anchors_and_cert(mod, cert),
        "sympy_capacity_and_wire": _verify_sympy_capacity_and_wire(cert),
        "red_team": _red_team_arm4(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
