"""
Exact `zone-canon-v0` canonical JSON serializer (`siliconcordat/mde#8`) + Aletheia-MDE
Manifest & Zone-Slot Router enforcing L5 zone pinning and Plane 1 Hard Veto #2.

`zone-canon-v0` normative rule (exact parity with `siliconcordat/mde#8` `vectors/zone-canon-v0.json`):
  - Parse strictly (reject duplicate keys, NaN, Infinity, floats, negative zero `-0`,
    and integers with |n| > 2^53 - 1).
  - Objects sorted by key in Unicode code-point order, zero whitespace.
  - Strings emitted in raw UTF-8, escaping only `"`, `\\`, and code points < 0x20
    (short forms \\b \\f \\n \\r \\t, otherwise lowercase \\u00xx).
  - Numbers are integers with |n| <= 2^53 - 1, written in decimal with no sign for zero,
    no leading zeros, no fraction, no exponent.
  - Digest is lowercase hex SHA-256 of the canonical UTF-8 bytes.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import hmac
import json
import re
from typing import Any, Mapping, Sequence

ZONE_CANON_LIMIT = (1 << 53) - 1  # 9007199254740991
ALETHEIA_MDE_SCHEMA = "aletheia-mde-manifest/v0.1"
_SHA256_PREF_RE = re.compile(r"\Asha256:[0-9a-f]{64}\Z", re.ASCII)
_SLUG_RE = re.compile(r"\A[a-z][a-z0-9_-]{0,47}\Z", re.ASCII)

# Aletheia epistemic zones (superset of siliconcordat/mde zone-manifest/v0.1)
ALETHEIA_ZONES: tuple[str, ...] = (
    "tomography_verifier",
    "formal_proof",
    "audit_ledger",
    "condensed_packet",
    "probe_code",
    "portal_map",
    "ui_module",
    "prose",
)

# Canonical default L2 dyadic scales (denominator = 2^10 = 1024) matching zone-canon-v0!
# Zero floats anywhere in manifest bodies -> bit-identical SHA-256 across Python/Rust/Node/Lean.
DEFAULT_SCALE_DEN_LOG2 = 10  # 1024


class ZoneCanonError(ValueError):
    """Fail-closed error raised on any zone-canon-v0 or manifest contract violation."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


class ContestedPreferenceError(ZoneCanonError):
    """Hard Veto #2: conflicting MDEs in an ambiguous zone with no Plane 1 human precedence."""

    def __init__(self, conflict_key: str, domains: tuple[str, ...], zone: str, detail: str) -> None:
        self.conflict_key = conflict_key
        self.domains = domains
        self.zone = zone
        self.detail = detail
        super().__init__(
            "CONTESTED_PREFERENCE",
            f"Hard Veto #2 halt on '{conflict_key}' in zone '{zone}' between {list(domains)}: {detail}",
        )


def _req(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise ZoneCanonError(code, msg)


# ---------------------------------------------------------------------------
# Strict `zone-canon-v0` parser & byte-exact canonical encoder
# ---------------------------------------------------------------------------

def _parse_int_strict(text: str) -> int:
    if text == "-0":
        raise ZoneCanonError("NEGATIVE_ZERO", "negative zero '-0' is forbidden in zone-canon-v0")
    if len(text) > 40:
        raise ZoneCanonError("INT_TOKEN_TOO_LONG", f"integer token too long: {text[:24]}...")
    n = int(text)
    if abs(n) > ZONE_CANON_LIMIT:
        raise ZoneCanonError("INT_OUT_OF_RANGE", f"integer {n} exceeds |n| <= 2^53 - 1")
    return n


def _reject_float(text: str) -> Any:
    raise ZoneCanonError("FLOAT_FORBIDDEN", f"floating-point number {text!r} is forbidden in zone-canon-v0")


def _reject_constant(text: str) -> Any:
    raise ZoneCanonError("NON_JSON_CONSTANT", f"non-JSON constant {text!r} is forbidden")


def _pairs_no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ZoneCanonError("DUPLICATE_KEY", f"duplicate JSON object key {k!r}")
        out[k] = v
    return out


def parse_zone_canon_text(text: str) -> Any:
    """Strictly parse JSON text under zone-canon-v0 rules."""
    _req(isinstance(text, str) and bool(text.strip()), "EMPTY_JSON", "input must be non-empty UTF-8 JSON text")
    try:
        return json.loads(
            text,
            parse_int=_parse_int_strict,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_pairs_no_dup,
        )
    except ZoneCanonError:
        raise
    except Exception as exc:
        raise ZoneCanonError("INVALID_JSON", f"JSON syntax error: {exc}") from exc


def _escape_canon_string(s: str) -> str:
    """Encode string in raw UTF-8 escaping only quote, backslash, and code points < 0x20."""
    out: list[str] = ['"']
    for ch in s:
        cp = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif cp == 0x08:
            out.append("\\b")
        elif cp == 0x0C:
            out.append("\\f")
        elif cp == 0x0A:
            out.append("\\n")
        elif cp == 0x0D:
            out.append("\\r")
        elif cp == 0x09:
            out.append("\\t")
        elif cp < 0x20:
            out.append(f"\\u{cp:04x}")
        elif 0xD800 <= cp <= 0xDFFF:
            raise ZoneCanonError("LONE_SURROGATE", f"lone UTF-16 surrogate U+{cp:04X} is forbidden")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _encode_value(val: Any) -> str:
    if val is None:
        return "null"
    if type(val) is bool:
        return "true" if val else "false"
    if type(val) is int:
        if abs(val) > ZONE_CANON_LIMIT:
            raise ZoneCanonError("INT_OUT_OF_RANGE", f"integer {val} exceeds |n| <= 2^53 - 1")
        return str(val)
    if isinstance(val, float):
        raise ZoneCanonError("FLOAT_FORBIDDEN", f"float {val!r} is forbidden in zone-canon-v0")
    if isinstance(val, str):
        return _escape_canon_string(val)
    if isinstance(val, (list, tuple)):
        return "[" + ",".join(_encode_value(x) for x in val) + "]"
    if isinstance(val, Mapping):
        for k in val.keys():
            if not isinstance(k, str):
                raise ZoneCanonError("NON_STRING_KEY", f"object key must be str, got {type(k).__name__}")
        # Python str sort is exact Unicode code-point order (matching Rust char/str Ord!)
        items = sorted(val.items(), key=lambda kv: kv[0])
        return "{" + ",".join(f"{_escape_canon_string(k)}:{_encode_value(v)}" for k, v in items) + "}"
    raise ZoneCanonError("UNSUPPORTED_TYPE", f"unsupported value type {type(val).__name__}")


def encode_zone_canon_bytes(obj: Any) -> bytes:
    """Serialize a Python value into exact canonical UTF-8 bytes per zone-canon-v0."""
    return _encode_value(obj).encode("utf-8")


def canonicalize_zone_json_text(text: str) -> tuple[bytes, str]:
    """Parse strictly and return (canonical_utf8_bytes, lowercase_sha256_hex)."""
    obj = parse_zone_canon_text(text)
    raw = encode_zone_canon_bytes(obj)
    return raw, hashlib.sha256(raw).hexdigest()


def compute_zone_canon_id(manifest: Mapping[str, Any]) -> str:
    """Compute canonical `sha256:<hex>` manifest ID over body excluding `manifest_id`."""
    _req(isinstance(manifest, Mapping), "INVALID_MANIFEST", "manifest must be a JSON object")
    body = {k: v for k, v in manifest.items() if k != "manifest_id"}
    raw = encode_zone_canon_bytes(body)
    return "sha256:" + hashlib.sha256(raw).hexdigest()


# ---------------------------------------------------------------------------
# Aletheia-MDE Manifest & Multi-MDE Zone-Slot Router
# ---------------------------------------------------------------------------

def build_aletheia_mde_manifest(
    *,
    domain_mdes: Sequence[str] = ("siliquant-mde", "physics-mde", "formal-verification", "weft-eido"),
    scale_den_log2: int = DEFAULT_SCALE_DEN_LOG2,
) -> dict[str, Any]:
    """Construct the canonical float-free `aletheia-mde-manifest/v0.1` pinned via zone-canon-v0."""
    _req(type(scale_den_log2) is int and 4 <= scale_den_log2 <= 24, "INVALID_SCALE_LOG2", "scale_den_log2 must be int in [4, 24]")
    unit = 1 << scale_den_log2
    half = unit >> 1
    quarter = unit >> 2

    all_domains = tuple(dict.fromkeys(("aletheia", *domain_mdes)))
    for d in all_domains:
        _req(isinstance(d, str) and _SLUG_RE.match(d) is not None, "INVALID_DOMAIN_SLUG", f"invalid MDE domain slug {d!r}")

    def scales_for(active_map: Mapping[str, int]) -> dict[str, int]:
        return {d: int(active_map.get(d, 0)) for d in all_domains}

    zones = [
        {
            "zone": "tomography_verifier",
            "l1_bank_tag": 5,
            "file_patterns": ["verification/checks/*.py", "tests/*.py"],
            "protection_flags": {
                "protect_verifier_oracles": True,
                "protect_axioms": True,
                "protect_sha_digests": True,
                "forbid_bare_assert": True,
                "forbid_float_in_exact_math": True,
                "require_independent_verifier": True,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({"aletheia": unit, "formal-verification": unit}),
        },
        {
            "zone": "formal_proof",
            "l1_bank_tag": 3,
            "file_patterns": ["*.lean", "THEOREMS.md", "spec/*.md"],
            "protection_flags": {
                "protect_verifier_oracles": True,
                "protect_axioms": True,
                "protect_sha_digests": True,
                "forbid_bare_assert": True,
                "forbid_float_in_exact_math": True,
                "require_independent_verifier": True,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({"aletheia": unit, "formal-verification": unit}),
        },
        {
            "zone": "audit_ledger",
            "l1_bank_tag": 6,
            "file_patterns": ["verification/AUDIT_LOG.md", "verification/receipts/*.json"],
            "protection_flags": {
                "protect_verifier_oracles": True,
                "protect_axioms": True,
                "protect_sha_digests": True,
                "forbid_bare_assert": True,
                "forbid_float_in_exact_math": False,
                "require_independent_verifier": True,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({"aletheia": unit}),
        },
        {
            "zone": "condensed_packet",
            "l1_bank_tag": 4,
            "file_patterns": ["*.jsonl", "manifests/*.json", "schemas/*.json"],
            "protection_flags": {
                "protect_verifier_oracles": False,
                "protect_axioms": False,
                "protect_sha_digests": True,
                "forbid_bare_assert": False,
                "forbid_float_in_exact_math": True,
                "require_independent_verifier": False,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({}),
        },
        {
            "zone": "probe_code",
            "l1_bank_tag": 1,
            "file_patterns": ["probes/**/*.py", "synthesis/*.py"],
            "protection_flags": {
                "protect_verifier_oracles": False,
                "protect_axioms": False,
                "protect_sha_digests": True,
                "forbid_bare_assert": True,
                "forbid_float_in_exact_math": False,
                "require_independent_verifier": True,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({
                "aletheia": half,
                "siliquant-mde": unit,
                "physics-mde": unit,
                "formal-verification": half,
            }),
        },
        {
            "zone": "portal_map",
            "l1_bank_tag": 7,
            "file_patterns": ["cartography/frontier_portals.md", "cartography/*.md"],
            "protection_flags": {
                "protect_verifier_oracles": False,
                "protect_axioms": False,
                "protect_sha_digests": True,
                "forbid_bare_assert": False,
                "forbid_float_in_exact_math": False,
                "require_independent_verifier": False,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({
                "aletheia": unit,
                "siliquant-mde": half,
                "physics-mde": half,
            }),
        },
        {
            "zone": "ui_module",
            "l1_bank_tag": 2,
            "file_patterns": ["*.tsx", "*.jsx", "*.html", "*.css"],
            "protection_flags": {
                "protect_verifier_oracles": False,
                "protect_axioms": False,
                "protect_sha_digests": True,
                "forbid_bare_assert": False,
                "forbid_float_in_exact_math": False,
                "require_independent_verifier": False,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({"weft-eido": unit, "aletheia": quarter}),
        },
        {
            "zone": "prose",
            "l1_bank_tag": 0,
            "file_patterns": ["README.md", "docs/*.md"],
            "protection_flags": {
                "protect_verifier_oracles": False,
                "protect_axioms": False,
                "protect_sha_digests": True,
                "forbid_bare_assert": False,
                "forbid_float_in_exact_math": False,
                "require_independent_verifier": False,
                "respect_data_eido_skip": True,
                "allow_weight_oracle_compilation": False,
            },
            "scale_den_log2": scale_den_log2,
            "scales_num": scales_for({"aletheia": half}),
        },
    ]

    manifest: dict[str, Any] = {
        "schema": ALETHEIA_MDE_SCHEMA,
        "canon_rule": "zone-canon-v0",
        "mde_id": "aletheia-mde",
        "version": "0.1.0",
        "plane1_authoritative": True,
        "plane2_oracle_compilation_forbidden": True,
        "hard_vetoes": [
            "VETO_1_NO_OPAQUE_DELTAS",
            "VETO_2_NO_AUTO_CONTESTED_RESOLUTION",
            "VETO_3_NO_CLOSED_WEIGHT_INJECTION",
            "VETO_4_VENDOR_NAMESPACE_FIRST",
            "VETO_5_PLANE1_AUTHORITY_ONLY",
        ],
        "five_laws": [
            "L1_ACTIVE_PORTAL_KEEPER",
            "L2_STEELMAN_BEFORE_FALSIFY",
            "L3_ADVERSARIAL_MULTI_BASIS_TOMOGRAPHY",
            "L4_HONEST_NOVELTY_AND_SCOPE",
            "L5_EXACT_OPERATOR_TRANSFER",
        ],
        "oracle_classes": ["exact", "sampled", "anchor"],
        "r4_modes": ["-I -B", "-I -O -B", "-I -B -W error"],
        "domains": list(all_domains),
        "precedence_order": list(ALETHEIA_ZONES),
        "zones": zones,
    }
    manifest["manifest_id"] = compute_zone_canon_id(manifest)
    return manifest


def verify_aletheia_mde_manifest(manifest: Mapping[str, Any]) -> tuple[str, dict[str, dict[str, Any]]]:
    """Fail-closed verifier for `aletheia-mde-manifest/v0.1` pinned with `zone-canon-v0`."""
    _req(isinstance(manifest, Mapping), "INVALID_MANIFEST", "manifest must be a JSON object")
    _req(manifest.get("schema") == ALETHEIA_MDE_SCHEMA, "INVALID_SCHEMA", f"expected {ALETHEIA_MDE_SCHEMA}")
    _req(manifest.get("canon_rule") == "zone-canon-v0", "INVALID_CANON_RULE", "canon_rule must be 'zone-canon-v0'")
    _req(manifest.get("plane1_authoritative") is True, "PLANE1_NOT_AUTHORITATIVE", "plane1_authoritative must be true")
    _req(
        manifest.get("plane2_oracle_compilation_forbidden") is True,
        "ORACLE_IN_WEIGHTS_FORBIDDEN",
        "plane2_oracle_compilation_forbidden must be true (Hard Veto #1/#3/#5 + Law 3)",
    )

    stored_id = manifest.get("manifest_id")
    _req(
        isinstance(stored_id, str) and _SHA256_PREF_RE.match(stored_id) is not None,
        "INVALID_MANIFEST_ID",
        f"invalid manifest_id: {stored_id!r}",
    )
    computed_id = compute_zone_canon_id(manifest)
    _req(
        hmac.compare_digest(stored_id, computed_id),
        "MANIFEST_ID_DRIFT",
        f"stored {stored_id} != computed {computed_id}",
    )

    domains = manifest.get("domains")
    _req(isinstance(domains, list) and "aletheia" in domains, "MISSING_ALETHEIA_DOMAIN", "domains must include 'aletheia'")
    domain_set = set(domains)

    raw_zones = manifest.get("zones")
    _req(isinstance(raw_zones, list) and len(raw_zones) > 0, "MISSING_ZONES", "zones must be a non-empty list")

    zone_map: dict[str, dict[str, Any]] = {}
    for entry in raw_zones:
        _req(isinstance(entry, Mapping), "INVALID_ZONE_ENTRY", "zone entry must be an object")
        zname = entry.get("zone")
        _req(isinstance(zname, str) and zname in ALETHEIA_ZONES, "UNKNOWN_ZONE", f"unknown zone {zname!r}")
        _req(zname not in zone_map, "DUPLICATE_ZONE", f"duplicate zone {zname!r}")

        tag = entry.get("l1_bank_tag")
        _req(type(tag) is int and tag >= 0, "INVALID_BANK_TAG", f"zone {zname}: l1_bank_tag must be non-negative int")

        log2 = entry.get("scale_den_log2")
        _req(type(log2) is int and 1 <= log2 <= 24, "INVALID_SCALE_LOG2", f"zone {zname}: bad scale_den_log2")
        snum = entry.get("scales_num")
        _req(isinstance(snum, Mapping), "INVALID_SCALES", f"zone {zname}: scales_num must be object")
        for dk, dv in snum.items():
            _req(dk in domain_set, "UNKNOWN_SCALE_DOMAIN", f"zone {zname}: unknown domain {dk!r}")
            _req(type(dv) is int and 0 <= dv <= (1 << log2), "INVALID_SCALE_NUM", f"zone {zname}.{dk}: scale out of [0, 2^{log2}]")

        flags = entry.get("protection_flags")
        _req(isinstance(flags, Mapping), "INVALID_FLAGS", f"zone {zname}: protection_flags must be object")
        for fk, fv in flags.items():
            _req(type(fv) is bool, "INVALID_FLAG_TYPE", f"zone {zname}.{fk}: protection flag must be bool")
        _req(
            flags.get("allow_weight_oracle_compilation") is False,
            "ORACLE_COMPILATION_ENABLED",
            f"zone {zname}: allow_weight_oracle_compilation must be false",
        )
        zone_map[zname] = dict(entry)

    return stored_id, zone_map


@dataclass(frozen=True)
class SlotRouteDecision:
    manifest_id: str
    zone: str
    l1_bank_tag: int
    scale_den_log2: int
    active_scales_num: dict[str, int]
    protection_flags: dict[str, bool]
    rationale: str


def route_mde_slot(
    manifest: Mapping[str, Any],
    *,
    zone: str,
    active_domains: Sequence[str],
    contains_exact_claims: bool = False,
    data_eido_skip_marked: bool = False,
    plane1_precedence_override: str | None = None,
) -> SlotRouteDecision:
    """
    Deterministic multi-MDE slot router enforcing L5 zone pinning + Hard Veto #2.

    Resolves cross-MDE hazards mechanically:
      - In `probe_code` with BOTH exact verifier/aletheia AND float64 `weft-eido` active,
        refuses to auto-merge unless Plane 1 human precedence explicitly picks the specialist!
      - In `condensed_packet` carrying exact/formal claims without `data-eido-skip`,
        halts fail-closed with ContestedPreferenceError (Hazard 7 from siliconcordat/exo)!
    """
    manifest_id, zone_map = verify_aletheia_mde_manifest(manifest)
    _req(zone in zone_map, "UNKNOWN_ZONE", f"zone {zone!r} not in manifest")
    declared = set(manifest["domains"])
    for d in active_domains:
        _req(d in declared, "UNKNOWN_DOMAIN", f"active domain {d!r} not declared in manifest")

    rule = zone_map[zone]
    active_set = set(active_domains)
    log2 = int(rule["scale_den_log2"])
    unit = 1 << log2
    base_scales = {d: int(rule["scales_num"].get(d, 0)) for d in active_domains}
    flags = dict(rule["protection_flags"])

    # Hard Veto #2 Hazard A: exact verification (`aletheia` or `formal-verification`) vs float `weft-eido` in `probe_code`
    if zone == "probe_code" and "weft-eido" in active_set and (
        "aletheia" in active_set or "formal-verification" in active_set
    ):
        exact_dom = "formal-verification" if "formal-verification" in active_set else "aletheia"
        if plane1_precedence_override not in (exact_dom, "weft-eido"):
            raise ContestedPreferenceError(
                conflict_key="probe_code_exact_vs_ui",
                domains=(exact_dom, "weft-eido"),
                zone=zone,
                detail="ambiguous probe_code slot mixes exact-rational verification with float64 weft-eido without Plane 1 precedence",
            )
        winner = plane1_precedence_override
        loser = "weft-eido" if winner == exact_dom else exact_dom
        base_scales[winner] = unit
        base_scales[loser] = 0
        rationale = f"zone '{zone}': Plane 1 precedence override selected '{winner}', muted '{loser}'"
    # Hard Veto #2 Hazard B: condensing exact/formal claims without `data-eido-skip`
    elif zone == "condensed_packet" and contains_exact_claims and not data_eido_skip_marked:
        raise ContestedPreferenceError(
            conflict_key="condense_exact_claims",
            domains=("aletheia", "weft-eido"),
            zone=zone,
            detail="exact/formal claims cannot be condensed without explicit data-eido-skip marker",
        )
    else:
        rationale = f"zone '{zone}' (l1_bank_tag={rule['l1_bank_tag']}): routed from verified zone-canon-v0 manifest"

    return SlotRouteDecision(
        manifest_id=manifest_id,
        zone=zone,
        l1_bank_tag=int(rule["l1_bank_tag"]),
        scale_den_log2=log2,
        active_scales_num=base_scales,
        protection_flags=flags,
        rationale=rationale,
    )
