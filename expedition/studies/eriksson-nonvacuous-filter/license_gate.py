"""Fail-closed SPDX MIT / Apache-2.0 license gate for Lean 4 theorem harvesting.

Zero external dependencies, zero bare ``assert`` statements (safe under ``-O``),
zero floats in audit ratios (exact ``Fraction`` numerators/denominators).

Enforces strict fail-closed permissive licensing:
  - ONLY explicitly ``MIT`` or ``Apache-2.0`` public repositories are admitted.
  - Hard-rejects ``license: null``, ``NOASSERTION``, ``AGPL-*``, ``GPL-*``,
    ``LGPL-*``, ``CC-BY-SA-*``, ``CC-BY-*``, private repos, and explicitly
    quarantined repositories (including ``jbrukh/thomasse-path-conjecture``
    and known ``AGPL-3.0``-under-``NOASSERTION`` repos).
  - Performs belt-and-suspenders verification on repository ``LICENSE`` file
    text and per-file ``SPDX-License-Identifier`` headers before ingestion.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Any


ALLOWED_SPDX: frozenset[str] = frozenset({"MIT", "Apache-2.0"})
ALLOWED_GH_KEYS: dict[str, str] = {
    "MIT": "mit",
    "Apache-2.0": "apache-2.0",
}

# Known copyleft repos whose GitHub API `spdx_id` reports `NOASSERTION` due to
# multi-file or custom AGPL-3.0 headers (audited in Portal 395 / 433 / 534).
KNOWN_NOASSERTION_AGPL_REPOS: frozenset[str] = frozenset(
    {
        "lluiseriksson/lean-os-positivity",
        "lluiseriksson/ym-mass-gap-lean-verification",
        "lluiseriksson/rooted-tree-catalan-closure",
        "lluiseriksson/lean-rooted-tree-polymer-expansion",
        "arr-research/arr-research.github.io",
    }
)

# Explicit zero-copy quarantined repositories (fail-closed regardless of metadata).
EXPLICIT_QUARANTINE_REPOS: frozenset[str] = frozenset(
    {
        "jbrukh/thomasse-path-conjecture",
        "jbrukh/dense-case-snc",
        "lluiseriksson/THE-ERIKSSON-PROGRAMME",
        "lluiseriksson/ym-audit",
        "lluiseriksson/riemann-prime-resolvent",
        "lluiseriksson/airr-science-index",
        "lluiseriksson/ym-d4-zero-margin-osrp-m34-8p8x-direct-1p22e5-su17dk-bbg0605-L10-mc",
        *KNOWN_NOASSERTION_AGPL_REPOS,
    }
)

_COPYLEFT_PREFIXES: tuple[str, ...] = (
    "AGPL",
    "GPL",
    "LGPL",
    "EUPL",
    "OSL",
    "SSPL",
    "CC-BY-SA",
    "CC-BY-NC",
)

_FORBIDDEN_LICENSE_TEXT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("AGPL_TEXT", re.compile(r"GNU\s+AFFERO\s+GENERAL\s+PUBLIC\s+LICENSE", re.IGNORECASE)),
    ("GPL_TEXT", re.compile(r"GNU\s+GENERAL\s+PUBLIC\s+LICENSE", re.IGNORECASE)),
    ("LGPL_TEXT", re.compile(r"GNU\s+LESSER\s+GENERAL\s+PUBLIC\s+LICENSE", re.IGNORECASE)),
    ("CC_BY_SA_TEXT", re.compile(r"Attribution-ShareAlike|CC\s+BY-SA", re.IGNORECASE)),
    ("CC_BY_NC_TEXT", re.compile(r"NonCommercial|CC\s+BY-NC", re.IGNORECASE)),
)

_MIT_TEXT_MARKERS: tuple[re.Pattern[str], ...] = (
    re.compile(r"Permission\s+is\s+hereby\s+granted,\s+free\s+of\s+charge", re.IGNORECASE),
    re.compile(r"without\s+restriction,\s+including\s+without\s+limitation", re.IGNORECASE),
)

_APACHE2_TEXT_MARKERS: tuple[re.Pattern[str], ...] = (
    re.compile(r"Apache\s+License", re.IGNORECASE),
    re.compile(r"Version\s+2\.0,\s+January\s+2004", re.IGNORECASE),
)

_SPDX_HEADER_RE = re.compile(r"SPDX-License-Identifier:\s*([A-Za-z0-9.+-]+)")


class LicenseGateError(Exception):
    """Fail-closed license violation carrying a stable machine code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require_license_ok(cond: bool, code: str, detail: str) -> None:
    """Runtime invariant check that cannot be stripped by ``python3 -O``."""
    if not cond:
        raise LicenseGateError(code, detail)


def format_exact_fraction(num: int, den: int) -> str:
    """Return canonical exact rational string ``p/q`` (or ``0/1`` if ``den == 0``)."""
    require_license_ok(type(num) is int and type(den) is int, "ERR_TYPE", "num/den must be exact int")
    if den <= 0:
        return "0/1"
    frac = Fraction(num, den)
    return f"{frac.numerator}/{frac.denominator}"


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hex SHA-256 of bytes."""
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 JSON encoding with sorted keys and LF terminator."""
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("utf-8")


def _extract_full_name(repo: dict[str, Any]) -> str:
    full_name = repo.get("full_name")
    if isinstance(full_name, str) and full_name.strip():
        return full_name.strip()
    owner = repo.get("owner")
    owner_login = owner.get("login", "") if isinstance(owner, dict) else ""
    name = repo.get("name", "")
    if owner_login and name:
        return f"{owner_login}/{name}"
    return str(name).strip()


def evaluate_repo_license(repo: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed evaluation of a single GitHub repository metadata object.

    Returns a deterministic audit dictionary with ``decision`` in
    ``{"ALLOW", "REJECT"}``, ``reason_code``, ``spdx_id``, ``full_name``,
    and ``is_known_agpl`` telemetry.
    """
    require_license_ok(isinstance(repo, dict), "ERR_REPO_TYPE", "repo metadata must be dict")
    full_name = _extract_full_name(repo)
    name = str(repo.get("name", "") or full_name.split("/")[-1])
    full_lower = full_name.lower()

    is_private = bool(repo.get("private", False))
    visibility = str(repo.get("visibility", "public") or "public").lower()
    lic_obj = repo.get("license")
    spdx_raw: str | None = None
    key_raw: str | None = None
    if isinstance(lic_obj, dict):
        s_val = lic_obj.get("spdx_id")
        k_val = lic_obj.get("key")
        spdx_raw = s_val.strip() if isinstance(s_val, str) and s_val.strip() else None
        key_raw = k_val.strip().lower() if isinstance(k_val, str) and k_val.strip() else None
    elif isinstance(lic_obj, str) and lic_obj.strip():
        spdx_raw = lic_obj.strip()

    quarantine_lower = {q.lower() for q in EXPLICIT_QUARANTINE_REPOS}
    agpl_noassert_lower = {q.lower() for q in KNOWN_NOASSERTION_AGPL_REPOS}
    spdx_upper = (spdx_raw or "").upper()
    is_copyleft_spdx = any(spdx_upper.startswith(pref) for pref in _COPYLEFT_PREFIXES)
    is_known_agpl = is_copyleft_spdx and "AGPL" in spdx_upper or (full_lower in agpl_noassert_lower)

    base_record = {
        "full_name": full_name,
        "name": name,
        "spdx_id": spdx_raw,
        "license_key": key_raw,
        "private": is_private,
        "visibility": visibility,
        "language": repo.get("language"),
        "default_branch": repo.get("default_branch"),
        "pushed_at": repo.get("pushed_at"),
        "created_at": repo.get("created_at"),
        "is_known_agpl": is_known_agpl,
    }

    if is_private or visibility != "public":
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_PRIVATE_REPO"}

    if spdx_raw is None:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_NULL_QUARANTINED"}

    if is_copyleft_spdx:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_COPYLEFT_REJECTED"}

    if full_lower in agpl_noassert_lower:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_NOASSERTION_AGPL_REJECTED"}

    if spdx_upper == "NOASSERTION" or key_raw == "other":
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_NOASSERTION_REJECTED"}

    if full_lower in quarantine_lower:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_QUARANTINED_REPO"}

    if spdx_raw not in ALLOWED_SPDX:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_DISALLOWED_SPDX"}

    expected_key = ALLOWED_GH_KEYS[spdx_raw]
    if key_raw is not None and key_raw != expected_key:
        return {**base_record, "decision": "REJECT", "reason_code": "LICENSE_KEY_SPDX_MISMATCH"}

    return {**base_record, "decision": "ALLOW", "reason_code": "ALLOW_PERMISSIVE_SPDX"}


def verify_license_file_text(license_text: str, declared_spdx: str) -> dict[str, Any]:
    """Belt-and-suspenders verification of a repository's actual LICENSE file text."""
    require_license_ok(type(license_text) is str, "ERR_TYPE", "license_text must be str")
    require_license_ok(
        declared_spdx in ALLOWED_SPDX,
        "LICENSE_DISALLOWED_SPDX",
        f"declared_spdx={declared_spdx!r} not in {sorted(ALLOWED_SPDX)}",
    )
    stripped = license_text.strip()
    if not stripped:
        raise LicenseGateError("LICENSE_FILE_EMPTY", "LICENSE file is empty")

    for tag, pat in _FORBIDDEN_LICENSE_TEXT_PATTERNS:
        if pat.search(stripped) is not None:
            raise LicenseGateError(
                "LICENSE_FILE_COPYLEFT_CONTAMINATED",
                f"Forbidden copyleft/NC clause ({tag}) detected in LICENSE text",
            )

    if declared_spdx == "MIT":
        matched = all(pat.search(stripped) is not None for pat in _MIT_TEXT_MARKERS)
        require_license_ok(
            matched,
            "LICENSE_FILE_TEXT_MISMATCH",
            "MIT LICENSE file missing standard MIT grant clauses",
        )
    elif declared_spdx == "Apache-2.0":
        matched = all(pat.search(stripped) is not None for pat in _APACHE2_TEXT_MARKERS)
        require_license_ok(
            matched,
            "LICENSE_FILE_TEXT_MISMATCH",
            "Apache-2.0 LICENSE file missing standard Apache 2.0 header",
        )

    return {
        "verified": True,
        "declared_spdx": declared_spdx,
        "license_sha256": sha256_bytes(license_text.encode("utf-8")),
    }


def verify_source_spdx_header(source_text: str, declared_spdx: str) -> str:
    """Validate optional per-file ``SPDX-License-Identifier`` headers inside a Lean file."""
    require_license_ok(
        declared_spdx in ALLOWED_SPDX,
        "LICENSE_DISALLOWED_SPDX",
        f"declared_spdx={declared_spdx!r} not allowed",
    )
    found = [m.group(1).strip() for m in _SPDX_HEADER_RE.finditer(source_text)]
    if not found:
        return declared_spdx
    for spdx in found:
        if spdx not in ALLOWED_SPDX:
            raise LicenseGateError(
                "LICENSE_FILE_SPDX_MISMATCH",
                f"Per-file SPDX header {spdx!r} outside allowed {sorted(ALLOWED_SPDX)}",
            )
    uniq = sorted(set(found))
    return uniq[0] if len(uniq) == 1 else declared_spdx


def audit_github_repo_manifest(repos: list[dict[str, Any]]) -> dict[str, Any]:
    """Audit an entire GitHub repository manifest under the fail-closed license gate."""
    require_license_ok(isinstance(repos, list), "ERR_MANIFEST_TYPE", "repos must be a list")

    records: list[dict[str, Any]] = []
    decision_counts: Counter[str] = Counter()
    reason_counts: Counter[str] = Counter()
    allowed_spdx_counts: Counter[str] = Counter()
    agpl_blocked: list[str] = []
    null_blocked: list[str] = []
    noassertion_blocked: list[str] = []
    allowed_repos: list[str] = []

    seen_names: set[str] = set()
    for repo in repos:
        res = evaluate_repo_license(repo)
        fn = res["full_name"]
        require_license_ok(fn not in seen_names, "ERR_DUPLICATE_REPO", f"Duplicate repo {fn!r}")
        seen_names.add(fn)
        records.append(res)
        decision_counts[res["decision"]] += 1
        reason_counts[res["reason_code"]] += 1
        if res["decision"] == "ALLOW":
            allowed_spdx_counts[str(res["spdx_id"])] += 1
            allowed_repos.append(fn)
        else:
            if res["is_known_agpl"]:
                agpl_blocked.append(fn)
            if res["reason_code"] == "LICENSE_NULL_QUARANTINED":
                null_blocked.append(fn)
            if res["reason_code"] in ("LICENSE_NOASSERTION_REJECTED", "LICENSE_NOASSERTION_AGPL_REJECTED"):
                noassertion_blocked.append(fn)

    total = len(records)
    allowed_n = decision_counts["ALLOW"]
    rejected_n = decision_counts["REJECT"]

    summary = {
        "gate_version": "1.0.0",
        "policy": "FAIL_CLOSED_MIT_APACHE_2_0_ONLY",
        "allowed_spdx_allowlist": sorted(ALLOWED_SPDX),
        "total_repos": total,
        "allowed_count": allowed_n,
        "rejected_count": rejected_n,
        "allow_rate_exact": format_exact_fraction(allowed_n, total),
        "reject_rate_exact": format_exact_fraction(rejected_n, total),
        "allowed_by_spdx": dict(sorted(allowed_spdx_counts.items())),
        "rejected_by_reason": {
            k: {
                "count": v,
                "fraction_of_total": format_exact_fraction(v, total),
            }
            for k, v in sorted(reason_counts.items())
            if k != "ALLOW_PERMISSIVE_SPDX"
        },
        "total_agpl_blocked": len(agpl_blocked),
        "agpl_blocked_repos": sorted(agpl_blocked),
        "null_blocked_count": len(null_blocked),
        "null_blocked_repos": sorted(null_blocked),
        "noassertion_blocked_count": len(noassertion_blocked),
        "noassertion_blocked_repos": sorted(noassertion_blocked),
        "allowed_repos": sorted(allowed_repos),
        "records": sorted(records, key=lambda r: r["full_name"].lower()),
    }
    return summary


def audit_manifest_file(manifest_path: Path, output_path: Path | None = None) -> dict[str, Any]:
    """Load a JSON GitHub repo manifest, run the fail-closed gate, and optionally write sealed JSON."""
    raw = manifest_path.read_bytes()
    manifest_sha = sha256_bytes(raw)
    repos = json.loads(raw.decode("utf-8"))
    summary = audit_github_repo_manifest(repos)
    summary["source_manifest_name"] = manifest_path.name
    summary["source_manifest_sha256"] = manifest_sha
    payload_bytes = canonical_json_bytes(summary)
    summary["audit_payload_sha256"] = sha256_bytes(payload_bytes)
    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_bytes(canonical_json_bytes(summary))
    return summary


if __name__ == "__main__":
    import sys

    if len(sys.argv) < 2:
        raise SystemExit("Usage: license_gate.py <all_repos.json> [output_audit.json]")
    in_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2]) if len(sys.argv) >= 3 else None
    result = audit_manifest_file(in_path, out_path)
    compact = {
        "total_repos": result["total_repos"],
        "allowed_count": result["allowed_count"],
        "rejected_count": result["rejected_count"],
        "allow_rate_exact": result["allow_rate_exact"],
        "reject_rate_exact": result["reject_rate_exact"],
        "allowed_by_spdx": result["allowed_by_spdx"],
        "rejected_by_reason": result["rejected_by_reason"],
        "total_agpl_blocked": result["total_agpl_blocked"],
        "null_blocked_count": result["null_blocked_count"],
        "noassertion_blocked_count": result["noassertion_blocked_count"],
        "audit_payload_sha256": result["audit_payload_sha256"],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))
