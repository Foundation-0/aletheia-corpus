#!/usr/bin/env python3
"""Track S22a (AUDIT-122A) CLI Audit Runner for perfect_quasi_modular_oracle.py.

Modes (mutually exclusive):
  --standalone --json   Emit canonical zero-float certificate JSON to stdout
  --write [PATH]        Write canonical certificate JSON safely (default local path)
  --check PATH          Strictly verify an existing certificate JSON file (fail-closed)

100% pure Python 3 stdlib, zero floats, zero bare asserts.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import perfect_quasi_modular_oracle as oracle  # noqa: E402

DEFAULT_CERT_PATH = HERE / "perfect_quasi_modular_certificate.json"


def validate_cli_argv(raw_argv: Any) -> list[str]:
    if type(raw_argv) is not list:
        raise oracle.PerfectModularError("INVALID_ARGV_TYPE", "argv must be exact list[str]")
    out: list[str] = []
    for idx, item in enumerate(raw_argv):
        out.append(oracle.require_str(item, f"argv[{idx}]"))
    return out


def _parse_args(argv: list[str]) -> tuple[str, Path]:
    mode: str | None = None
    target: Path = DEFAULT_CERT_PATH
    want_json = False
    i = 0
    n = len(argv)
    while i < n:
        tok = argv[i]
        if tok == "--standalone":
            if mode is not None:
                raise oracle.PerfectModularError("CONFLICTING_CLI_MODES", "Multiple modes specified")
            mode = "standalone"
            i += 1
        elif tok == "--json":
            want_json = True
            i += 1
        elif tok == "--write":
            if mode is not None:
                raise oracle.PerfectModularError("CONFLICTING_CLI_MODES", "Multiple modes specified")
            mode = "write"
            if i + 1 < n and not argv[i + 1].startswith("--"):
                target = Path(argv[i + 1])
                i += 2
            else:
                i += 1
        elif tok == "--check":
            if mode is not None:
                raise oracle.PerfectModularError("CONFLICTING_CLI_MODES", "Multiple modes specified")
            if i + 1 >= n:
                raise oracle.PerfectModularError("MISSING_CHECK_PATH", "--check requires a path")
            mode = "check"
            target = Path(argv[i + 1])
            i += 2
        else:
            raise oracle.PerfectModularError("UNKNOWN_CLI_ARG", f"Unknown CLI argument: {tok}")

    if mode is None:
        raise oracle.PerfectModularError("MISSING_CLI_MODE", "Specify --standalone, --write, or --check")
    if mode == "standalone" and not want_json:
        raise oracle.PerfectModularError("STANDALONE_REQUIRES_JSON", "--standalone requires --json")
    return mode, target


def main(raw_argv: list[str] | None = None) -> int:
    try:
        argv = validate_cli_argv(sys.argv[1:] if raw_argv is None else raw_argv)
        mode, target = _parse_args(argv)
        if mode == "standalone":
            cert = oracle.build_certificate()
            sys.stdout.write(oracle.canonical_json_bytes(cert).decode("utf-8") + "\n")
            return 0
        if mode == "write":
            cert = oracle.build_certificate()
            payload_text = oracle.canonical_json_bytes(cert).decode("utf-8") + "\n"
            oracle.write_regular_utf8_file(target, payload_text)
            out = {
                "status": "WROTE",
                "payload_sha256": cert["payload_sha256"],
                "certificate_sha256": cert["certificate_sha256"],
            }
            sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
            return 0
        res = oracle.verify_certificate_file(target)
        sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
        return 0
    except oracle.PerfectModularError as exc:
        err = {"status": "FAIL", "code": exc.code, "error": exc.detail}
        sys.stderr.write(json.dumps(err, sort_keys=True, separators=(",", ":")) + "\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
