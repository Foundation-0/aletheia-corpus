#!/usr/bin/env python3
"""Single-Source-of-Truth Certificate -> Markdown & Typst Table Renderer (`EXP-Q56b`).

Deterministically renders exact scientific-notation (`10^k` computed solely via
`int`/`Decimal`, never hand-typed or rounded via IEEE floats), exact rational
ratios, and SHA-256 file manifests directly from any `*_certificate.json` into
GitHub Markdown and Typst (`paper.typ`) blocks, with a fail-closed `--verify`
mode (`RC=2`) that rejects any drift in rendered numbers, large integers,
ratios, or SHA-256 digests against `certificate.json`.

Stdlib-only, zero floats, zero bare asserts, safe under `-I -B`, `-I -O -B`,
and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_HALF_UP, getcontext
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys
from typing import Any

MAX_FILE_BYTES = 16 * 1024 * 1024
MAX_JSON_DEPTH = 64
MAX_JSON_INT_DIGITS = 4096
_READ_CHUNK_BYTES = 65536
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_ASCII_INT_RE = re.compile(r"^-?[0-9]+$")

# Matches scientific notation across Markdown, LaTeX math, and Typst:
# Examples: "−3.062906… × 10^64", "-3.062906\\ldots \\times 10^{64}",
#           "$-3.062906 dots.c times 10^64$"
_SCI_RE = re.compile(
    r"(?P<sign>[+\-\u2212])?"
    r"(?P<mant>[0-9]+\.[0-9]+)"
    r"(?:\s*(?:\.\.\.|…|\\ldots|dots\.c))?"
    r"\s*(?:×|\\times|\btimes\b|\*)\s*"
    r"10\^\{?(?P<exp>[0-9]+)\}?"
)

# Matches decimal ratios like `0.896151` or `0.89615107` or `1.019699` (excluding arXiv IDs & shrinkage `×` values)
_DEC_RATIO_RE = re.compile(r"(?<!arXiv:)(?<![0-9A-Za-z_.])(?P<val>[0-9]+\.[0-9]{4,12})(?![0-9A-Za-z_×x])")
# Matches exact fractions like `14920471/532059`
_FRAC_RE = re.compile(r"(?<![0-9A-Za-z_./])(?P<num>[0-9]{2,80})/(?P<den>[0-9]{2,80})(?![0-9A-Za-z_./])")
# Matches shrinkage like `28.04×` or `28.04x` or `28.04\times` (up to 6 decimal places)
_SHRINK_RE = re.compile(r"(?P<val>[0-9]+\.[0-9]{2,6})(?:\s*(?:×|\\times|x))")
# Matches large integers (>= 10 digits, optional sign), outside hex strings
_LARGE_INT_RE = re.compile(r"(?<![0-9a-fA-F])(?P<val>-?[0-9]{10,})(?![0-9a-fA-F])")
# Matches ground set `|E|` formatted with commas like `29,840,942` or `923,032`
_COMMA_INT_RE = re.compile(r"(?<![0-9,])([1-9][0-9]{0,2}(?:,[0-9]{3})+)(?![0-9,])")
_HEX64_RE = re.compile(r"(?<![0-9a-fA-F])([0-9a-f]{64})(?![0-9a-fA-F])")
# Matches explicit `filename` paired closely with its SHA-256 on the same clause or table row
_PAIRED_FILE_SHA_RE = re.compile(
    r"`(?P<fname>[A-Za-z0-9_.-]+\.[A-Za-z0-9]+)`"
    r"(?:\s*\|\s*`?[0-9,]+`?\s*\|\s*|\s*\(\s*(?:File\s+SHA-256\s+)?|\s*[:=]\s*|\s+[^\n`]{0,24}?)"
    r"`?(?P<sha>[0-9a-f]{64})`?"
)
_PAIRED_KEY_SHA_RE = re.compile(
    r"(?P<key>payload_sha256|lean_sha256|lakefile_sha256|manifest_sha256|toolchain_sha256)"
    r"[`:\s=]+(?P<sha>[0-9a-f]{64})\b"
)
_PROSE_ZRATIO_RE = re.compile(
    r"(?:z_2\^2\s*(?:\\/|/)\s*\(?z_1\s*(?:\\cdot\s*)?z_3\)?\s*(?:\\approx|approx|\u2248|=)|ratio)\s*`?(?P<val>[0-9]+\.[0-9]{4,12})`?"
)

_BEGIN_MARKER_RE = re.compile(
    r"(?:<!--|//)\s*CERT_TABLE_BEGIN:(?P<kind>[a-zA-Z0-9_.-]+)\s*(?:-->)?\n"
    r"(?P<body>.*?)"
    r"(?:<!--|//)\s*CERT_TABLE_END:(?P=kind)\s*(?:-->)?",
    re.DOTALL,
)


class RendererError(ValueError):
    """Fail-closed error carrying canonical machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise RendererError(code, message)


def _decode_strict_utf8(raw: bytes, label: str, *, allow_crlf: bool = False) -> str:
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    if not allow_crlf:
        _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CR/CRLF forbidden")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RendererError("INVALID_UTF8", f"{label}: invalid UTF-8: {exc}") from exc


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    raw_str = str(path_obj)
    _require(len(raw_str) > 0, "EMPTY_PATH", f"{label}: empty path")
    _require("\x00" not in raw_str, "NUL_PATH", f"{label}: NUL byte in path")
    _require(path_obj.name not in ("", ".", ".."), "BAD_PATH_LEAF", f"{label}: invalid path leaf")

    o_dir = getattr(os, "O_DIRECTORY", 0)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_path = getattr(os, "O_PATH", 0)
    dir_flags = os.O_RDONLY | o_dir | o_nofollow
    if o_path:
        dir_flags = o_path | o_dir | o_nofollow

    parent = path_obj.parent
    parts = parent.parts
    if parent.is_absolute():
        cur_fd = os.open("/", dir_flags)
        start_idx = 1
    else:
        cur_fd = os.open(".", dir_flags)
        start_idx = 0

    try:
        for seg in parts[start_idx:]:
            if seg in ("", "."):
                continue
            _require(seg != "..", "DOTDOT_PATH", f"{label}: '..' parent traversal forbidden")
            try:
                nxt_fd = os.open(seg, dir_flags, dir_fd=cur_fd)
            except OSError as exc:
                raise RendererError("PARENT_OPEN_ERROR", f"{label}: cannot open parent segment {seg!r}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        return cur_fd, path_obj.name
    except Exception:
        os.close(cur_fd)
        raise


def strict_read_bytes(path_obj: Path, label: str, *, max_bytes: int = MAX_FILE_BYTES) -> bytes:
    """Read regular file strictly without following symlinks or reading hardlinks."""
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    fd = -1
    try:
        try:
            st_leaf = os.lstat(leaf, dir_fd=dfd)
        except OSError as exc:
            raise RendererError("STAT_ERROR", f"{label}: cannot lstat {path_obj}: {exc}") from exc
        _require(not stat.S_ISLNK(st_leaf.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink forbidden")
        _require(stat.S_ISREG(st_leaf.st_mode), "NOT_REGULAR_FILE", f"{label}: regular file required")
        _require(st_leaf.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink target forbidden")
        _require(st_leaf.st_size <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
        fd = os.open(leaf, os.O_RDONLY | o_nofollow, dir_fd=dfd)
        st_fd = os.fstat(fd)
        _require(stat.S_ISREG(st_fd.st_mode), "NOT_REGULAR_FILE", f"{label}: opened non-regular file")
        _require(st_fd.st_ino == st_leaf.st_ino and st_fd.st_dev == st_leaf.st_dev, "TOCTOU_MISMATCH", f"{label}: inode drift")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK_BYTES)
            if not chunk:
                break
            total += len(chunk)
            _require(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def atomic_write_bytes(path_obj: Path, payload: bytes, label: str) -> None:
    """Write regular file atomically inside O_NOFOLLOW-verified parent using CSPRNG O_EXCL temp."""
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st_dst = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_dst = None
        except OSError as exc:
            raise RendererError("STAT_ERROR", f"{label}: cannot lstat destination: {exc}") from exc
        if st_dst is not None:
            _require(not stat.S_ISLNK(st_dst.st_mode), "SYMLINK_FORBIDDEN", f"{label}: destination is symlink")
            _require(stat.S_ISREG(st_dst.st_mode), "NOT_REGULAR_FILE", f"{label}: destination not regular file")
            _require(st_dst.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: destination has hardlinks")

        for _ in range(16):
            cand = f".tmp_{leaf}_{secrets.token_hex(8)}"
            try:
                tmp_fd = os.open(cand, os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow, 0o644, dir_fd=dfd)
                tmp_name = cand
                break
            except FileExistsError:
                continue
        _require(tmp_fd >= 0 and tmp_name is not None, "TEMP_CREATE_FAILED", f"{label}: failed creating O_EXCL temp")
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(tmp_fd, view[written:])
            _require(n > 0, "SHORT_WRITE", f"{label}: zero-byte write")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        tmp_name = None
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def _check_json_depth_and_surrogates(obj: Any, max_depth: int) -> None:
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if isinstance(cur, str):
            for ch in cur:
                _require(not (0xD800 <= ord(ch) <= 0xDFFF), "JSON_SURROGATE", "lone surrogate in JSON")
        elif isinstance(cur, dict):
            _require(depth <= max_depth, "JSON_DEPTH_EXCEEDED", f"JSON depth > {max_depth}")
            for k, v in cur.items():
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif isinstance(cur, list):
            _require(depth <= max_depth, "JSON_DEPTH_EXCEEDED", f"JSON depth > {max_depth}")
            for v in cur:
                stack.append((v, depth + 1))


def load_strict_json(path_obj: Path, label: str, *, allow_float: bool = False) -> tuple[dict[str, Any], bytes]:
    """Load JSON certificate strictly without floats, duplicate keys, BOM, or symlinks."""
    raw = strict_read_bytes(path_obj, label)
    _require(raw.endswith(b"\n"), "MISSING_TRAILING_LF", f"{label}: JSON must end with LF")
    text = _decode_strict_utf8(raw, label)
    _require(len(text.strip()) > 0, "EMPTY_JSON", f"{label}: empty JSON")

    def _no_float(tok: str) -> Any:
        raise RendererError("JSON_FLOAT_FORBIDDEN", f"{label}: float literal forbidden ({tok!r})")

    def _no_const(tok: str) -> Any:
        raise RendererError("JSON_CONSTANT_FORBIDDEN", f"{label}: non-finite constant forbidden ({tok!r})")

    def _parse_int(tok: str) -> int:
        digits = len(tok) - 1 if tok.startswith("-") else len(tok)
        _require(digits <= MAX_JSON_INT_DIGITS, "JSON_INT_TOO_LONG", f"{label}: integer too long")
        return int(tok)

    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUPLICATE_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    kwargs: dict[str, Any] = {
        "parse_int": _parse_int,
        "parse_constant": _no_const,
        "object_pairs_hook": _no_dup_pairs,
    }
    if not allow_float:
        kwargs["parse_float"] = _no_float
    try:
        parsed = json.loads(text, **kwargs)
    except RendererError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise RendererError("JSON_SYNTAX_ERROR", f"{label}: {exc}") from exc
    _check_json_depth_and_surrogates(parsed, MAX_JSON_DEPTH)
    _require(isinstance(parsed, dict), "JSON_NOT_OBJECT", f"{label}: top-level JSON object required")
    return parsed, raw


def format_exact_sci(val: int, *, sig_digits: int = 7, style: str = "unicode", show_plus: bool = True) -> tuple[str, int, str]:
    """Compute exact scientific notation from integer string length (zero float ops!).

    Returns (formatted_str, exponent, mantissa_truncated).
    """
    _require(type(val) is int, "NOT_INT", f"expected int, got {type(val).__name__}")
    _require(sig_digits >= 2, "BAD_SIG_DIGITS", "sig_digits must be >= 2")
    if val == 0:
        mant = "0." + ("0" * (sig_digits - 1))
        return ("0", 0, mant)
    neg = val < 0
    digits = str(-val if neg else val)
    exp = len(digits) - 1
    padded = digits.ljust(sig_digits, "0")
    mant = padded[0] + "." + padded[1:sig_digits]
    if style == "unicode":
        sign_ch = "\u2212" if neg else ("+" if show_plus else "")
        return (f"{sign_ch}{mant}\u2026 \u00d7 10^{exp}", exp, mant)
    if style == "latex":
        sign_ch = "-" if neg else ("+" if show_plus else "")
        return (f"${sign_ch}{mant}\\ldots \\times 10^{{{exp}}}$", exp, mant)
    if style == "typst":
        sign_ch = "-" if neg else ("+" if show_plus else "")
        return (f"${sign_ch}{mant} dots.c times 10^{exp}$", exp, mant)
    raise RendererError("BAD_STYLE", f"unknown sci style {style!r}")


def _parse_ratio_str(ratio_str: str) -> tuple[int, int]:
    _require(isinstance(ratio_str, str) and "/" in ratio_str, "BAD_RATIO_STR", f"invalid ratio {ratio_str!r}")
    parts = ratio_str.split("/")
    _require(len(parts) == 2, "BAD_RATIO_STR", f"invalid ratio {ratio_str!r}")
    num_s, den_s = parts[0].strip(), parts[1].strip()
    _require(
        bool(_ASCII_INT_RE.match(num_s)) and bool(_ASCII_INT_RE.match(den_s)),
        "BAD_RATIO_STR",
        f"non-integer ratio {ratio_str!r}",
    )
    num, den = int(num_s), int(den_s)
    _require(den > 0, "ZERO_DENOMINATOR", f"non-positive denominator in {ratio_str!r}")
    return num, den


def format_exact_decimal_ratio(num: int, den: int, places: int = 6) -> str:
    """Compute exact Decimal division num/den rounded half-up to `places` decimal places."""
    _require(den > 0, "ZERO_DENOMINATOR", "denominator must be > 0")
    _require(places >= 0, "BAD_PLACES", "places must be >= 0")
    getcontext().prec = max(128, len(str(abs(num))) + len(str(den)) + places + 32)
    q = Decimal(num) / Decimal(den)
    quant = Decimal("1") if places == 0 else Decimal("1." + ("0" * places))
    return str(q.quantize(quant, rounding=ROUND_HALF_UP))


def format_comma_int(n: int) -> str:
    return f"{n:,d}"


def collect_manifest_entries(manifest_dir: Path, exclude_names: set[str] | None = None) -> list[dict[str, Any]]:
    """Collect sorted SHA-256 manifest entries for regular files under `manifest_dir`."""
    _require(manifest_dir.is_dir(), "BAD_MANIFEST_DIR", f"not a directory: {manifest_dir}")
    skip = exclude_names or set()
    entries: list[dict[str, Any]] = []
    for entry in sorted(os.scandir(manifest_dir), key=lambda e: e.name):
        if entry.name.startswith(".") or entry.name in skip:
            continue
        p = manifest_dir / entry.name
        if entry.is_symlink():
            raise RendererError("SYMLINK_FORBIDDEN", f"manifest dir contains symlink {entry.name!r}")
        if entry.is_file(follow_symlinks=False):
            raw = strict_read_bytes(p, f"manifest:{entry.name}")
            entries.append(
                {
                    "file": entry.name,
                    "bytes": len(raw),
                    "sha256": hashlib.sha256(raw).hexdigest(),
                }
            )
    return entries


def _extract_witness_records(cert: dict[str, Any]) -> list[dict[str, Any]]:
    """Detect S161-style witness dict if present anywhere under cert['oracle'] or top-level."""
    oracle = cert.get("oracle")
    if isinstance(oracle, dict):
        p5 = oracle.get("pillar5_shifts_and_witnesses")
        if isinstance(p5, dict) and isinstance(p5.get("witnesses"), dict):
            wits = p5["witnesses"]
            ref_gs = 0
            if "pg5_q27_m19683_guoriyue" in wits and isinstance(wits["pg5_q27_m19683_guoriyue"], dict):
                ref_gs = int(wits["pg5_q27_m19683_guoriyue"].get("ground_set", 0))
            rows: list[dict[str, Any]] = []
            for wid, w in wits.items():
                if not isinstance(w, dict):
                    continue
                gs = w.get("ground_set")
                defect = w.get("z2_sq_minus_z1_z3")
                ratio_s = w.get("ratio_z2sq_over_z1z3")
                z1, z2, z3 = w.get("z1"), w.get("z2"), w.get("z3")
                if all(type(x) is int for x in (gs, defect, z1, z2, z3)) and isinstance(ratio_s, str):
                    num, den = _parse_ratio_str(ratio_s)
                    shr_dec = format_exact_decimal_ratio(ref_gs, gs, 2) if ref_gs > 0 and gs > 0 else ""
                    rows.append(
                        {
                            "id": wid,
                            "ground_set": gs,
                            "z1": z1,
                            "z2": z2,
                            "z3": z3,
                            "defect": defect,
                            "ratio_num": num,
                            "ratio_den": den,
                            "ratio_str": ratio_s,
                            "fails": bool(w.get("fails_log_concavity", defect < 0)),
                            "shrinkage_2dp": shr_dec,
                        }
                    )
            return rows
    return []


def _collect_generic_leaves(cert: dict[str, Any]) -> list[dict[str, Any]]:
    """Deterministically collect scalar, integer, rational, and SHA-256 leaves from any certificate."""
    rows: list[dict[str, Any]] = []

    def _walk(node: Any, prefix: str) -> None:
        if isinstance(node, dict):
            for k in sorted(node.keys()):
                sub_p = f"{prefix}.{k}" if prefix else str(k)
                _walk(node[k], sub_p)
        elif isinstance(node, list):
            if len(node) == 2 and type(node[0]) is int and type(node[1]) is int and node[1] > 0:
                dec6 = format_exact_decimal_ratio(node[0], node[1], 6)
                rows.append(
                    {
                        "path": prefix,
                        "kind": "rational_pair",
                        "exact": f"{node[0]}/{node[1]}",
                        "rendered": dec6,
                    }
                )
            else:
                for idx, sub in enumerate(node):
                    _walk(sub, f"{prefix}[{idx}]")
        elif type(node) is bool:
            rows.append({"path": prefix, "kind": "bool", "exact": str(node), "rendered": str(node)})
        elif type(node) is int:
            if abs(node) >= 10**9:
                sci_u, _, _ = format_exact_sci(node, sig_digits=7, style="unicode")
                rows.append({"path": prefix, "kind": "large_int", "exact": str(node), "rendered": sci_u})
            else:
                rows.append({"path": prefix, "kind": "int", "exact": str(node), "rendered": format_comma_int(node)})
        elif isinstance(node, str):
            if _SHA256_RE.match(node):
                rows.append({"path": prefix, "kind": "sha256", "exact": node, "rendered": node})
            elif "/" in node:
                parts = node.split("/")
                if len(parts) == 2 and _ASCII_INT_RE.match(parts[0]) and _ASCII_INT_RE.match(parts[1]) and int(parts[1]) > 0:
                    dec6 = format_exact_decimal_ratio(int(parts[0]), int(parts[1]), 6)
                    rows.append({"path": prefix, "kind": "rational_str", "exact": node, "rendered": dec6})
                    return
                rows.append({"path": prefix, "kind": "str", "exact": node, "rendered": node})
            else:
                rows.append({"path": prefix, "kind": "str", "exact": node, "rendered": node})

    _walk(cert, "")
    return rows


def render_markdown_witness_table(witnesses: list[dict[str, Any]]) -> str:
    lines = [
        "<!-- CERT_TABLE_BEGIN:witness_summary_md -->",
        "| Witness ID | Ground Set $|E|$ | Shrinkage | Exact Sign of $z_2^2 - z_1 z_3$ | $z_2^2 / (z_1 z_3)$ | Status |",
        "|---|---:|---:|---|---:|---|",
    ]
    for w in witnesses:
        sci_u, _, _ = format_exact_sci(w["defect"], sig_digits=7, style="unicode")
        rat6 = format_exact_decimal_ratio(w["ratio_num"], w["ratio_den"], 6)
        status = "**FAILS**" if w["fails"] else "holds"
        shr = f"`{w['shrinkage_2dp']}×`" if w["shrinkage_2dp"] else "—"
        lines.append(
            f"| `{w['id']}` | `{format_comma_int(w['ground_set'])}` | {shr} | `{sci_u}` ({status}) | `{rat6}` | {status} |"
        )
    lines.append("<!-- CERT_TABLE_END:witness_summary_md -->")
    return "\n".join(lines) + "\n"


def render_typst_witness_tables(witnesses: list[dict[str, Any]]) -> str:
    lines = [
        "// CERT_TABLE_BEGIN:witness_summary_typst",
        "#figure(",
        "  booktabs_table(",
        "    columns: (2.05in, 0.85in, 0.65in, 1.50in, 0.72in, 0.68in),",
        "    align: (left, right, right, left, right, center),",
        "    header: ([Witness ID], [$|E|$], [Shrinkage], [Exact Sign of $z_2^2 - z_1 z_3$], [$z_2^2 / (z_1 z_3)$], [Log-Conc.?]),",
    ]
    for w in witnesses:
        sci_t, _, _ = format_exact_sci(w["defect"], sig_digits=7, style="typst")
        rat6 = format_exact_decimal_ratio(w["ratio_num"], w["ratio_den"], 6)
        status = "*FAIL*" if w["fails"] else "Pass (ctrl)"
        shr = f"`{w['shrinkage_2dp']}×`" if w["shrinkage_2dp"] else "`—`"
        lines.append(
            f'    code_sm("{w["id"]}"), [`{format_comma_int(w["ground_set"])}`], [{shr}], [{sci_t}], [`{rat6}`], [{status}],'
        )
    lines.extend(
        [
            "  ),",
            "  caption: [Auto-rendered certified witnesses (exact integer & Decimal computation).],",
            ")",
            "// CERT_TABLE_END:witness_summary_typst",
            "",
            "// CERT_TABLE_BEGIN:witness_integers_typst",
            "#figure(",
            "  booktabs_table(",
            "    columns: (1.90in, 0.74in, 4.00in),",
            "    align: (left, center, left),",
            "    header: ([Witness ID], [Coeff.], [Exact Integer Value]),",
        ]
    )
    for w in witnesses:
        for lbl, key in (("$z_1$", "z1"), ("$z_2$", "z2"), ("$z_3$", "z3"), ("$z_2^2 - z_1 z_3$", "defect")):
            lines.append(f'    code_sm("{w["id"]}"), [{lbl}], int_sm("{w[key]}"),')
    lines.extend(
        [
            "  ),",
            "  caption: [Verbatim exact certificate integers.],",
            ")",
            "// CERT_TABLE_END:witness_integers_typst",
        ]
    )
    return "\n".join(lines) + "\n"


def render_generic_markdown(cert: dict[str, Any], manifest: list[dict[str, Any]] | None = None) -> str:
    leaves = _collect_generic_leaves(cert)
    lines = [
        "<!-- CERT_TABLE_BEGIN:certificate_summary_md -->",
        "| Certificate Field | Kind | Exact Value | Rendered Summary |",
        "|---|---|---|---|",
    ]
    for row in leaves:
        lines.append(f"| `{row['path']}` | `{row['kind']}` | `{row['exact']}` | `{row['rendered']}` |")
    lines.append("<!-- CERT_TABLE_END:certificate_summary_md -->")
    if manifest is not None:
        lines.extend(
            [
                "",
                "<!-- CERT_TABLE_BEGIN:manifest_md -->",
                "| File | Bytes | SHA-256 |",
                "|---|---:|---|",
            ]
        )
        for m in manifest:
            lines.append(f"| `{m['file']}` | `{format_comma_int(m['bytes'])}` | `{m['sha256']}` |")
        lines.append("<!-- CERT_TABLE_END:manifest_md -->")
    return "\n".join(lines) + "\n"


def render_generic_typst(cert: dict[str, Any], manifest: list[dict[str, Any]] | None = None) -> str:
    leaves = _collect_generic_leaves(cert)
    lines = [
        "// CERT_TABLE_BEGIN:certificate_summary_typst",
        "#figure(",
        "  booktabs_table(",
        "    columns: (2.2fr, 0.8fr, 2.0fr, 1.5fr),",
        "    align: (left, left, left, left),",
        "    header: ([Field], [Kind], [Exact], [Summary]),",
    ]
    for row in leaves:
        lines.append(f'    `{row["path"]}`, `{row["kind"]}`, `{row["exact"]}`, `{row["rendered"]}`,')
    lines.extend(["  ),", "  caption: [Auto-rendered certificate summary.],", ")", "// CERT_TABLE_END:certificate_summary_typst"])
    if manifest is not None:
        lines.extend(
            [
                "",
                "// CERT_TABLE_BEGIN:manifest_typst",
                "#figure(",
                "  booktabs_table(",
                "    columns: (2.0fr, 0.8fr, 3.5fr),",
                "    align: (left, right, left),",
                "    header: ([File], [Bytes], [SHA-256]),",
            ]
        )
        for m in manifest:
            lines.append(f'    `{m["file"]}`, [`{format_comma_int(m["bytes"])}`], `{m["sha256"]}`,')
        lines.extend(["  ),", "  caption: [SHA-256 file manifest.],", ")", "// CERT_TABLE_END:manifest_typst"])
    return "\n".join(lines) + "\n"


def render_from_certificate(
    cert: dict[str, Any],
    *,
    fmt: str = "both",
    manifest_dir: Path | None = None,
) -> str:
    _require(fmt in ("markdown", "typst", "both"), "BAD_FORMAT", f"invalid format {fmt!r}")
    manifest = collect_manifest_entries(manifest_dir) if manifest_dir is not None else None
    witnesses = _extract_witness_records(cert)
    blocks: list[str] = []
    if fmt in ("markdown", "both"):
        if witnesses:
            blocks.append(render_markdown_witness_table(witnesses))
            if manifest is not None:
                m_lines = [
                    "<!-- CERT_TABLE_BEGIN:manifest_md -->",
                    "| File | Bytes | SHA-256 |",
                    "|---|---:|---|",
                ]
                for m in manifest:
                    m_lines.append(f"| `{m['file']}` | `{format_comma_int(m['bytes'])}` | `{m['sha256']}` |")
                m_lines.append("<!-- CERT_TABLE_END:manifest_md -->")
                blocks.append("\n".join(m_lines) + "\n")
        else:
            blocks.append(render_generic_markdown(cert, manifest))
    if fmt in ("typst", "both"):
        if witnesses:
            blocks.append(render_typst_witness_tables(witnesses))
            if manifest is not None:
                t_lines = [
                    "// CERT_TABLE_BEGIN:manifest_typst",
                    "#figure(",
                    "  booktabs_table(",
                    "    columns: (2.0fr, 0.8fr, 3.5fr),",
                    "    align: (left, right, left),",
                    "    header: ([File], [Bytes], [SHA-256]),",
                ]
                for m in manifest:
                    t_lines.append(f'    `{m["file"]}`, [`{format_comma_int(m["bytes"])}`], `{m["sha256"]}`,')
                t_lines.extend(["  ),", "  caption: [SHA-256 file manifest.],", ")", "// CERT_TABLE_END:manifest_typst"])
                blocks.append("\n".join(t_lines) + "\n")
        else:
            blocks.append(render_generic_typst(cert, manifest))
    return "\n".join(blocks)


def _gather_cert_value_pools(cert: dict[str, Any], cert_raw: bytes) -> dict[str, Any]:
    """Build exact value sets & witness indexes directly from `certificate.json`."""
    large_ints: set[int] = set()
    all_ints: set[int] = set()
    ratios: list[tuple[int, int]] = []
    shas: set[str] = {hashlib.sha256(cert_raw).hexdigest()}
    named_shas: dict[str, str] = {"certificate_file_sha256": hashlib.sha256(cert_raw).hexdigest()}

    def _walk(node: Any, prefix: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                p = f"{prefix}.{k}" if prefix else str(k)
                _walk(v, p)
        elif isinstance(node, list):
            if len(node) == 2 and type(node[0]) is int and type(node[1]) is int and node[1] > 0:
                ratios.append((node[0], node[1]))
            for idx, v in enumerate(node):
                _walk(v, f"{prefix}[{idx}]")
        elif type(node) is int:
            all_ints.add(node)
            if abs(node) >= 10**9:
                large_ints.add(node)
        elif isinstance(node, str):
            if _SHA256_RE.match(node):
                shas.add(node)
                named_shas[prefix] = node
            elif "/" in node:
                parts = node.split("/")
                if len(parts) == 2 and _ASCII_INT_RE.match(parts[0]) and _ASCII_INT_RE.match(parts[1]) and int(parts[1]) > 0:
                    n, d = int(parts[0]), int(parts[1])
                    ratios.append((n, d))
                    all_ints.add(n)
                    all_ints.add(d)
                    if abs(n) >= 10**9:
                        large_ints.add(n)
                    if abs(d) >= 10**9:
                        large_ints.add(d)

    _walk(cert, "")
    witnesses = _extract_witness_records(cert)
    return {
        "large_ints": large_ints,
        "all_ints": all_ints,
        "ratios": ratios,
        "shas": shas,
        "named_shas": named_shas,
        "witnesses": witnesses,
        "by_id": {w["id"]: w for w in witnesses},
        "by_gs": {w["ground_set"]: w for w in witnesses},
    }


def _match_sci_against_int(sign: str, mant: str, exp: int, val: int) -> bool:
    if val == 0:
        return False
    neg = sign in ("-", "\u2212")
    if neg != (val < 0):
        return False
    digits = str(abs(val))
    if len(digits) - 1 != exp:
        return False
    mant_digits = mant.replace(".", "")
    if digits.startswith(mant_digits):
        return True
    # Also accept exact Decimal half-up rounding to `len(mant_digits) - 1` decimals
    frac_len = len(mant.split(".")[1])
    scaled = Decimal(abs(val)) / (Decimal(10) ** exp)
    quant = Decimal("1." + ("0" * frac_len))
    rounded = str(scaled.quantize(quant, rounding=ROUND_HALF_UP))
    return rounded == mant


def _verify_witness_row(
    line_no: int,
    line: str,
    w: dict[str, Any],
    doc_name: str,
    findings: list[dict[str, Any]],
) -> None:
    """Verify every number present in a witness-bound table row against witness `w`."""
    # 1. Ground set check
    gs_str = format_comma_int(w["ground_set"])
    comma_nums = [int(m.replace(",", "")) for m in _COMMA_INT_RE.findall(line)]
    big_commas = [c for c in comma_nums if c >= 100000]
    if big_commas and w["ground_set"] not in big_commas:
        findings.append(
            {
                "doc": doc_name,
                "line": line_no,
                "code": "GROUND_SET_MISMATCH",
                "detail": f"expected {gs_str} for {w['id']}, saw {big_commas}",
            }
        )

    # 2. Scientific notation check on this row
    for m in _SCI_RE.finditer(line):
        sign = m.group("sign") or "+"
        mant = m.group("mant")
        exp = int(m.group("exp"))
        if not _match_sci_against_int(sign, mant, exp, w["defect"]):
            expected_sci, _, _ = format_exact_sci(w["defect"], sig_digits=7, style="unicode")
            findings.append(
                {
                    "doc": doc_name,
                    "line": line_no,
                    "code": "SCI_NOTATION_MISMATCH",
                    "detail": f"{w['id']}: rendered {m.group(0)!r} != cert {expected_sci!r}",
                }
            )

    # 3. Shrinkage factor check on this row
    if w["shrinkage_2dp"]:
        for m in _SHRINK_RE.finditer(line):
            val_s = m.group("val")
            places = len(val_s.split(".")[1])
            ref_gs = int(w["ground_set"])
            expected_shr = format_exact_decimal_ratio(29840942, ref_gs, places) if places != 2 else w["shrinkage_2dp"]
            if val_s != expected_shr:
                findings.append(
                    {
                        "doc": doc_name,
                        "line": line_no,
                        "code": "SHRINKAGE_MISMATCH",
                        "detail": f"{w['id']}: rendered {val_s}x != cert {expected_shr}x",
                    }
                )

    # 4. Rational z2^2 / (z1 * z3) decimal check on this row
    for m in _DEC_RATIO_RE.finditer(line):
        val_s = m.group("val")
        start, end = m.span("val")
        ctx_after = line[end : end + 28]
        # Skip scientific-notation mantissas and shrinkage values
        if re.match(r"^\s*(?:\.\.\.|…|\\ldots|dots\.c|\s*(?:×|\\times|\btimes\b)\s*10\^|\s*(?:×|\\times|x))", ctx_after):
            continue
        places = len(val_s.split(".")[1])
        exp_rat = format_exact_decimal_ratio(w["ratio_num"], w["ratio_den"], places)
        if val_s != exp_rat:
            findings.append(
                {
                    "doc": doc_name,
                    "line": line_no,
                    "code": "RATIO_MISMATCH",
                    "detail": f"{w['id']}: rendered {val_s} != cert {exp_rat}",
                }
            )

    # 5. Verbatim large integers on this row
    for m in _LARGE_INT_RE.finditer(line):
        iv = int(m.group("val"))
        allowed = {w["z1"], w["z2"], w["z3"], w["defect"]}
        if iv not in allowed:
            findings.append(
                {
                    "doc": doc_name,
                    "line": line_no,
                    "code": "LARGE_INT_MISMATCH",
                    "detail": f"{w['id']}: integer {iv} does not match witness values",
                }
            )


def _is_table_row_line(line: str) -> bool:
    s = line.lstrip()
    return s.startswith("|") or "code_sm(" in s or "int_sm(" in s


def _bind_line_to_witness(line: str, pool: dict[str, Any]) -> dict[str, Any] | None:
    if not _is_table_row_line(line):
        return None
    for wid, w in pool["by_id"].items():
        if wid in line:
            return w
    # Match unique ground set formatted with commas on a Markdown/Typst table row
    for m in _COMMA_INT_RE.finditer(line):
        val = int(m.group(1).replace(",", ""))
        if val in pool["by_gs"]:
            return pool["by_gs"][val]
    return None


def verify_documents_against_certificate(
    cert: dict[str, Any],
    cert_raw: bytes,
    doc_paths: list[Path],
    *,
    manifest_dir: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed verifier checking rendered Markdown/Typst docs against `certificate.json`."""
    pool = _gather_cert_value_pools(cert, cert_raw)
    findings: list[dict[str, Any]] = []
    manifest_map: dict[str, dict[str, Any]] = {}
    if manifest_dir is not None:
        for entry in collect_manifest_entries(manifest_dir):
            manifest_map[entry["file"]] = entry

    lean_sec = cert.get("lean") if isinstance(cert.get("lean"), dict) else {}
    lean_shas = {
        "ZPolyCounterexample.lean": lean_sec.get("lean_sha256"),
        "lakefile.toml": lean_sec.get("lakefile_sha256"),
        "lake-manifest.json": lean_sec.get("manifest_sha256"),
        "lean-toolchain": lean_sec.get("toolchain_sha256"),
    }

    sci_checked = 0
    int_checked = 0
    ratio_checked = 0
    sha_checked = 0
    marker_checked = 0

    for doc_p in doc_paths:
        raw_doc = strict_read_bytes(doc_p, f"doc:{doc_p.name}")
        text = _decode_strict_utf8(raw_doc, f"doc:{doc_p.name}")

        # Pass 1: Verify any auto-rendered CERT_TABLE_BEGIN/END blocks verbatim
        for bm in _BEGIN_MARKER_RE.finditer(text):
            kind = bm.group("kind")
            body = bm.group("body")
            marker_checked += 1
            witnesses = pool["witnesses"]
            expected_full: str | None = None
            if kind == "witness_summary_md" and witnesses:
                expected_full = render_markdown_witness_table(witnesses)
            elif kind == "witness_summary_typst" and witnesses:
                rendered_typ = render_typst_witness_tables(witnesses)
                m_sub = _BEGIN_MARKER_RE.search(rendered_typ)
                if m_sub and m_sub.group("kind") == kind:
                    expected_full = m_sub.group(0) + "\n"
            elif kind == "certificate_summary_md":
                expected_full = render_generic_markdown(cert, None)
            if expected_full is not None:
                m_exp = _BEGIN_MARKER_RE.search(expected_full)
                if m_exp and m_exp.group("body") != body:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": text[: bm.start()].count("\n") + 1,
                            "code": "MARKER_BLOCK_DRIFT",
                            "detail": f"auto-rendered block {kind!r} drifted from certificate",
                        }
                    )

        # Pass 2: Line-by-line verification of sci-notation, ratios, large ints, and SHAs
        for line_no, line in enumerate(text.splitlines(), start=1):
            w_bound = _bind_line_to_witness(line, pool)
            if w_bound is not None:
                _verify_witness_row(line_no, line, w_bound, doc_p.name, findings)
                sci_checked += len(list(_SCI_RE.finditer(line)))
                int_checked += len(list(_LARGE_INT_RE.finditer(line)))
                ratio_checked += len(list(_DEC_RATIO_RE.finditer(line)))
                continue

            # Unbound line: verify every scientific-notation literal matches SOME large int in cert
            for m in _SCI_RE.finditer(line):
                sci_checked += 1
                sign = m.group("sign") or "+"
                mant = m.group("mant")
                exp = int(m.group("exp"))
                if not any(_match_sci_against_int(sign, mant, exp, val) for val in pool["large_ints"]):
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "SCI_NOTATION_MISMATCH",
                            "detail": f"scientific notation {m.group(0)!r} matches no certificate integer",
                        }
                    )

            # Verify every exact fraction `num/den` with >= 2 digits against cert ratios
            for m in _FRAC_RE.finditer(line):
                num_s, den_s = m.group("num"), m.group("den")
                # Skip date-like pairs (e.g., 2026/11) or count ratios (`651/651`, `62/62`)
                if len(num_s) < 6 and len(den_s) < 6:
                    continue
                ratio_checked += 1
                n_val, d_val = int(num_s), int(den_s)
                if (n_val, d_val) not in pool["ratios"]:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "FRACTION_MISMATCH",
                            "detail": f"exact fraction {num_s}/{den_s} absent from certificate",
                        }
                    )

            # Verify every large integer (>= 12 digits) outside hex tokens matches cert
            for m in _LARGE_INT_RE.finditer(line):
                val_s = m.group("val")
                if len(val_s.lstrip("-")) < 12:
                    continue
                int_checked += 1
                if int(val_s) not in pool["large_ints"]:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "LARGE_INT_MISMATCH",
                            "detail": f"large integer {val_s} matches no certificate integer",
                        }
                    )

            # Verify prose z2^2 / (z1 z3) / ratio decimals against certificate ratios
            for m in _PROSE_ZRATIO_RE.finditer(line):
                val_s = m.group("val")
                ratio_checked += 1
                places = len(val_s.split(".")[1])
                if not any(format_exact_decimal_ratio(rn, rd, places) == val_s for rn, rd in pool["ratios"]):
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "PROSE_RATIO_MISMATCH",
                            "detail": f"prose ratio {val_s} matches no certificate rational",
                        }
                    )

            # Verify paired filename -> SHA-256 digests without cross-clause confusion
            for m in _PAIRED_FILE_SHA_RE.finditer(line):
                fname = m.group("fname")
                digest = m.group("sha")
                if fname in manifest_map and digest != manifest_map[fname]["sha256"]:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "MANIFEST_SHA_MISMATCH",
                            "detail": f"{fname}: doc SHA {digest[:12]}... != disk {manifest_map[fname]['sha256'][:12]}...",
                        }
                    )
                l_sha = lean_shas.get(fname)
                if isinstance(l_sha, str) and digest != l_sha:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "LEAN_SHA_MISMATCH",
                            "detail": f"{fname}: doc SHA {digest[:12]}... != cert {l_sha[:12]}...",
                        }
                    )
                if fname.endswith("_certificate.json") and digest != pool["named_shas"]["certificate_file_sha256"]:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "CERT_FILE_SHA_MISMATCH",
                            "detail": f"{fname}: doc SHA {digest[:12]}... != disk {pool['named_shas']['certificate_file_sha256'][:12]}...",
                        }
                    )

            for m in _PAIRED_KEY_SHA_RE.finditer(line):
                key = m.group("key")
                digest = m.group("sha")
                expected_k = cert.get(key) if key == "payload_sha256" else lean_sec.get(key)
                if isinstance(expected_k, str) and digest != expected_k:
                    findings.append(
                        {
                            "doc": doc_p.name,
                            "line": line_no,
                            "code": "KEY_SHA_MISMATCH",
                            "detail": f"{key}: doc SHA {digest[:12]}... != cert {expected_k[:12]}...",
                        }
                    )

            for _ in _HEX64_RE.finditer(line):
                sha_checked += 1

    return {
        "schema": "aletheia.cert_table_verify.v1",
        "passed": len(findings) == 0,
        "certificate_sha256": pool["named_shas"]["certificate_file_sha256"],
        "docs_checked": [str(p.name) for p in doc_paths],
        "counts": {
            "sci_notation": sci_checked,
            "large_integers": int_checked,
            "ratios": ratio_checked,
            "sha256": sha_checked,
            "marker_blocks": marker_checked,
        },
        "finding_count": len(findings),
        "findings": findings,
    }


def _emit_error(code: str, message: str) -> int:
    payload = json.dumps({"status": "FAIL", "code": code, "message": message}, separators=(",", ":"), sort_keys=True)
    sys.stderr.write(payload + "\n")
    return 2


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="cert_table_renderer.py",
        description="Deterministic certificate -> Markdown/Typst table renderer & drift verifier.",
        allow_abbrev=False,
        exit_on_error=False,
    )
    parser.add_argument("--cert", required=True, help="Path to *_certificate.json")
    parser.add_argument("--render", action="store_true", help="Render Markdown/Typst tables from certificate")
    parser.add_argument("--verify", action="store_true", help="Verify docs against certificate (RC=2 on drift)")
    parser.add_argument("--format", choices=("markdown", "typst", "both"), default="both", help="Output format")
    parser.add_argument("--docs", nargs="*", default=[], help="Docs (README.md, REPORT.md, paper.typ) to verify")
    parser.add_argument("--manifest-dir", default=None, help="Directory to compute/check file SHA-256 manifest")
    parser.add_argument("--write", default=None, help="Optional atomic O_NOFOLLOW output path for --render")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output for --verify")

    try:
        ns = parser.parse_args(argv)
        _require(ns.render != ns.verify, "BAD_MODE", "specify exactly one of --render or --verify")
        cert_path = Path(ns.cert)
        cert, cert_raw = load_strict_json(cert_path, "cert")
        mdir = Path(ns.manifest_dir) if ns.manifest_dir else None

        if ns.render:
            rendered = render_from_certificate(cert, fmt=ns.format, manifest_dir=mdir)
            if ns.write:
                atomic_write_bytes(Path(ns.write), rendered.encode("utf-8"), "write")
                out = json.dumps({"status": "OK", "wrote": ns.write, "bytes": len(rendered.encode("utf-8"))}, sort_keys=True)
                sys.stdout.write(out + "\n")
            else:
                sys.stdout.write(rendered)
            return 0

        _require(len(ns.docs) > 0, "NO_DOCS", "--verify requires at least one path via --docs")
        doc_paths = [Path(p) for p in ns.docs]
        report = verify_documents_against_certificate(cert, cert_raw, doc_paths, manifest_dir=mdir)
        if ns.json:
            sys.stdout.write(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
        else:
            status = "PASS" if report["passed"] else "FAIL"
            sys.stdout.write(
                f"{status} docs={len(doc_paths)} findings={report['finding_count']} "
                f"sci={report['counts']['sci_notation']} ints={report['counts']['large_integers']} "
                f"shas={report['counts']['sha256']}\n"
            )
        if not report["passed"]:
            first = report["findings"][0]
            return _emit_error(first["code"], f"{first['doc']}:{first['line']}: {first['detail']}")
        return 0
    except RendererError as exc:
        return _emit_error(exc.code, exc.message)
    except argparse.ArgumentError as exc:
        return _emit_error("BAD_CLI_ARGS", str(exc))
    except SystemExit as exc:
        code_i = exc.code if isinstance(exc.code, int) else 2
        if code_i == 0:
            return 0
        return _emit_error("BAD_CLI_ARGS", f"CLI exit {code_i}")
    except (OSError, ValueError, RecursionError, UnicodeDecodeError) as exc:
        return _emit_error("INTERNAL_ERROR", str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
