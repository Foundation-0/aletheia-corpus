#!/usr/bin/env python3
"""Deterministic Typst PDF compiler, pre-upload QA gate, and alphaXiv uploader.

Fail-closed by design (zero bare asserts; identical behavior under -I -B,
-I -O -B, and -I -B -W error). Reads the alphaXiv Bearer token strictly
in-process when `--upload` is explicitly requested and NEVER echoes it.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

EXPEDITION_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_KEY_FILE = EXPEDITION_ROOT / "axiv.txt"
UPLOAD_URL = "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads"
USER_AGENT = "aletheia-mcp-client/2.0.0"
MAX_PDF_BYTES = 50 * 1024 * 1024

# Strict pre-upload leak/placeholder guards (fail-closed)
FORBIDDEN_TEXT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("personal_home_path", re.compile(r"/home/[a-zA-Z0-9._-]+/")),
    ("placeholder_todo", re.compile(r"\b(?:TODO|FIXME|TBD|XXX)\b")),
    ("broken_ref_qmarks", re.compile(r"\?\?\?")),
    ("private_repo_leak", re.compile(r"\b(?:private-publish|aska-digital|aska-site|moissanite-labs/mlx)\b", re.I)),
    ("secret_bearer_token", re.compile(r"Bearer\s+[A-Za-z0-9._-]{20,}")),
    ("secret_gh_token", re.compile(r"\b(?:ghp_|gho_|github_pat_)[A-Za-z0-9_]{16,}")),
    ("secret_api_prefix", re.compile(r"\b(?:sk-[A-Za-z0-9]{20,}|AIza[0-9A-Za-z_-]{20,})")),
)


class PaperPipelineError(RuntimeError):
    """Explicit fail-closed error (never stripped by python3 -O)."""


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise PaperPipelineError(f"{code}: {detail}")


def _compile_typst(typ_path: Path, pdf_path: Path, root_dir: Path) -> None:
    require_ok(typ_path.is_file(), "MISSING_TYP_SOURCE", f"not found: {typ_path}")
    pdf_path.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        "uv",
        "run",
        "--with",
        "typst",
        "python3",
        "-c",
        (
            "import sys, typst\n"
            "try:\n"
            "    typst.compile(sys.argv[1], output=sys.argv[2], root=sys.argv[3])\n"
            "except Exception as exc:\n"
            "    print(getattr(exc, 'diagnostic', str(exc)), file=sys.stderr)\n"
            "    raise SystemExit(1)\n"
        ),
        str(typ_path),
        str(pdf_path),
        str(root_dir),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    require_ok(
        proc.returncode == 0,
        "TYPST_COMPILE_FAILED",
        f"rc={proc.returncode} stderr={proc.stderr.strip()[:500]}",
    )
    require_ok(pdf_path.is_file(), "MISSING_PDF_OUTPUT", f"expected {pdf_path}")


def _run_pdf_qa(pdf_path: Path, pages_dir: Path) -> dict[str, Any]:
    raw_bytes = pdf_path.read_bytes()
    size_bytes = len(raw_bytes)
    require_ok(size_bytes > 1024, "PDF_TOO_SMALL", f"size={size_bytes}")
    require_ok(size_bytes <= MAX_PDF_BYTES, "PDF_TOO_LARGE", f"size={size_bytes}")
    require_ok(raw_bytes.startswith(b"%PDF-"), "INVALID_PDF_MAGIC", "missing %PDF- header")
    pdf_sha256 = hashlib.sha256(raw_bytes).hexdigest()

    info_proc = subprocess.run(["pdfinfo", str(pdf_path)], capture_output=True, text=True, check=False)
    require_ok(info_proc.returncode == 0, "PDFINFO_FAILED", info_proc.stderr.strip()[:300])
    pages_match = re.search(r"^Pages:\s+(\d+)", info_proc.stdout, re.M)
    require_ok(pages_match is not None, "PDF_PAGE_COUNT_MISSING", info_proc.stdout[:200])
    page_count = int(pages_match.group(1))
    require_ok(page_count >= 2, "PDF_TOO_FEW_PAGES", f"pages={page_count}")

    txt_proc = subprocess.run(["pdftotext", str(pdf_path), "-"], capture_output=True, text=True, check=False)
    require_ok(txt_proc.returncode == 0, "PDFTOTEXT_FAILED", txt_proc.stderr.strip()[:300])
    extracted = txt_proc.stdout
    require_ok(len(extracted.strip()) >= 1500, "PDF_TEXT_TOO_SHORT", f"chars={len(extracted.strip())}")

    findings: list[dict[str, str]] = []
    for label, pat in FORBIDDEN_TEXT_PATTERNS:
        m = pat.search(extracted)
        if m is not None:
            findings.append({"rule": label, "snippet": m.group(0)[:80]})
    require_ok(len(findings) == 0, "PDF_QA_FORBIDDEN_CONTENT", json.dumps(findings))

    pages_dir.mkdir(parents=True, exist_ok=True)
    for old in pages_dir.glob("page-*.png"):
        old.unlink()
    ppm_proc = subprocess.run(
        ["pdftoppm", "-png", "-r", "150", str(pdf_path), str(pages_dir / "page")],
        capture_output=True,
        text=True,
        check=False,
    )
    require_ok(ppm_proc.returncode == 0, "PDFTOPPM_FAILED", ppm_proc.stderr.strip()[:300])
    rendered = sorted(p.name for p in pages_dir.glob("page-*.png"))
    require_ok(len(rendered) == page_count, "RENDERED_PAGE_MISMATCH", f"rendered={len(rendered)} expected={page_count}")

    return {
        "pdf_path": str(pdf_path),
        "pdf_sha256": pdf_sha256,
        "size_bytes": size_bytes,
        "page_count": page_count,
        "extracted_chars": len(extracted),
        "rendered_pages": rendered,
        "qa_passed": True,
    }


def _upload_pdf(pdf_path: Path, key_file: Path) -> dict[str, Any]:
    require_ok(pdf_path.is_file(), "MISSING_PDF", f"not found: {pdf_path}")
    require_ok(key_file.is_file(), "MISSING_KEY_FILE", f"not found: {key_file}")
    api_key = key_file.read_text(encoding="utf-8-sig").strip()
    require_ok(len(api_key) >= 12 and not any(ch.isspace() for ch in api_key), "INVALID_KEY", "bad key format")

    pdf_bytes = pdf_path.read_bytes()
    require_ok(len(pdf_bytes) <= MAX_PDF_BYTES, "PDF_TOO_LARGE", f"size={len(pdf_bytes)}")
    headers = {
        "Content-Type": "application/pdf",
        "User-Agent": USER_AGENT,
        "Authorization": f"Bearer {api_key}",
    }
    req = urllib.request.Request(UPLOAD_URL, data=pdf_bytes, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=90) as resp:
            body = resp.read().decode("utf-8", "replace")
            obj = json.loads(body)
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", "replace")[:400]
        raise PaperPipelineError(f"UPLOAD_HTTP_{exc.code}: {err_body}") from exc
    except (urllib.error.URLError, json.JSONDecodeError) as exc:
        raise PaperPipelineError(f"UPLOAD_ERROR: {exc}") from exc

    pdf_id = obj.get("pdfId")
    require_ok(isinstance(pdf_id, str) and len(pdf_id) >= 16, "UPLOAD_NO_PDF_ID", json.dumps(obj)[:200])
    return {"pdfId": pdf_id, "size_bytes": len(pdf_bytes), "pdf_sha256": hashlib.sha256(pdf_bytes).hexdigest()}


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(
            "Usage:\n"
            "  build_and_qa_paper.py build <paper.typ> <out.pdf>\n"
            "  build_and_qa_paper.py upload <paper.pdf>\n"
        )
        return 0

    cmd = args[0]
    if cmd == "build":
        require_ok(len(args) == 3, "INVALID_ARGS", "build requires <paper.typ> <out.pdf>")
        typ_path = Path(args[1]).resolve()
        pdf_path = Path(args[2]).resolve()
        root_dir = EXPEDITION_ROOT / "publications"
        _compile_typst(typ_path, pdf_path, root_dir)
        report = _run_pdf_qa(pdf_path, pdf_path.parent / "qa_pages")
        print(json.dumps(report, indent=2))
        return 0

    if cmd == "upload":
        require_ok(len(args) == 2, "INVALID_ARGS", "upload requires <paper.pdf>")
        pdf_path = Path(args[1]).resolve()
        res = _upload_pdf(pdf_path, DEFAULT_KEY_FILE)
        print(json.dumps(res, indent=2))
        return 0

    raise PaperPipelineError(f"UNKNOWN_CMD: {cmd}")


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except PaperPipelineError as err:
        print(f"ERROR {err}", file=sys.stderr)
        raise SystemExit(2)
