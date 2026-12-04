#!/usr/bin/env python3
"""Zero-secret Tavily REST API client for Aletheia & Expedition workflows.

Reads the Tavily API key strictly in-memory from
``$HOME/Documents/aletheia/setup/chabi/tavily.txt`` (via ``encoding="utf-8-sig"``)
and authenticates via ``Authorization: Bearer`` headers without ever accepting a
raw key on CLI arguments, echoing it, logging it, or leaking it in exceptions.

Stdlib-only, zero bare asserts, safe under ``python3 -I -B / -I -O -B / -W error``.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

API_BASE_URL = "https://api.tavily.com"
DEFAULT_KEY_FILE = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "tavily.txt"
_KEY_PATTERN = re.compile(r"tvly-[A-Za-z0-9_-]{8,}")


def _redact(text: str, secret: str | None = None) -> str:
    """Scrub any Tavily key material from error strings or diagnostics."""
    out = text
    if secret:
        out = out.replace(secret, "[REDACTED_TAVILY_KEY]")
    return _KEY_PATTERN.sub("[REDACTED_TAVILY_KEY]", out)


def load_key_in_memory(key_file: str | Path | None = None) -> tuple[str, str]:
    """Load Tavily API key strictly in-memory.

    Returns ``(api_key, source_label)`` where ``source_label`` contains no key
    material. Checks explicit ``key_file``, ``TAVILY_KEY_FILE`` env var, the
    canonical ``chabi/tavily.txt`` path, and finally ``TAVILY_API_KEY`` env var.
    """
    candidates: list[tuple[Path, str]] = []
    if key_file is not None:
        candidates.append((Path(key_file).expanduser(), str(Path(key_file).expanduser())))
    else:
        env_path = os.environ.get("TAVILY_KEY_FILE", "").strip()
        if env_path:
            p = Path(env_path).expanduser()
            candidates.append((p, str(p)))
        candidates.append((DEFAULT_KEY_FILE, "$HOME/Documents/aletheia/setup/chabi/tavily.txt"))

    for path, label in candidates:
        if path.is_file():
            with open(path, "r", encoding="utf-8-sig") as fh:
                raw = fh.read()
            for line in raw.splitlines():
                val = line.strip()
                if not val or val.startswith("#"):
                    continue
                if "=" in val and not val.startswith("tvly-"):
                    _, rhs = val.split("=", 1)
                    val = rhs.strip().strip('"').strip("'")
                if val:
                    return val, label
            raise RuntimeError(f"Tavily key file is empty: {label}")

    env_key = os.environ.get("TAVILY_API_KEY", "").strip()
    if env_key:
        return env_key, "env:TAVILY_API_KEY"

    raise FileNotFoundError(
        "Tavily API key not found in $HOME/Documents/aletheia/setup/chabi/tavily.txt, "
        "TAVILY_KEY_FILE, or TAVILY_API_KEY."
    )


class TavilyAPIError(RuntimeError):
    """Sanitized HTTP/network error from Tavily API (guaranteed key-free)."""

    def __init__(self, status: int | None, message: str) -> None:
        self.status = status
        super().__init__(message)


class TavilyClient:
    """Minimal zero-secret Tavily REST API client."""

    def __init__(
        self,
        key_file: str | Path | None = None,
        *,
        keyless: bool = False,
        base_url: str = API_BASE_URL,
        timeout: float = 60.0,
        project_id: str | None = None,
    ) -> None:
        self._base_url = base_url.rstrip("/")
        self._timeout = float(timeout)
        self._keyless = bool(keyless)
        self._project_id = project_id or os.environ.get("TAVILY_PROJECT_ID", "").strip() or None
        if self._keyless:
            self._api_key: str | None = None
            self.key_source = "keyless"
        else:
            self._api_key, self.key_source = load_key_in_memory(key_file)

    @classmethod
    def from_chabi(
        cls,
        key_file: str | Path | None = None,
        *,
        timeout: float = 60.0,
    ) -> "TavilyClient":
        return cls(key_file=key_file, keyless=False, timeout=timeout)

    def __repr__(self) -> str:
        mode = "keyless" if self._keyless else f"authenticated({self.key_source})"
        return f"TavilyClient(base_url={self._base_url!r}, mode={mode})"

    def _headers(self, *, has_body: bool) -> dict[str, str]:
        headers = {
            "Accept": "application/json",
            "User-Agent": "Aletheia-Expedition-TavilyClient/1.0",
        }
        if has_body:
            headers["Content-Type"] = "application/json"
        if self._keyless:
            headers["X-Tavily-Access-Mode"] = "keyless"
        else:
            headers["Authorization"] = f"Bearer {self._api_key}"
        if self._project_id:
            headers["X-Project-ID"] = self._project_id
        return headers

    def request_json(
        self,
        method: str,
        endpoint: str,
        payload: dict[str, Any] | None = None,
    ) -> tuple[int, dict[str, Any], float]:
        """Execute a REST call and return ``(http_status, parsed_json, elapsed_ms)``."""
        url = f"{self._base_url}/{endpoint.lstrip('/')}"
        data = None
        if payload is not None:
            cleaned = {k: v for k, v in payload.items() if v is not None}
            data = json.dumps(cleaned).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=data,
            headers=self._headers(has_body=data is not None),
            method=method.upper(),
        )
        t0 = time.monotonic()
        try:
            with urllib.request.urlopen(req, timeout=self._timeout) as resp:
                status = int(resp.status)
                body = resp.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as exc:
            err_body = ""
            try:
                err_body = exc.read().decode("utf-8", errors="replace")[:800]
            except Exception:
                err_body = ""
            safe_msg = _redact(f"HTTP {exc.code} on {endpoint}: {err_body}", self._api_key)
            raise TavilyAPIError(int(exc.code), safe_msg) from None
        except urllib.error.URLError as exc:
            safe_msg = _redact(f"Network error on {endpoint}: {exc.reason}", self._api_key)
            raise TavilyAPIError(None, safe_msg) from None
        elapsed_ms = (time.monotonic() - t0) * 1000.0
        try:
            parsed = json.loads(body) if body.strip() else {}
        except json.JSONDecodeError:
            parsed = {"raw_text": _redact(body, self._api_key)}
        return status, parsed, elapsed_ms

    def usage(self) -> tuple[int, dict[str, Any], float]:
        """GET /usage (read-only account/plan credit accounting)."""
        return self.request_json("GET", "/usage", None)

    def search(
        self,
        query: str,
        *,
        search_depth: str = "basic",
        topic: str = "general",
        max_results: int = 5,
        include_answer: bool | str = False,
        include_raw_content: bool | str = False,
        include_domains: list[str] | None = None,
        exclude_domains: list[str] | None = None,
        time_range: str | None = None,
        chunks_per_source: int | None = None,
        include_usage: bool = True,
    ) -> tuple[int, dict[str, Any], float]:
        """POST /search."""
        payload: dict[str, Any] = {
            "query": query,
            "search_depth": search_depth,
            "topic": topic,
            "max_results": max_results,
            "include_answer": include_answer,
            "include_raw_content": include_raw_content,
            "include_domains": include_domains,
            "exclude_domains": exclude_domains,
            "time_range": time_range,
            "chunks_per_source": chunks_per_source,
            "include_usage": include_usage,
        }
        return self.request_json("POST", "/search", payload)

    def extract(
        self,
        urls: list[str],
        *,
        extract_depth: str = "basic",
        format: str = "markdown",
        query: str | None = None,
        chunks_per_source: int | None = None,
        include_images: bool = False,
        include_favicon: bool = False,
        include_usage: bool = True,
    ) -> tuple[int, dict[str, Any], float]:
        """POST /extract."""
        payload: dict[str, Any] = {
            "urls": urls,
            "extract_depth": extract_depth,
            "format": format,
            "query": query,
            "chunks_per_source": chunks_per_source,
            "include_images": include_images,
            "include_favicon": include_favicon,
            "include_usage": include_usage,
        }
        return self.request_json("POST", "/extract", payload)

    def map_site(
        self,
        url: str,
        *,
        max_depth: int = 1,
        max_breadth: int = 20,
        limit: int = 50,
        instructions: str | None = None,
        select_paths: list[str] | None = None,
        exclude_paths: list[str] | None = None,
        include_usage: bool = True,
    ) -> tuple[int, dict[str, Any], float]:
        """POST /map (authenticated only)."""
        payload: dict[str, Any] = {
            "url": url,
            "max_depth": max_depth,
            "max_breadth": max_breadth,
            "limit": limit,
            "instructions": instructions,
            "select_paths": select_paths,
            "exclude_paths": exclude_paths,
            "include_usage": include_usage,
        }
        return self.request_json("POST", "/map", payload)

    def crawl(
        self,
        url: str,
        *,
        max_depth: int = 1,
        max_breadth: int = 20,
        limit: int = 20,
        instructions: str | None = None,
        extract_depth: str = "basic",
        format: str = "markdown",
        include_usage: bool = True,
    ) -> tuple[int, dict[str, Any], float]:
        """POST /crawl (authenticated only)."""
        payload: dict[str, Any] = {
            "url": url,
            "max_depth": max_depth,
            "max_breadth": max_breadth,
            "limit": limit,
            "instructions": instructions,
            "extract_depth": extract_depth,
            "format": format,
            "include_usage": include_usage,
        }
        return self.request_json("POST", "/crawl", payload)

    def research(
        self,
        input_text: str,
        *,
        model: str = "auto",
    ) -> tuple[int, dict[str, Any], float]:
        """POST /research (authenticated only; returns async request_id)."""
        return self.request_json("POST", "/research", {"input": input_text, "model": model})

    def research_status(self, request_id: str) -> tuple[int, dict[str, Any], float]:
        """GET /research/{request_id}."""
        return self.request_json("GET", f"/research/{request_id}", None)


def _build_parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--key-file", default=argparse.SUPPRESS, help="Optional path to key file (default: chabi/tavily.txt).")
    common.add_argument("--keyless", action="store_true", default=argparse.SUPPRESS, help="Use keyless mode (Search/Extract only).")
    common.add_argument("--timeout", type=float, default=argparse.SUPPRESS, help="HTTP timeout in seconds.")
    common.add_argument("--out", default=argparse.SUPPRESS, help="Write JSON response to this file instead of printing body.")

    p = argparse.ArgumentParser(
        description="Zero-secret Tavily REST API helper (reads chabi/tavily.txt in-memory).",
        parents=[common],
    )
    p.set_defaults(key_file=None, keyless=False, timeout=60.0, out=None)

    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("usage", parents=[common], help="Check Tavily account plan and credit usage (GET /usage).")

    ps = sub.add_parser("search", parents=[common], help="Run Tavily web search (POST /search).")
    ps.add_argument("query", help="Search query string.")
    ps.add_argument("--depth", choices=("basic", "advanced", "fast", "ultra-fast"), default="basic")
    ps.add_argument("--topic", choices=("general", "news", "finance"), default="general")
    ps.add_argument("--max-results", type=int, default=5)
    ps.add_argument("--include-answer", action="store_true")
    ps.add_argument("--include-raw-content", action="store_true")
    ps.add_argument("--include-domain", action="append", default=None)
    ps.add_argument("--exclude-domain", action="append", default=None)
    ps.add_argument("--time-range", default=None)

    pe = sub.add_parser("extract", parents=[common], help="Extract clean content from URL(s) (POST /extract).")
    pe.add_argument("urls", nargs="+", help="One or more URLs to extract.")
    pe.add_argument("--depth", choices=("basic", "advanced"), default="basic")
    pe.add_argument("--format", choices=("markdown", "text"), default="markdown")
    pe.add_argument("--query", default=None)

    pm = sub.add_parser("map", parents=[common], help="Map URLs on a site (POST /map).")
    pm.add_argument("url")
    pm.add_argument("--max-depth", type=int, default=1)
    pm.add_argument("--max-breadth", type=int, default=20)
    pm.add_argument("--limit", type=int, default=50)
    pm.add_argument("--instructions", default=None)

    pc = sub.add_parser("crawl", parents=[common], help="Crawl a site (POST /crawl).")
    pc.add_argument("url")
    pc.add_argument("--max-depth", type=int, default=1)
    pc.add_argument("--max-breadth", type=int, default=20)
    pc.add_argument("--limit", type=int, default=20)
    pc.add_argument("--depth", choices=("basic", "advanced"), default="basic")
    pc.add_argument("--format", choices=("markdown", "text"), default="markdown")
    pc.add_argument("--instructions", default=None)

    pr = sub.add_parser("research", parents=[common], help="Start async Tavily Research job (POST /research).")
    pr.add_argument("input_text")
    pr.add_argument("--model", choices=("mini", "pro", "auto"), default="auto")

    prs = sub.add_parser("research-status", parents=[common], help="Poll Tavily Research job (GET /research/<id>).")
    prs.add_argument("request_id")

    return p


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    client = TavilyClient(key_file=args.key_file, keyless=args.keyless, timeout=args.timeout)

    if args.cmd == "usage":
        status, data, elapsed_ms = client.usage()
    elif args.cmd == "search":
        status, data, elapsed_ms = client.search(
            args.query,
            search_depth=args.depth,
            topic=args.topic,
            max_results=args.max_results,
            include_answer=args.include_answer,
            include_raw_content=args.include_raw_content,
            include_domains=args.include_domain,
            exclude_domains=args.exclude_domain,
            time_range=args.time_range,
        )
    elif args.cmd == "extract":
        status, data, elapsed_ms = client.extract(
            args.urls,
            extract_depth=args.depth,
            format=args.format,
            query=args.query,
        )
    elif args.cmd == "map":
        status, data, elapsed_ms = client.map_site(
            args.url,
            max_depth=args.max_depth,
            max_breadth=args.max_breadth,
            limit=args.limit,
            instructions=args.instructions,
        )
    elif args.cmd == "crawl":
        status, data, elapsed_ms = client.crawl(
            args.url,
            max_depth=args.max_depth,
            max_breadth=args.max_breadth,
            limit=args.limit,
            instructions=args.instructions,
            extract_depth=args.depth,
            format=args.format,
        )
    elif args.cmd == "research":
        status, data, elapsed_ms = client.research(args.input_text, model=args.model)
    elif args.cmd == "research-status":
        status, data, elapsed_ms = client.research_status(args.request_id)
    else:
        raise ValueError(f"Unknown command: {args.cmd}")

    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        meta = {
            "http_status": status,
            "elapsed_ms": round(elapsed_ms, 2),
            "cmd": args.cmd,
            "key_source": client.key_source,
            "out": str(out_path),
            "bytes_written": out_path.stat().st_size,
            "usage": data.get("usage") if isinstance(data, dict) else None,
        }
        print(json.dumps(meta, indent=2))
    else:
        print(json.dumps({"http_status": status, "elapsed_ms": round(elapsed_ms, 2), "data": data}, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
