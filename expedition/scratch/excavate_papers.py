#!/usr/bin/env python3
"""Read-only public portal fetcher and HTML stripper for ext-scout-papers.

Fetches public URLs via standard HTTP GET, checks for anti-bot/CAPTCHA gates
without bypassing them, extracts clean text + metadata + outbound links, and
writes bounded summaries to scratch/ext_papers_raw/.
"""
from __future__ import annotations

import hashlib
import html
import json
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from html.parser import HTMLParser
from pathlib import Path
from typing import Any

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_papers_raw")

CAPTCHA_MARKERS = (
    "cf-turnstile",
    "challenges.cloudflare.com",
    "g-recaptcha",
    "h-captcha",
    "verify you are human",
    "just a moment...",
    "attention required! | cloudflare",
    "captcha-delivery",
)


class CleanHTMLParser(HTMLParser):
    """Extract clean readable text, title, meta tags, headings, and outbound links."""

    SKIP_TAGS = frozenset({"script", "style", "noscript", "svg", "template"})
    BLOCK_TAGS = frozenset({
        "p", "div", "section", "article", "header", "footer", "main", "aside",
        "h1", "h2", "h3", "h4", "h5", "h6", "li", "tr", "blockquote", "pre", "br", "hr",
    })

    def __init__(self, base_url: str) -> None:
        super().__init__(convert_charrefs=True)
        self.base_url = base_url
        self.skip_depth = 0
        self.in_title = False
        self.title_parts: list[str] = []
        self.meta: dict[str, list[str]] = {}
        self.text_chunks: list[str] = []
        self.links: list[dict[str, str]] = []
        self._curr_href: str | None = None
        self._curr_link_text: list[str] = []
        self._in_math = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        t = tag.lower()
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        if t in self.SKIP_TAGS:
            self.skip_depth += 1
            return
        if self.skip_depth > 0:
            return
        if t == "title":
            self.in_title = True
        elif t == "meta":
            key = attr_map.get("name") or attr_map.get("property") or ""
            val = attr_map.get("content") or ""
            if key and val:
                self.meta.setdefault(key, []).append(val)
        elif t == "a":
            href = attr_map.get("href", "").strip()
            if href and not href.startswith(("javascript:", "mailto:", "#")):
                abs_url = urllib.parse.urljoin(self.base_url, href)
                self._curr_href = abs_url
                self._curr_link_text = []
        elif t in {"h1", "h2", "h3", "h4"}:
            self.text_chunks.append(f"\n\n## [{t.upper()}] ")
        elif t in self.BLOCK_TAGS:
            self.text_chunks.append("\n")
        if t == "math":
            self._in_math += 1

    def handle_endtag(self, tag: str) -> None:
        t = tag.lower()
        if t in self.SKIP_TAGS:
            if self.skip_depth > 0:
                self.skip_depth -= 1
            return
        if self.skip_depth > 0:
            return
        if t == "title":
            self.in_title = False
        elif t == "a" and self._curr_href is not None:
            ltext = " ".join("".join(self._curr_link_text).split())
            self.links.append({"url": self._curr_href, "text": ltext[:160]})
            self._curr_href = None
            self._curr_link_text = []
        elif t in self.BLOCK_TAGS:
            self.text_chunks.append("\n")
        if t == "math" and self._in_math > 0:
            self._in_math -= 1

    def handle_data(self, data: str) -> None:
        if self.skip_depth > 0:
            return
        if self.in_title:
            self.title_parts.append(data)
        if self._curr_href is not None:
            self._curr_link_text.append(data)
        self.text_chunks.append(data)

    def get_clean_text(self) -> str:
        raw = "".join(self.text_chunks)
        lines = []
        for line in raw.splitlines():
            collapsed = " ".join(line.split())
            if collapsed:
                lines.append(collapsed)
        # Preserve paragraph breaks for headings
        out_lines: list[str] = []
        for ln in lines:
            if ln.startswith("## [H"):
                out_lines.append("")
                out_lines.append(ln)
            else:
                out_lines.append(ln)
        return "\n".join(out_lines)


def fetch_url(url: str, timeout: int = 25) -> dict[str, Any]:
    headers = {
        "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }
    req = urllib.request.Request(url, headers=headers, method="GET")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            status = getattr(resp, "status", 200)
            final_url = resp.geturl()
            ctype = resp.headers.get("Content-Type", "")
            raw_bytes = resp.read(10 * 1024 * 1024)  # 10 MB cap
            charset = "utf-8"
            m = re.search(r"charset=([^\s;]+)", ctype, re.I)
            if m:
                charset = m.group(1).strip("\"'")
            body = raw_bytes.decode(charset, errors="replace")
            return {
                "ok": True,
                "status": status,
                "final_url": final_url,
                "content_type": ctype,
                "bytes": len(raw_bytes),
                "sha256": hashlib.sha256(raw_bytes).hexdigest(),
                "body": body,
            }
    except urllib.error.HTTPError as exc:
        err_body = exc.read(65536).decode("utf-8", errors="replace") if exc.fp else ""
        return {
            "ok": False,
            "status": exc.code,
            "final_url": exc.geturl(),
            "error": f"HTTPError {exc.code}: {exc.reason}",
            "body": err_body,
        }
    except Exception as exc:
        return {
            "ok": False,
            "status": None,
            "final_url": url,
            "error": f"{type(exc).__name__}: {exc}",
            "body": "",
        }


def detect_gate(body: str) -> str | None:
    low = body[:25000].lower()
    for marker in CAPTCHA_MARKERS:
        if marker in low:
            return marker
    return None


def classify_links(links: list[dict[str, str]], source_url: str) -> dict[str, list[dict[str, str]]]:
    cats: dict[str, list[dict[str, str]]] = {
        "github": [],
        "huggingface": [],
        "arxiv": [],
        "code_data_other": [],
        "internal_or_nav": [],
        "external_other": [],
    }
    seen: set[str] = set()
    src_host = urllib.parse.urlparse(source_url).netloc.lower()
    for item in links:
        u = item["url"]
        u_clean = u.split("#", 1)[0]
        if not u_clean or u_clean in seen:
            continue
        seen.add(u_clean)
        parsed = urllib.parse.urlparse(u_clean)
        host = parsed.netloc.lower()
        low = u_clean.lower()
        entry = {"url": u_clean, "text": item["text"]}
        if "github.com" in host or "gitlab.com" in host:
            cats["github"].append(entry)
        elif "huggingface.co" in host or "hf.co" in host:
            cats["huggingface"].append(entry)
        elif "arxiv.org" in host or "ar5iv" in host:
            cats["arxiv"].append(entry)
        elif any(k in low for k in ("zenodo", "figshare", "kaggle", "osf.io", "wandb", "colab", "github.io", "readthedocs")):
            cats["code_data_other"].append(entry)
        elif host == src_host:
            cats["internal_or_nav"].append(entry)
        else:
            cats["external_other"].append(entry)
    return cats


def process_target(slug: str, url: str) -> dict[str, Any]:
    res = fetch_url(url)
    gate = detect_gate(res.get("body", ""))
    meta_out: dict[str, Any] = {
        "slug": slug,
        "requested_url": url,
        "ok": res["ok"] and gate is None,
        "status": res.get("status"),
        "final_url": res.get("final_url"),
        "content_type": res.get("content_type"),
        "bytes": res.get("bytes", 0),
        "sha256": res.get("sha256"),
        "gate_detected": gate,
        "error": res.get("error"),
    }
    if gate is not None:
        meta_out["ok"] = False
        meta_out["error"] = f"GATED ({gate})"
        return meta_out

    body = res.get("body", "")
    if not body:
        return meta_out

    parser = CleanHTMLParser(res.get("final_url") or url)
    parser.feed(body)
    parser.close()
    clean_text = parser.get_clean_text()

    # Also find plain-text URLs (GitHub/HF/arXiv) mentioned in text even if unlinked
    text_urls = sorted(set(re.findall(r"https?://[^\s<>\"')\]]+", clean_text)))
    all_links = list(parser.links)
    for tu in text_urls:
        all_links.append({"url": tu.rstrip(".,;:"), "text": "[plain-text-url]"})

    categorized = classify_links(all_links, res.get("final_url") or url)

    text_path = OUT_DIR / f"{slug}.txt"
    text_path.write_text(clean_text, encoding="utf-8")

    links_path = OUT_DIR / f"{slug}_links.json"
    links_path.write_text(json.dumps(categorized, indent=2), encoding="utf-8")

    meta_out["title"] = " ".join("".join(parser.title_parts).split())
    meta_out["citation_meta"] = {k: v for k, v in parser.meta.items() if k.startswith(("citation_", "og:", "dc.", "description", "author"))}
    meta_out["clean_lines"] = len(clean_text.splitlines())
    meta_out["clean_chars"] = len(clean_text)
    meta_out["text_path"] = str(text_path)
    meta_out["links_path"] = str(links_path)
    meta_out["link_counts"] = {k: len(v) for k, v in categorized.items()}
    return meta_out


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    targets = [
        ("arxiv_2611_12880v1_html", "https://arxiv.org/html/2611.12880v1"),
        ("arxiv_2611_12880v1_abs", "https://arxiv.org/abs/2611.12880v1"),
        ("arxiv_2611_11862v1_html", "https://arxiv.org/html/2611.11862v1"),
        ("arxiv_2611_11862v1_abs", "https://arxiv.org/abs/2611.11862v1"),
        ("lila_open_endedness", "https://www.lila.ai/news/a-new-synthesis-for-the-field-of-open-endedness"),
    ]
    if len(sys.argv) > 1:
        # Allow passing extra slug=url pairs for depth-2 triage
        targets = []
        for arg in sys.argv[1:]:
            if "=" in arg:
                s, u = arg.split("=", 1)
                targets.append((s, u))
    summary = []
    for slug, url in targets:
        info = process_target(slug, url)
        summary.append(info)
    summary_path = OUT_DIR / ("summary_extra.json" if len(sys.argv) > 1 else "summary.json")
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
