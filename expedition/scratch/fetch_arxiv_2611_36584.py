#!/usr/bin/env python3
"""Fetch arXiv 2611.36584v1 (HTML + abs + LaTeX source if available), extract text & outbound links (SOP-18)."""
from __future__ import annotations

import html
import json
import os
import re
import tarfile
import urllib.request
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
SCRATCH = EXP / "scratch"
CACHE_DIR = Path.home() / ".cache" / "arxiv-2611.36584v1"
CACHE_DIR.mkdir(parents=True, exist_ok=True)

HEADERS = {"User-Agent": "AletheiaResearchBot/1.0 (academic archival; public read-only)"}


def fetch(url: str, dest: Path) -> bytes:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=45) as resp:
        data = resp.read()
    dest.write_bytes(data)
    return data


def strip_html_to_md(raw_html: str) -> tuple[str, list[str]]:
    # Extract all href/src links before stripping tags
    links = sorted(set(re.findall(r'https?://[^\s"\'<>)\]]+', raw_html)))
    # Keep article or main body if present
    m = re.search(r"<article\b[^>]*>(.*?)</article>", raw_html, flags=re.S | re.I)
    body = m.group(1) if m else raw_html
    # Remove script/style/nav/svg
    body = re.sub(r"<(script|style|nav|header|footer)\b[^>]*>.*?</\1>", "", body, flags=re.S | re.I)
    # Preserve alt text on math / annotation TeX where available
    body = re.sub(
        r'<annotation\b[^>]*encoding="application/x-tex"[^>]*>(.*?)</annotation>',
        lambda m: f" ${{ {html.unescape(m.group(1)).strip()} }}$ ",
        body,
        flags=re.S | re.I,
    )
    # Remove duplicate mathml presentation tags inside <math> after annotation extraction?
    # Simpler: replace <math ...>...</math> with its x-tex annotation if present
    def replace_math(match: re.Match[str]) -> str:
        block = match.group(0)
        ann = re.search(r'<annotation\b[^>]*encoding="application/x-tex"[^>]*>(.*?)</annotation>', block, flags=re.S | re.I)
        if ann:
            tex = html.unescape(ann.group(1)).strip()
            tex = re.sub(r"\s+", " ", tex)
            return f" ${tex}$ "
        alt = re.search(r'alttext="([^"]+)"', block, flags=re.I)
        if alt:
            return f" ${html.unescape(alt.group(1)).strip()}$ "
        return block

    body = re.sub(r"<math\b[^>]*>.*?</math>", replace_math, body, flags=re.S | re.I)
    # Structural newlines for headings & paragraphs
    for i in range(1, 7):
        body = re.sub(rf"<h{i}\b[^>]*>(.*?)</h{i}>", lambda m, lvl=i: f"\n\n{'#' * lvl} {m.group(1)}\n\n", body, flags=re.S | re.I)
    body = re.sub(r"</?(p|div|section|li|tr|br|blockquote|figcaption)\b[^>]*>", "\n", body, flags=re.I)
    body = re.sub(r"<[^>]+>", "", body)
    text = html.unescape(body)
    text = re.sub(r"[ \t]+", " ", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip(), links


def main() -> None:
    html_url = "https://arxiv.org/html/2611.36584v1"
    abs_url = "https://arxiv.org/abs/2611.36584v1"
    eprint_url = "https://arxiv.org/e-print/2611.36584v1"

    abs_bytes = fetch(abs_url, CACHE_DIR / "abs.html")
    abs_str = abs_bytes.decode("utf-8", errors="replace")
    title_m = re.search(r'<meta name="citation_title" content="([^"]+)"', abs_str)
    title = html.unescape(title_m.group(1)) if title_m else "UNKNOWN"
    authors = [html.unescape(a) for a in re.findall(r'<meta name="citation_author" content="([^"]+)"', abs_str)]
    date_m = re.search(r'<meta name="citation_date" content="([^"]+)"', abs_str)
    pub_date = date_m.group(1) if date_m else "UNKNOWN"
    abs_block = re.search(r'<blockquote class="abstract[^>]*>(.*?)</blockquote>', abs_str, flags=re.S)
    abstract = html.unescape(re.sub(r"<[^>]+>", "", abs_block.group(1))).replace("Abstract:", "").strip() if abs_block else ""
    abstract = re.sub(r"\s+", " ", abstract)

    html_ok = False
    md_text = ""
    links: list[str] = []
    try:
        html_bytes = fetch(html_url, CACHE_DIR / "paper.html")
        md_text, links = strip_html_to_md(html_bytes.decode("utf-8", errors="replace"))
        html_ok = True
    except Exception as e:
        md_text = f"[HTML fetch error: {e}]"

    # Also grab LaTeX source archive if available for exact math inspection
    tex_files: list[str] = []
    try:
        ep_path = CACHE_DIR / "eprint.tar.gz"
        fetch(eprint_url, ep_path)
        src_dir = CACHE_DIR / "src"
        src_dir.mkdir(exist_ok=True)
        if tarfile.is_tarfile(ep_path):
            with tarfile.open(ep_path, "r:*") as tf:
                for member in tf.getmembers():
                    if member.isfile() and not member.name.startswith("/") and ".." not in member.name:
                        tf.extract(member, src_dir, filter="data")
            tex_files = sorted(str(p.relative_to(src_dir)) for p in src_dir.rglob("*.tex"))
            for p in src_dir.rglob("*.tex"):
                t = p.read_text(encoding="utf-8", errors="replace")
                links.extend(re.findall(r"https?://[^\s}\"')<>\\]+", t))
            links = sorted(set(links))
    except Exception as e:
        tex_files = [f"[e-print fetch note: {e}]"]

    # Filter interesting external links (code/datasets/repos/sibling papers)
    noise_domains = ("www.w3.org", "schemas.", "arxiv.org/static", "creativecommons.org", "orcid.org", "cdn.jsdelivr", "fonts.googleapis", "mathjax")
    interesting_links = [u for u in links if not any(nd in u for nd in noise_domains)]
    code_links = [u for u in interesting_links if any(k in u.lower() for k in ("github.com", "gitlab.com", "huggingface.co", "zenodo.org", "osf.io", "codeberg.org"))]
    arxiv_links = [u for u in interesting_links if "arxiv.org" in u.lower()]

    out_md = SCRATCH / "PORTAL_ARXIV_2611_36584.md"
    header = (
        f"# Portal arXiv:2611.36584v1 — {title}\n\n"
        f"- **URL**: {html_url}\n"
        f"- **Authors**: {', '.join(authors)}\n"
        f"- **Date**: {pub_date}\n"
        f"- **HTML Extracted**: {html_ok} | **TeX Source Files**: {tex_files}\n"
        f"- **Code/Repo Links ({len(code_links)})**: {code_links}\n"
        f"- **Total Non-Noise Outbound Links**: {len(interesting_links)} (arXiv refs: {len(arxiv_links)})\n\n"
        f"## Abstract\n\n{abstract}\n\n"
        f"## Extracted Paper Body (LaTeX-preserved)\n\n"
    )
    out_md.write_text(header + md_text + "\n", encoding="utf-8")

    links_json = SCRATCH / "PORTAL_ARXIV_2611_36584_LINKS.json"
    links_json.write_text(
        json.dumps(
            {
                "arxiv_id": "2611.36584v1",
                "title": title,
                "authors": authors,
                "date": pub_date,
                "abstract": abstract,
                "tex_files": tex_files,
                "code_links": code_links,
                "arxiv_links": arxiv_links[:100],
                "all_interesting_links": interesting_links[:200],
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    # Print strictly bounded summary (<= 18 lines)
    print(f"TITLE: {title}")
    print(f"AUTHORS: {', '.join(authors[:8])}{'...' if len(authors)>8 else ''}")
    print(f"DATE: {pub_date} | HTML_OK: {html_ok} | TEX_FILES: {tex_files[:5]}")
    print(f"OUT_MD: {out_md.name} ({out_md.stat().st_size} B, {len(out_md.read_text().splitlines())} lines)")
    print(f"CODE_LINKS ({len(code_links)}): {code_links[:8]}")
    print(f"ABSTRACT: {abstract[:500]}")


if __name__ == "__main__":
    main()
