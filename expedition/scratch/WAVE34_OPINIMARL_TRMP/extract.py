#!/usr/bin/env python3
"""Stdlib HTML -> text + outbound-link extraction for Wave-34 Track B portals.

Preserves arXiv <math alttext="..."> LaTeX so exact operators survive extraction.
Usage: python3 -I -B extract.py <in.html> <base_url> <out_prefix>
Writes <out_prefix>.txt and <out_prefix>.links.json
"""
from __future__ import annotations

import json
import sys
from html.parser import HTMLParser
from urllib.parse import urljoin, urldefrag

BLOCK = {
    "p", "div", "section", "article", "header", "footer", "li", "ul", "ol",
    "h1", "h2", "h3", "h4", "h5", "h6", "table", "tr", "td", "th", "br",
    "figure", "figcaption", "blockquote", "pre", "hr", "dt", "dd", "dl",
}
SKIP = {"script", "style", "noscript", "template", "svg", "head"}


class Extractor(HTMLParser):
    def __init__(self, base: str) -> None:
        super().__init__(convert_charrefs=True)
        self.base = base
        self.parts: list[str] = []
        self.links: list[dict] = []
        self.images: list[dict] = []
        self.skip_depth = 0
        self.math_depth = 0
        self.title = ""
        self._in_title = False
        self._link_text: list[str] = []
        self._cur_href: str | None = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in SKIP:
            self.skip_depth += 1
            return
        if self.skip_depth:
            return
        if tag == "title":
            self._in_title = True
        if tag == "math":
            alt = a.get("alttext")
            if alt:
                self.parts.append(" $" + alt.strip() + "$ ")
                self.math_depth += 1
            return
        if self.math_depth:
            return
        if tag == "a" and a.get("href"):
            href = urldefrag(urljoin(self.base, a["href"]))[0]
            self._cur_href = href
            self._link_text = []
        if tag == "img":
            src = a.get("src") or ""
            if src:
                self.images.append({
                    "src": urljoin(self.base, src),
                    "alt": a.get("alt", ""),
                })
        if tag in BLOCK:
            self.parts.append("\n")
        if tag in ("h1", "h2", "h3", "h4"):
            self.parts.append("\n## ")

    def handle_endtag(self, tag):
        if tag in SKIP:
            if self.skip_depth:
                self.skip_depth -= 1
            return
        if self.skip_depth:
            return
        if tag == "title":
            self._in_title = False
        if tag == "math":
            if self.math_depth:
                self.math_depth -= 1
            return
        if self.math_depth:
            return
        if tag == "a" and self._cur_href is not None:
            text = " ".join("".join(self._link_text).split())
            self.links.append({"url": self._cur_href, "text": text[:200]})
            self._cur_href = None
            self._link_text = []
        if tag in BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if self.skip_depth:
            return
        if self._in_title:
            self.title += data
        if self.math_depth:
            return
        if self._cur_href is not None:
            self._link_text.append(data)
        self.parts.append(data)


def main() -> int:
    src, base, prefix = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(src, encoding="utf-8", errors="replace") as fh:
        html = fh.read()
    ex = Extractor(base)
    ex.feed(html)
    ex.close()
    text = "".join(ex.parts)
    lines = [" ".join(ln.split()) for ln in text.splitlines()]
    cleaned: list[str] = []
    blank = 0
    for ln in lines:
        if ln:
            cleaned.append(ln)
            blank = 0
        else:
            blank += 1
            if blank == 1:
                cleaned.append("")
    with open(prefix + ".txt", "w", encoding="utf-8") as fh:
        fh.write("\n".join(cleaned).strip() + "\n")
    seen: set[str] = set()
    uniq = []
    for lk in ex.links:
        if lk["url"] not in seen:
            seen.add(lk["url"])
            uniq.append(lk)
    with open(prefix + ".links.json", "w", encoding="utf-8") as fh:
        json.dump({"title": ex.title.strip(), "base": base, "links": uniq,
                   "images": ex.images}, fh, indent=1)
    print(f"{prefix}: title={ex.title.strip()[:90]!r} text_chars={sum(len(l) for l in cleaned)} links={len(uniq)} images={len(ex.images)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
