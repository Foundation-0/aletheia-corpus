#!/usr/bin/env python3
"""Stdlib HTML -> text extractor for Wave-32 portal excavation (public-only)."""
import sys
import re
from html.parser import HTMLParser
from html import unescape


class Extractor(HTMLParser):
    SKIP = {"script", "style", "noscript", "svg", "head"}
    BLOCK = {"p", "div", "section", "article", "li", "tr", "br", "h1", "h2",
             "h3", "h4", "h5", "h6", "table", "ul", "ol", "blockquote", "figcaption"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []
        self.skip_depth = 0
        self.links = []
        self.cur_href = None

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip_depth += 1
        d = dict(attrs)
        if tag == "a" and d.get("href"):
            self.cur_href = d["href"]
        if tag in self.BLOCK:
            self.parts.append("\n")
        if tag in ("h1", "h2", "h3", "h4"):
            self.parts.append("\n## ")

    def handle_endtag(self, tag):
        if tag in self.SKIP and self.skip_depth > 0:
            self.skip_depth -= 1
        if tag == "a" and self.cur_href is not None:
            self.cur_href = None
        if tag in self.BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if self.skip_depth == 0:
            self.parts.append(data)
            if self.cur_href is not None:
                self.links.append((self.cur_href, data.strip()))


def main():
    path = sys.argv[1]
    with open(path, encoding="utf-8", errors="replace") as f:
        raw = f.read()
    ex = Extractor()
    ex.feed(raw)
    text = "".join(ex.parts)
    text = unescape(text)
    text = re.sub(r"[ \t]+", " ", text)
    text = re.sub(r"\n\s*\n\s*\n+", "\n\n", text)
    text = "\n".join(line.strip() for line in text.splitlines())
    text = re.sub(r"\n{3,}", "\n\n", text).strip()
    mode = sys.argv[2] if len(sys.argv) > 2 else "text"
    if mode == "links":
        seen = set()
        for href, label in ex.links:
            if href in seen:
                continue
            seen.add(href)
            print(f"{href}\t{label[:80]}")
    else:
        print(text)


if __name__ == "__main__":
    main()
