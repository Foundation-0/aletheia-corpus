#!/usr/bin/env python3
"""Lossless HTML->text for arXiv HTML (LaTeXML) pages.
Preserves structure: headings, paragraphs, math alttext, links, lists, tables.
"""
import html.parser
import re
import sys

VOID = {"br", "hr", "img", "input", "meta", "link"}
BLOCK = {"p", "div", "section", "article", "header", "footer", "table", "tr",
         "ul", "ol", "li", "h1", "h2", "h3", "h4", "h5", "h6", "figure",
         "figcaption", "blockquote", "pre", "dl", "dt", "dd"}


class TextExtractor(html.parser.HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = []
        self.links = []          # (href, text)
        self._href_stack = []    # stack of current hrefs
        self._buf = []           # text buffer for current link
        self._skip_depth = 0     # inside script/style
        self._math_alt = None    # capture alttext of math tags

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("script", "style"):
            self._skip_depth += 1
            return
        if self._skip_depth:
            return
        if tag == "math" and "alttext" in a:
            # LaTeXML: alttext holds the TeX source — lossless math
            self.out.append(" [MATH: " + a["alttext"] + "] ")
        if tag == "a" and "href" in a:
            self._href_stack.append(a["href"])
            self._buf.append([])
        if tag in BLOCK:
            self.out.append("\n")
        if tag == "li":
            self.out.append(" - ")
        if tag == "br":
            self.out.append("\n")
        if tag in ("td", "th"):
            self.out.append(" | ")

    def handle_endtag(self, tag):
        if tag in ("script", "style"):
            self._skip_depth = max(0, self._skip_depth - 1)
            return
        if self._skip_depth:
            return
        if tag == "a" and self._href_stack:
            href = self._href_stack.pop()
            text = "".join(self._buf.pop()).strip()
            if href and not href.startswith("#"):
                self.links.append((href, text))
                self.out.append(f" [LINK: {text} -> {href}] ")
        if tag in BLOCK:
            self.out.append("\n")

    def handle_data(self, data):
        if self._skip_depth:
            return
        self.out.append(data)
        if self._buf:
            self._buf[-1].append(data)


def main(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        raw = f.read()
    p = TextExtractor()
    p.feed(raw)
    text = "".join(p.out)
    # collapse >2 blank lines, strip trailing spaces
    text = re.sub(r"[ \t]+\n", "\n", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    # dedup links preserving order
    seen = set()
    uniq = []
    for h, t in p.links:
        if h not in seen:
            seen.add(h)
            uniq.append((h, t))
    return text, uniq


if __name__ == "__main__":
    text, links = main(sys.argv[1])
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        f.write(text)
    with open(sys.argv[3], "w", encoding="utf-8") as f:
        for h, t in links:
            f.write(f"{h}\t{t}\n")
    print(f"text_chars={len(text)} unique_links={len(links)}")
