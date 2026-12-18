#!/usr/bin/env python3
"""Stdlib HTML->text for arXiv HTML: preserves TeX from MathML alttext, keeps table structure."""
import html, re, sys
from html.parser import HTMLParser

VOID = {"br", "hr", "img", "meta", "link", "input"}
BLOCK = {"p", "div", "section", "h1", "h2", "h3", "h4", "h5", "h6", "li", "tr", "table",
         "figure", "figcaption", "ul", "ol", "blockquote", "pre", "header", "footer"}

class P(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = []
        self.skip = 0
        self.in_math = False
        self.math_alt = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("script", "style"):
            self.skip += 1
        if tag == "math":
            self.in_math = True
            self.math_alt = a.get("alttext")
            if self.math_alt:
                self.out.append(" $" + self.math_alt + "$ ")
        if tag in BLOCK and not self.in_math:
            self.out.append("\n")
        if tag == "br":
            self.out.append("\n")
        if tag in ("td", "th"):
            self.out.append(" | ")
        if tag == "img" and a.get("alt"):
            self.out.append(" [IMG: " + a["alt"][:200] + "] ")

    def handle_endtag(self, tag):
        if tag in ("script", "style") and self.skip > 0:
            self.skip -= 1
        if tag == "math":
            self.in_math = False
            self.math_alt = None
        if tag in BLOCK and not self.in_math:
            self.out.append("\n")

    def handle_data(self, data):
        if self.skip or self.in_math:
            return
        self.out.append(data)

src, dst = sys.argv[1], sys.argv[2]
p = P()
p.feed(open(src, encoding="utf-8").read())
text = "".join(p.out)
text = html.unescape(text)
text = re.sub(r"[ \t]+", " ", text)
text = re.sub(r"\n\s*\n+", "\n\n", text)
open(dst, "w", encoding="utf-8").write(text)
print("wrote", dst, len(text), "chars")
