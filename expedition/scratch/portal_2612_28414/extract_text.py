#!/usr/bin/env python3
"""Extract readable text + LaTeX math from LaTeXML HTML (arXiv 2612.28414v1).

stdlib only; run with python3 -I -B.
"""
from __future__ import annotations

import html as htmllib
import json
import re
import sys
from html.parser import HTMLParser


class LatexmlTextExtractor(HTMLParser):
    """Convert LaTeXML HTML to linear text, keeping math as $...$ (alttext)."""

    SCRIPT_MATH_TAGS = {"math", "svg"}
    SKIP_TAGS = {"script", "style", "head", "nav"}
    BLOCK_TAGS = {"p", "div", "section", "h1", "h2", "h3", "h4", "h5", "h6",
                  "li", "tr", "table", "blockquote", "figure", "figcaption",
                  "article", "aside", "footer", "dl", "dt", "dd"}

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.out: list[str] = []
        self.skip_depth = 0
        self.in_math = 0
        self.cur_alttext: list[str] = []
        self.section_depth = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in self.SKIP_TAGS:
            self.skip_depth += 1
            return
        if self.skip_depth:
            return
        if tag == "math":
            self.in_math += 1
            alt = a.get("alttext", "")
            mode = a.get("display", "inline")
            self.cur_alttext.append(alt)
            self.out.append(("$\\displaystyle " if mode == "block" else "$") + alt + "$")
            # note: alttext holds original LaTeX
            if mode == "block":
                self.out.append("\n")
            return
        if tag in ("h1", "h2", "h3", "h4", "h5", "h6"):
            lvl = int(tag[1])
            self.out.append("\n" + "#" * lvl + " ")
        elif tag in ("p", "li", "blockquote", "figcaption", "dt", "dd"):
            self.out.append("\n")
        elif tag == "br":
            self.out.append("\n")
        elif tag == "tr":
            self.out.append("\n| ")
        elif tag in ("td", "th"):
            self.out.append(" | ")
        elif tag == "section":
            self.out.append("\n\n")
        if a.get("class", "") == "ltx_bibliography":
            self.out.append("\n\n## BIBLIOGRAPHY\n")

    def handle_endtag(self, tag):
        if tag in self.SKIP_TAGS:
            self.skip_depth = max(0, self.skip_depth - 1)
            return
        if self.skip_depth:
            return
        if tag == "math":
            self.in_math = max(0, self.in_math - 1)
            return
        if tag in self.BLOCK_TAGS:
            self.out.append("\n")

    def handle_data(self, data):
        if self.skip_depth or self.in_math:
            return
        self.out.append(data)


def main() -> int:
    src = "raw_paper.html"
    dst = "raw_paper.txt"
    with open(src, "r", encoding="utf-8") as f:
        doc = f.read()
    p = LatexmlTextExtractor()
    p.feed(doc)
    p.close()
    text = "".join(p.out)
    # collapse excessive blank lines / spaces
    text = re.sub(r"[ \t]+", " ", text)
    text = re.sub(r"\n\s*\n\s*\n+", "\n\n", text)
    # fixup common LaTeXML artefacts: keep readable
    text = htmllib.unescape(text)
    # Collapse spaces before punctuation
    text = re.sub(r"\s+([,.;:!?)\]])", r"\1", text)
    text = re.sub(r"([(])\s+", r"\1", text)
    with open(dst, "w", encoding="utf-8") as f:
        f.write(text)
    nlines = text.count("\n") + 1
    nmath = text.count("$")
    print(f"wrote {dst}: {len(text)} chars, {nlines} lines, {nmath} '$' markers")

    # metadata
    title = re.search(r"<title>(.*?)</title>", doc, re.S)
    abstract = re.search(r'<meta name="citation_abstract" content="(.*?)"', doc, re.S)
    m = {
        "arxiv_id": "2612.28414v1",
        "url_abs": "https://arxiv.org/abs/2612.28414v1",
        "url_html": "https://arxiv.org/html/2612.28414v1",
        "title": htmllib.unescape(title.group(1)).replace("\n", " ") if title else None,
        "authors": re.findall(r'<meta name="citation_author" content="([^"]+)"', doc),
        "date": (re.search(r'<meta name="citation_date" content="([^"]+)"', doc) or [None, None])[1],
        "arxiv_id_tag": (re.search(r'<meta name="citation_arxiv_id" content="([^"]+)"', doc) or [None, None])[1],
        "subjects": re.findall(r'<meta name="citation_subjects" content="([^"]+)"', doc) or (re.search(r'<meta name="citation_subject" content="([^"]+)"', doc) or [None, None])[1],
        "msc": (re.search(r'<meta name="citation_msc" content="([^"]+)"', doc) or [None, None])[1],
        "doi": (re.search(r'<meta name="citation_doi" content="([^"]+)"', doc) or [None, None])[1],
        "abstract": htmllib.unescape(abstract.group(1))[:6000] if abstract else None,
    }
    with open("raw_paper_meta.json", "w", encoding="utf-8") as f:
        json.dump(m, f, indent=2, ensure_ascii=False)
    print(json.dumps(m, indent=2, ensure_ascii=False)[:2000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
