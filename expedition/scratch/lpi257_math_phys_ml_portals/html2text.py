#!/usr/bin/env python3
"""Stdlib HTML to text converter keeping LaTeX alttext from MathML (arXiv LaTeXML)."""
import re
import sys
from html.parser import HTMLParser

BLOCK_TAGS = {
    "p", "div", "section", "article", "header", "footer", "table", "tr", "li", "ul", "ol",
    "h1", "h2", "h3", "h4", "h5", "h6", "figure", "figcaption", "blockquote", "pre", "br", "hr",
    "dt", "dd", "dl", "nav", "main", "aside", "form", "fieldset",
}
SKIP_TAGS = {"script", "style", "head", "svg", "button", "select", "textarea"}


class TextExtract(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.parts: list[str] = []
        self.skip_depth = 0
        self.math_depth = 0
        self.math_alt = ""

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in SKIP_TAGS:
            self.skip_depth += 1
            return
        if self.skip_depth:
            return
        if tag == "math":
            self.math_depth += 1
            if self.math_depth == 1:
                d = dict(attrs)
                self.math_alt = d.get("alttext") or ""
            return
        if self.math_depth:
            return
        if tag in BLOCK_TAGS:
            self.parts.append("\n")

    def handle_endtag(self, tag: str) -> None:
        if tag in SKIP_TAGS:
            if self.skip_depth:
                self.skip_depth -= 1
            return
        if self.skip_depth:
            return
        if tag == "math":
            if self.math_depth == 1:
                alt = self.math_alt.strip()
                if alt:
                    self.parts.append(f" [MATH: {alt}] ")
                self.math_alt = ""
            if self.math_depth:
                self.math_depth -= 1
            return
        if self.math_depth:
            return
        if tag in BLOCK_TAGS:
            self.parts.append("\n")

    def handle_data(self, data: str) -> None:
        if self.skip_depth or self.math_depth:
            return
        self.parts.append(data)


def html_to_text(raw: str) -> str:
    p = TextExtract()
    p.feed(raw)
    text = "".join(p.parts)
    text = re.sub(r"[ \t]+", " ", text)
    text = re.sub(r"\n\s*\n+", "\n\n", text)
    return text.strip()


def main() -> int:
    src, dst = sys.argv[1], sys.argv[2]
    with open(src, encoding="utf-8", errors="replace") as f:
        raw = f.read()
    text = html_to_text(raw)
    with open(dst, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"{dst}: {len(text)} chars")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
