#!/usr/bin/env python3
"""Convert paper.md to paper.tex (LaTeX). Pure stdlib.

Handles the specific markdown structure of this paper: title/author/version
note, sections, paragraphs with inline math/citations/bold/italic/code, markdown
tables with captions, display math, theorem/proposition/proof environments,
figures, and a references section (emitted as \bibliography).

Unicode math glyphs that appear in prose are mapped to LaTeX so the .tex is
proper LaTeX and contains zero em dashes. No bare asserts.
"""

import re
import sys

MD = "paper.md"
TEX = "paper.tex"


def need(cond, msg):
    if not cond:
        raise SystemExit("convert check failed: %s" % msg)


# ---- targeted Unicode-math expression replacements (applied to plain text) ----
# Order matters: longer / containing expressions first.
EXPR_REPL = []

# single-char Unicode glyph -> LaTeX (applied to plain text after expr repl)
CHAR_REPL = [
    ("\u00d7", "$\\times$"),   # multiplication sign
    ("\u2192", "$\\to$"),      # rightwards arrow
    ("\u2248", "$\\approx$"),  # approx
    ("\u0394", "$\\Delta$"),   # Delta
    ("\u2212", "-"),           # minus sign -> ASCII hyphen
    ("\u00a7", "\\S"),         # section sign
]

# master token regex for inline parsing: math, code, bold, italic, cite
TOKEN_RE = re.compile(
    r"(\$[^$\n]+\$)"          # inline math
    r"|(`[^`\n]+`)"           # code span
    r"|(\*\*[^*\n]+\*\*)"     # bold
    r"|(\*[^*\n]+\*)"         # italic
    r"|(\[[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*\])"  # cite
)

CITE_RE = re.compile(r"^\[([A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*)\]$")
THEOREM_RE = re.compile(r"^\*\*(Theorem|Proposition) (\d+) \(([^)]*)\)\.\*\*\s*(.*)$")
FIGURE_RE = re.compile(r"^!\[Figure (\d+): (.*)\]\(([^)]+)\)$")
TABLE_CAP_RE = re.compile(r"^Table \d+\.\s*")


def escape_text(s):
    """Escape LaTeX special chars in plain text (no math here)."""
    s = s.replace("\\", "\\textbackslash{}")
    s = s.replace("_", "\\_")
    s = s.replace("%", "\\%")
    s = s.replace("&", "\\&")
    s = s.replace("#", "\\#")
    return s


def apply_char_map(s):
    for uni, tex in CHAR_REPL:
        s = s.replace(uni, tex)
    return s


def plain(s):
    """Process a non-token text segment: escape then char map."""
    if not s:
        return s
    return apply_char_map(escape_text(s))


def inline(text):
    """Convert an inline markdown segment to LaTeX."""
    for uni, tex in EXPR_REPL:
        text = text.replace(uni, tex)
    out = []
    pos = 0
    for m in TOKEN_RE.finditer(text):
        out.append(plain(text[pos:m.start()]))
        tok = m.group(0)
        if tok.startswith("$"):
            out.append(tok)  # math passes through
        elif tok.startswith("`"):
            out.append("\\texttt{%s}" % escape_text(tok[1:-1]))
        elif tok.startswith("**"):
            out.append("\\textbf{%s}" % inline(tok[2:-2]))
        elif tok.startswith("*"):
            out.append("\\emph{%s}" % inline(tok[1:-1]))
        elif tok.startswith("["):
            cm = CITE_RE.match(tok)
            need(cm is not None, "bad cite %r" % tok)
            keys = [k.strip() for k in cm.group(1).split(",")]
            out.append("\\cite{%s}" % ",".join(keys))
        pos = m.end()
    out.append(plain(text[pos:]))
    return "".join(out)


def parse_table(block_lines):
    rows = []
    for ln in block_lines:
        s = ln.strip()
        if not s.startswith("|"):
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        rows.append(cells)
    need(len(rows) >= 2, "table needs header and separator")
    header = rows[0]
    sep = rows[1]
    aligns = []
    for c in sep:
        c2 = c.replace(" ", "")
        if c2.startswith(":") and c2.endswith(":"):
            aligns.append("c")
        elif c2.endswith(":"):
            aligns.append("r")
        else:
            aligns.append("l")
    return header, aligns, rows[2:]


def tex_table(header, aligns, body, caption):
    colfmt = "".join(aligns)
    widths = {
        "Scenario": (0.16,0.22,0.25,0.30),
        "Gate": (0.09,0.40,0.34,0.10),
        "Obstruction": (0.19,0.51,0.24),
        "Arm": (0.31,0.24,0.17,0.21) if len(header)==4 else (0.25,0.07,0.15,0.15,0.14,0.14),
        "Arm (N = 256)": (0.29,0.10,0.14,0.13,0.25),
        "Suite": (0.22,0.23,0.23,0.25),
        "Operator": (0.25,0.30,0.39),
        "Audit outcome": (0.27,0.12,0.55),
        "Quantity": (0.34,0.21,0.39),
        "NFE 8 diagnostic": (0.35,0.17,0.17,0.24),
        "Flip attribution (full controller)": (0.55,0.19,0.19)
    }
    if header[0] in widths:
        colfmt = "".join(r">{\raggedright\arraybackslash}p{%s\linewidth}" % w for w in widths[header[0]])
    out = ["\\begin{table}[tbp]", "\\centering"]
    if caption:
        out.append("\\caption{%s}" % inline(caption))
    out.append("\\footnotesize\\setlength{\\tabcolsep}{3pt}")
    out.append("\\begin{tabular}{@{}%s@{}}" % colfmt)
    out.append("\\toprule")
    out.append(" & ".join(inline(c) for c in header) + " \\\\")
    out.append("\\midrule")
    for row in body:
        need(len(row) == len(header), "row width mismatch")
        out.append(" & ".join(inline(c) for c in row) + " \\\\")
    out.append("\\bottomrule")
    out.append("\\end{tabular}")
    out.append("\\end{table}")
    return "\n".join(out)


def main():
    with open(MD, "r", encoding="utf-8") as fh:
        lines = fh.read().split("\n")

    blocks = []
    cur = []
    for ln in lines:
        if ln.strip() == "":
            if cur:
                blocks.append(cur)
                cur = []
        else:
            cur.append(ln)
    if cur:
        blocks.append(cur)

    out = [
        "\\documentclass[11pt]{article}",
        "",
        "\\usepackage[margin=1in]{geometry}",
        "\\usepackage{amsmath,amssymb,amsthm}",
        "\\usepackage{booktabs,array}",
        "\\usepackage{graphicx}",
        "\\IfFileExists{figures/fig_01_dssc_scan_cycle.pdf}{}{\\usepackage{svg}}",
        "\\usepackage{hyperref}",
        "\\usepackage{enumitem}",
        "\\usepackage{microtype}",
        "",
        "\\hypersetup{colorlinks=true,linkcolor=black,urlcolor=blue}",
        "",
        "\\newtheorem{theorem}{Theorem}",
        "\\newtheorem{proposition}{Proposition}",
        "",
    ]

    need(blocks[0][0].startswith("# "), "first block is title")
    title = blocks[0][0][2:].strip()
    need("·" in blocks[1][0], "author line")
    parts = [p.strip() for p in blocks[1][0].split("·")]
    need(len(parts) == 3, "author line 3 parts")
    author = parts[0].replace("**", "")
    affiliation = parts[1]
    date = parts[2]
    idx = 2
    version_note = None
    if idx < len(blocks) and blocks[idx][0].strip().startswith("*Version"):
        version_note = blocks[idx][0].strip()
        idx += 1
    body = blocks[idx:]

    out.append("\\title{%s}" % inline(title))
    out.append("")
    out.append("\\author{%s \\\\ %s}" % (inline(author), inline(affiliation)))
    out.append("")
    out.append("\\date{%s}" % inline(date))
    out.append("")
    out.append("\\begin{document}")
    out.append("\\maketitle")
    if version_note:
        vn = version_note
        need(vn.startswith("*") and vn.endswith("*"), "version note italic")
        out.append("\\begin{center}\\small\\emph{%s}\\end{center}" % inline(vn[1:-1]))

    state = "normal"  # normal | abstract | theorem | proof
    theorem_env = None
    ended = False
    in_appendix = False

    i = 0
    n = len(body)
    while i < n:
        blk = body[i]
        first = blk[0].strip()

        # abstract closes at the next ## heading
        if state == "abstract" and first.startswith("## "):
            out.append("\\end{abstract}")
            state = "normal"
            # fall through to heading handling below (no continue)

        if first == "## References":
            out.append("")
            out.append("\\bibliographystyle{plain}")
            out.append("\\bibliography{references}")
            out.append("")
            out.append("\\end{document}")
            ended = True
            break

        tm = THEOREM_RE.match(first) if state == "normal" else None
        if tm:
            env = tm.group(1).lower()
            out.append("\\begin{%s}[%s]" % (env, inline(tm.group(3))))
            rest = tm.group(4)
            if rest:
                out.append(inline(rest))
            state = "theorem"
            theorem_env = env
            i += 1
            continue

        if state == "theorem" and first.startswith("*Proof.*"):
            out.append("\\end{%s}" % theorem_env)
            out.append("\\begin{proof}")
            rest = first[len("*Proof.*"):].strip()
            if "\u25a1" in rest:
                rest = rest.replace("\u25a1", "").strip()
                if rest:
                    out.append(inline(rest))
                out.append("\\end{proof}")
                state = "normal"
            else:
                if rest:
                    out.append(inline(rest))
                state = "proof"
            i += 1
            continue

        if state == "proof" and "\u25a1" in first:
            txt = first.replace("\u25a1", "").strip()
            if txt:
                out.append(inline(txt))
            out.append("\\end{proof}")
            state = "normal"
            i += 1
            continue

        if first.startswith("### "):
            heading = re.sub(r"^\d+\.\d+\s+", "", first[4:])
            out.append("\\subsection{%s}" % inline(heading))
            i += 1
            continue

        if first.startswith("## "):
            head = first[3:]
            if head == "Abstract":
                out.append("\\begin{abstract}")
                state = "abstract"
            elif head.startswith("Appendix"):
                if not in_appendix:
                    out.append("\\appendix")
                    in_appendix = True
                heading = re.sub(r"^Appendix [A-Z]\.\s+", "", head)
                out.append("\\section{%s}" % inline(heading))
            elif head in ("Data availability", "Data and Code Availability"):
                out.append("\\section*{%s}" % inline(head))
            else:
                heading = re.sub(r"^\d+\.\s+", "", head)
                out.append("\\section{%s}" % inline(heading))
            i += 1
            continue

        if first.startswith("|"):
            header, aligns, rows = parse_table(blk)
            caption = None
            j = i + 1
            if j < n and TABLE_CAP_RE.match(body[j][0].strip()):
                caption = TABLE_CAP_RE.sub("", body[j][0].strip())
                i = j
            out.append(tex_table(header, aligns, rows, caption))
            i += 1
            continue

        fm = FIGURE_RE.match(first)
        if fm:
            out.append("\\begin{figure}[tbp]")
            out.append("\\centering")
            stem = fm.group(3).removesuffix(".svg")
            out.append("\\IfFileExists{%s.pdf}{" % stem)
            out.append("\\includegraphics[width=0.98\\textwidth]{%s.pdf}" % stem)
            out.append("}{\\includesvg[width=0.98\\textwidth,inkscapelatex=false]{%s}}" % stem)
            out.append("\\caption{%s}" % inline(fm.group(2)))
            out.append("\\end{figure}")
            i += 1
            continue

        if first.startswith("$$") and first.endswith("$$") and len(first) > 4:
            out.append("\\[")
            out.append(first[2:-2].strip())
            out.append("\\]")
            i += 1
            continue

        if first.startswith("- ") and not first.startswith("- ["):
            out.append("\\begin{itemize}")
            for b in blk:
                item = b.strip()
                need(item.startswith("- "), "itemize line %r" % item)
                out.append("\\item %s" % inline(item[2:].strip()))
            out.append("\\end{itemize}")
            out.append("")
            i += 1
            continue

        # plain paragraph (abstract body, theorem body, proof body, normal)
        out.append(inline(" ".join(b.strip() for b in blk)))
        out.append("")
        i += 1

    # safety closes
    if state == "theorem":
        out.append("\\end{%s}" % theorem_env)
    if state == "proof":
        out.append("\\end{proof}")
    if state == "abstract":
        out.append("\\end{abstract}")
    if not ended:
        out.append("\\end{document}")

    # Separate structural blocks from paragraphs in the source.
    text = "\n".join(out) + "\n"
    text = re.sub(r"(?m)^(\\(?:begin|end)\{(?:abstract|proof|theorem|table|figure)\}.*|\\(?:sub)?section\*?\{.*|\\maketitle)$", r"\n\1\n", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    with open(TEX, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    sys.stdout.write("wrote %s (%d bytes)\n" % (TEX, len(text)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
