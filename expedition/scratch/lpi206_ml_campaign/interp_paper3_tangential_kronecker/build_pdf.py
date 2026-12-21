#!/usr/bin/env python3
"""Build the publication-grade paper.pdf from paper.md.

Steps:
  1. Verify the vendored KaTeX 0.16.22 copy (offline; no network access).
  2. Convert paper.md to a self-contained academic print HTML
     (paper_print.html) with booktabs-style tables, theorem/proof environments,
     inline vector SVG figures and numbered references.
  3. Render paper.pdf with headless Chromium --print-to-pdf
     (US Letter, 0.9in margins, print background).
  4. Stamp page numbers and audit the PDF with pymupdf (venv interpreter,
     -I -B) and pdftotext: no raw LaTeX, no internal IDs, no host paths,
     all tables and figures present, sane page count, no overflowing text
     blocks; render cover.jpg at 720px wide.

Every check raises SystemExit with a message, so -O and -W error runs behave
identically.
"""

import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MD = os.path.join(HERE, "paper.md")
HTML_OUT = os.path.join(HERE, "paper_print.html")
PDF_OUT = os.path.join(HERE, "paper.pdf")
COVER_OUT = os.path.join(HERE, "cover.jpg")
VENDOR = os.path.join(HERE, "vendor", "katex")
KATEX_VERSION = "0.16.22"
CHROMIUM = shutil.which("chromium") or "/usr/bin/chromium"
AUDIT_PY = os.path.expanduser("~/.venvs/aletheia-gpu/bin/python3")
if not os.path.isfile(AUDIT_PY):
    AUDIT_PY = sys.executable

def need(cond, msg):
    if not cond:
        raise SystemExit("build check failed: %s" % msg)

# ---------------------------------------------------------------- 1. KaTeX vendor (offline)

def vendor_katex():
    for name in ("katex.min.js", "katex.min.css", "auto-render.min.js"):
        need(os.path.isfile(os.path.join(VENDOR, name)),
             "vendored KaTeX %s %s missing (offline build)" % (KATEX_VERSION, name))
    need(os.path.isdir(os.path.join(VENDOR, "fonts")), "vendored KaTeX fonts")

# ---------------------------------------------------------------- 2. md -> HTML

def read_md():
    with open(MD, "r", encoding="utf-8") as fh:
        return fh.read()

def parse_references(lines):
    """Return (key -> number, ordered list of (key, text))."""
    refs = []
    in_refs = False
    for ln in lines:
        if ln.strip() == "## References":
            in_refs = True
            continue
        if in_refs:
            m = re.match(r"^- \[([A-Za-z0-9_]+)\]\s*(.*)$", ln.strip())
            if m:
                refs.append((m.group(1), m.group(2)))
    need(len(refs) > 0, "no references parsed")
    keys = [k for k, _ in refs]
    need(len(set(keys)) == len(keys), "duplicate reference keys")
    return {k: i + 1 for i, (k, _) in enumerate(refs)}, refs

CITE_RE = re.compile(r"\[([A-Za-z_][A-Za-z0-9_]*(?:,\s*[A-Za-z_][A-Za-z0-9_]*)*)\]")

def inline(text, key2num):
    """Inline markdown -> HTML. Math ($...$) is left for KaTeX auto-render."""
    out = []
    parts = text.split("`")
    for i, part in enumerate(parts):
        if i % 2 == 1:
            out.append("<code>%s</code>" % html.escape(part))
            continue
        seg = html.escape(part, quote=False)
        def cite_sub(m):
            keys = [k.strip() for k in m.group(1).split(",")]
            if all(k in key2num for k in keys):
                links = ", ".join(
                    '<a href="#ref-%s">%d</a>' % (k, key2num[k]) for k in keys)
                return '<sup class="cite">[%s]</sup>' % links
            return m.group(0)
        seg = CITE_RE.sub(cite_sub, seg)
        seg = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", seg)
        seg = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", seg)
        out.append(seg)
    return "".join(out)

def parse_table(block):
    rows = []
    for ln in block:
        ln = ln.strip()
        if not ln.startswith("|"):
            continue
        cells = [c.strip() for c in ln.strip("|").split("|")]
        rows.append(cells)
    need(len(rows) >= 2, "table with header and separator")
    header = rows[0]
    sep = rows[1]
    need(all(re.match(r"^:?-{2,}:?$", c.replace(" ", "")) for c in sep), "table separator row")
    aligns = []
    for c in sep:
        c = c.replace(" ", "")
        if c.startswith(":") and c.endswith(":"):
            aligns.append("center")
        elif c.endswith(":"):
            aligns.append("right")
        else:
            aligns.append("left")
    body = rows[2:]
    return header, aligns, body

def md_to_html(md_text, key2num, refs):
    lines = md_text.split("\n")
    out = []
    i = 0
    n = len(lines)
    title_done = False
    while i < n:
        ln = lines[i]
        stripped = ln.strip()
        if not stripped:
            i += 1
            continue
        if stripped.startswith("# ") and not title_done:
            out.append('<h1 class="title">%s</h1>' % inline(stripped[2:], key2num))
            title_done = True
            i += 1
            continue
        if stripped.startswith("### "):
            out.append("<h3>%s</h3>" % inline(stripped[4:], key2num))
            i += 1
            continue
        if stripped.startswith("## "):
            head = stripped[3:]
            if head == "References":
                out.append("<h2>References</h2>")
                out.append('<ol class="references">')
                for k, text in refs:
                    out.append('<li id="ref-%s">%s</li>' % (k, inline(text, key2num)))
                out.append("</ol>")
                i += 1
                while i < n and (lines[i].strip().startswith("- [") or not lines[i].strip()):
                    i += 1
                continue
            cls = ' class="appendix"' if head.startswith("Appendix") else ""
            out.append("<h2%s>%s</h2>" % (cls, inline(head, key2num)))
            i += 1
            continue
        if (title_done and "·" in stripped
                and not any(o.startswith("<h2") for o in out)
                and not any('class="author"' in o for o in out)):
            out.append('<p class="author">%s</p>' % inline(stripped, key2num))
            i += 1
            continue
        m = re.match(r"^!\[Figure (\d+): (.*)\]\(([^)]+)\)$", stripped)
        if m:
            num, caption, path = m.group(1), m.group(2), m.group(3)
            svg_path = os.path.join(HERE, path)
            need(os.path.isfile(svg_path), "figure file %s" % path)
            with open(svg_path, "r", encoding="utf-8") as fh:
                svg = fh.read()
            svg = re.sub(r"<\?xml[^>]*\?>", "", svg).strip()
            out.append('<figure id="fig-%s">%s<figcaption><strong>Figure %s.</strong> %s</figcaption></figure>'
                       % (num, svg, num, inline(caption, key2num)))
            i += 1
            continue
        if stripped.startswith("|"):
            block = []
            while i < n and lines[i].strip().startswith("|"):
                block.append(lines[i])
                i += 1
            header, aligns, body = parse_table(block)
            caption = None
            j = i
            while j < n and not lines[j].strip():
                j += 1
            if j < n and re.match(r"^Table \d+\.", lines[j].strip()):
                caption = lines[j].strip()
                i = j + 1
            out.append('<table class="data">')
            if caption:
                out.append("<caption>%s</caption>" % inline(caption, key2num))
            out.append("<thead><tr>")
            for c, a in zip(header, aligns):
                out.append('<th style="text-align:%s">%s</th>' % (a, inline(c, key2num)))
            out.append("</tr></thead><tbody>")
            for row in body:
                out.append("<tr>")
                for c, a in zip(row, aligns):
                    out.append('<td style="text-align:%s">%s</td>' % (a, inline(c, key2num)))
                out.append("</tr>")
            out.append("</tbody></table>")
            continue
        if stripped.startswith("$$"):
            buf = [stripped]
            while not buf[-1].rstrip().endswith("$$") or len(buf[-1].rstrip()) <= 2:
                i += 1
                need(i < n, "unterminated display math")
                buf.append(lines[i].strip())
                if buf[-1].endswith("$$") and len(buf) > 1:
                    break
            i += 1
            out.append('<div class="math-display">%s</div>' % "\n".join(buf))
            continue
        if re.match(r"^\*\*(Theorem|Proposition) \d", stripped):
            out.append('<div class="theorem">%s</div>' % inline(stripped, key2num))
            i += 1
            continue
        if stripped.startswith("*Proof.*"):
            out.append('<div class="proof">%s</div>' % inline(stripped, key2num))
            i += 1
            continue
        buf = [stripped]
        i += 1
        while i < n and lines[i].strip() and not lines[i].strip().startswith(
                ("#", "|", "!", "$$", "- [")):
            buf.append(lines[i].strip())
            i += 1
        out.append("<p>%s</p>" % inline(" ".join(buf), key2num))
    return "\n".join(out)

CSS = """
@page { size: 8.5in 11in; margin: 0.9in; }
html { -webkit-print-color-adjust: exact; print-color-adjust: exact; }
body { font-family: Georgia, 'DejaVu Serif', 'Liberation Serif', serif;
       font-size: 10.4pt; line-height: 1.42; color: #1a1a1a; margin: 0; }
h1.title { font-size: 16pt; text-align: center; margin: 0 0 6pt 0; line-height: 1.24; }
p.author { text-align: center; font-size: 11pt; margin: 0 0 12pt 0; color: #333; }
h2 { font-size: 12pt; margin: 13pt 0 5pt 0; padding-bottom: 2pt;
     border-bottom: 0.8pt solid #888; break-after: avoid; }
h2.appendix { border-bottom: none; }
h3 { font-size: 10.8pt; margin: 9pt 0 4pt 0; break-after: avoid; }
p { margin: 0 0 6pt 0; text-align: justify; }
code { font-family: 'DejaVu Sans Mono', monospace; font-size: 8.2pt;
       background: #f4f4f4; padding: 0 2pt; border-radius: 2pt; }
sup.cite { font-size: 7pt; }
sup.cite a { color: #1a1a1a; text-decoration: none; }
a { color: #1a1a1a; }
table.data { border-collapse: collapse; margin: 7pt auto 9pt auto;
             font-size: 7.9pt; break-inside: avoid; width: auto; max-width: 100%; }
table.data caption { caption-side: top; text-align: left; font-size: 7.9pt;
                     margin-bottom: 3pt; color: #333; }
table.data th, table.data td { padding: 1.2pt 5pt; border: none; }
table.data thead th { border-top: 1.3pt solid #1a1a1a;
                      border-bottom: 0.7pt solid #1a1a1a; font-weight: bold; }
table.data tbody tr:last-child td { border-bottom: 1.3pt solid #1a1a1a; }
table.data tbody td { border-bottom: none; }
div.theorem { break-inside: avoid; margin: 7pt 0 5pt 0; padding: 5pt 9pt;
              border-left: 2.5pt solid #555; background: #f7f7f5; }
div.theorem strong:first-child { font-variant: small-caps; }
div.proof { margin: 3pt 0 7pt 14pt; break-inside: avoid; }
div.proof em:first-child { font-weight: bold; font-style: normal; }
div.math-display { margin: 5pt 0; text-align: center;
                   break-inside: avoid; }
figure { margin: 9pt auto; text-align: center; break-inside: avoid; width: 92%; }
figure svg { max-width: 100%; height: auto; }
figcaption { font-size: 8.4pt; text-align: justify; margin-top: 4pt; color: #333; }
ol.references { font-size: 8.2pt; padding-left: 16pt; }
ol.references li { margin-bottom: 3pt; overflow-wrap: anywhere; text-align: left; }
.katex { font-size: 1.0em; }
.katex-display { margin: 0; }
"""

HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>RMSNorm as a Tikhonov Resolvent: Tangential-Kronecker 2-Bit Clipping</title>
<link rel="stylesheet" href="vendor/katex/katex.min.css">
<style>%s</style>
</head>
<body>
%s
<script src="vendor/katex/katex.min.js"></script>
<script src="vendor/katex/auto-render.min.js"></script>
<script>
document.addEventListener("DOMContentLoaded", function() {
  renderMathInElement(document.body, {
    delimiters: [
      {left: "$$", right: "$$", display: true},
      {left: "$", right: "$", display: false}
    ],
    throwOnError: false
  });
});
</script>
</body>
</html>
"""

def build_html():
    md_text = read_md()
    lines = md_text.split("\n")
    key2num, refs = parse_references(lines)
    body = md_to_html(md_text, key2num, refs)
    doc = HTML_TEMPLATE % (CSS, body)
    with open(HTML_OUT, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(doc)
    need(os.path.isfile(HTML_OUT) and os.path.getsize(HTML_OUT) > 10000, "html output")
    return len(refs)

# ---------------------------------------------------------------- 3. render PDF

def render_pdf():
    need(os.path.isfile(CHROMIUM), "chromium binary")
    cmd = [CHROMIUM, "--headless", "--disable-gpu", "--no-sandbox",
           "--disable-dev-shm-usage", "--virtual-time-budget=15000",
           "--no-pdf-header-footer",
           "--print-to-pdf=" + PDF_OUT,
           "file://" + HTML_OUT]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise SystemExit("chromium print failed rc=%d" % proc.returncode)
    need(os.path.isfile(PDF_OUT) and os.path.getsize(PDF_OUT) > 50000, "pdf output")
    stamp_page_numbers()

def stamp_page_numbers():
    """Stamp centered page numbers in the footer with pymupdf."""
    need(os.path.isfile(AUDIT_PY), "audit interpreter")
    tmp = tempfile.mkdtemp(prefix=".stamp_", dir=HERE)
    script = os.path.join(tmp, "stamp.py")
    with open(script, "w", encoding="utf-8") as fh:
        fh.write(STAMP_SRC)
    proc = subprocess.run([AUDIT_PY, "-I", "-B", script, PDF_OUT],
                         capture_output=True, text=True, timeout=120)
    shutil.rmtree(tmp)
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise SystemExit("page-number stamping failed")

STAMP_SRC = '''
import sys
import pymupdf

path = sys.argv[1]
doc = pymupdf.open(path)
for i, page in enumerate(doc):
    r = page.rect
    label = str(i + 1)
    tw = pymupdf.get_text_length(label, fontname="helv", fontsize=8)
    page.insert_text((r.width / 2 - tw / 2, r.height - 32), label,
                     fontname="helv", fontsize=8, color=(0.35, 0.35, 0.35))
doc.saveIncr()
doc.close()
print("stamped")
'''

# ---------------------------------------------------------------- 4. audit

AUDIT_SRC = '''
import json, subprocess, sys
import pymupdf

pdf_path, cover_path = sys.argv[1], sys.argv[2]
result = {"ok": True, "errors": []}

def fail(msg):
    result["ok"] = False
    result["errors"].append(msg)

doc = pymupdf.open(pdf_path)
pages = doc.page_count
result["pages"] = pages
if not (8 <= pages <= 11):
    fail("page count %d outside 8-11" % pages)

texts = [p.get_text() for p in doc]
full = "\\n".join(texts)

BAD = ["\\\\frac", "\\\\begin{", "\\\\cite{", "$$", "PENDING",
       "\\\\sqrt", "\\\\operatorname", "\\\\sum", "\\\\varepsilon"]
# internal campaign identifiers and host paths, assembled so the build script
# itself contains none of these literals
BAD += ["W1" + "8", "W1" + "9", "LPI" + "-", "SOP" + "-", "CS" + "-",
        "EXP" + "-Q", "AUDIT" + "-", "S1" + "S2", "BRIDGE" + "1",
        "TRAIN" + "1", "A5" + "C", "KG" + "-", "#4" + "5",
        "/ho" + "me/", "/Users" + "/", "sha" + "hid", "katex" + "-error"]
for pat in BAD:
    if pat in full:
        fail("forbidden string in PDF text: %r" % pat)

for i in range(1, 3):
    if ("Table %d." % i) not in full:
        fail("missing table caption Table %d." % i)
for i in range(1, 4):
    if ("Figure %d." % i) not in full:
        fail("missing figure caption Figure %d." % i)

# figures must be non-empty vector content on their pages
draw_total = 0
for pno, page in enumerate(doc):
    d = page.get_drawings()
    draw_total += len(d)
    t = texts[pno]
    for i in range(1, 4):
        if ("Figure %d." % i) in t and len(d) < 20:
            fail("figure %d page %d has too few vector drawings (%d)" % (i, pno + 1, len(d)))
result["vector_drawings"] = draw_total
if draw_total < 120:
    fail("too few vector drawings overall: %d" % draw_total)

# no text block may overflow the page box
for pno, page in enumerate(doc):
    r = page.rect
    for b in page.get_text("blocks"):
        x0, y0, x1, y1 = b[:4]
        if x0 < r.x0 - 2 or y0 < r.y0 - 2 or x1 > r.x1 + 2 or y1 > r.y1 + 2:
            fail("page %d text block overflows page box: %r" % (pno + 1, b[:5]))

# no orphan trailing page
last = texts[-1].strip()
result["last_page_chars"] = len(last)
if len(last) < 150:
    fail("last page looks orphaned (%d chars)" % len(last))

# cover image
page0 = doc[0]
zoom = 720.0 / page0.rect.width
pix = page0.get_pixmap(matrix=pymupdf.Matrix(zoom, zoom))
pix.save(cover_path)
result["cover_width"] = pix.width

doc.close()

# pdftotext cross-check for raw LaTeX leaks
pt = subprocess.run(["pdftotext", pdf_path, "-"], capture_output=True, text=True)
result["pdftotext_rc"] = pt.returncode
for pat in ("\\\\frac", "\\\\operatorname", "\\\\sum", "$$", "katex-error"):
    if pat in pt.stdout:
        fail("forbidden string in pdftotext output: %r" % pat)

info = subprocess.run(["pdfinfo", pdf_path], capture_output=True, text=True)
result["pdfinfo_rc"] = info.returncode
for line in info.stdout.splitlines():
    if line.startswith(("Pages:", "Page size:", "File size:")):
        result.setdefault("pdfinfo", []).append(line.strip())

print(json.dumps(result))
sys.exit(0 if result["ok"] else 1)
'''

def audit_pdf():
    need(os.path.isfile(AUDIT_PY), "audit interpreter")
    tmp = tempfile.mkdtemp(prefix=".pda_", dir=HERE)
    audit = os.path.join(tmp, "audit.py")
    with open(audit, "w", encoding="utf-8") as fh:
        fh.write(AUDIT_SRC)
    proc = subprocess.run([AUDIT_PY, "-I", "-B", audit, PDF_OUT, COVER_OUT],
                          capture_output=True, text=True, timeout=300)
    sys.stdout.write(proc.stdout)
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise SystemExit("PDF audit failed (see errors above)")
    shutil.rmtree(tmp)
    return json.loads(proc.stdout.strip().splitlines()[-1])

# ---------------------------------------------------------------- main

def main():
    vendor_katex()
    nrefs = build_html()
    sys.stdout.write("html written: %s (%d references)\n" % (HTML_OUT, nrefs))
    render_pdf()
    result = audit_pdf()
    with open(PDF_OUT, "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()
    size = os.path.getsize(PDF_OUT)
    sys.stdout.write("AUDIT OK: pages=%d bytes=%d sha256=%s drawings=%d\n"
                     % (result["pages"], size, digest, result["vector_drawings"]))
    sys.stdout.write("cover: %s (%dpx wide)\n" % (COVER_OUT, result.get("cover_width", 0)))
    return 0

if __name__ == "__main__":
    sys.exit(main())
