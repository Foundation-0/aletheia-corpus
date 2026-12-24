#!/usr/bin/env python3
"""Build the publication-grade paper.pdf from paper.md.

Steps:
  1. Vendor KaTeX 0.16.22 locally (cached under vendor/katex) so rendering is
     deterministic and offline after the first fetch.
  2. Convert paper.md to a self-contained academic print HTML
     (paper_print.html) with booktabs-style tables, theorem/proof environments,
     inline vector SVG figures and numbered references.
  3. Render paper.pdf with headless Chromium's native print pipeline
     (US Letter, 0.9in margins, page numbers, print background).
  4. Audit the PDF with pymupdf (venv interpreter, -I -B) and pdfinfo:
     no raw LaTeX, no internal IDs, no /home/ paths, all tables and figures
     present, sane page count, no overflowing text blocks; render cover.jpg.

No bare asserts anywhere: every check raises SystemExit with a message.
"""

import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
MD = os.path.join(HERE, "paper.md")
HTML_OUT = os.path.join(HERE, "paper_print.html")
PDF_OUT = os.path.join(HERE, "paper.pdf")
COVER_OUT = os.path.join(HERE, "cover.jpg")
VENDOR = os.path.join(HERE, "vendor", "katex")
KATEX_VERSION = "0.16.22"
KATEX_TGZ = "https://registry.npmjs.org/katex/-/katex-%s.tgz" % KATEX_VERSION
CHROMIUM = "/usr/bin/chromium"
AUDIT_PY = os.path.expanduser("~/.venvs/aletheia-gpu/bin/python3")

def need(cond, msg):
    if not cond:
        raise SystemExit("build check failed: %s" % msg)

# ---------------------------------------------------------------- 1. KaTeX vendor

def vendor_katex():
    need(os.path.isdir(VENDOR) or True, "vendor dir")
    marker = os.path.join(VENDOR, "katex.min.js")
    if os.path.isfile(marker) and os.path.isfile(os.path.join(VENDOR, "katex.min.css")):
        return
    if os.path.isdir(VENDOR):
        shutil.rmtree(VENDOR)
    os.makedirs(os.path.dirname(VENDOR), exist_ok=True)
    tmp = tempfile.mkdtemp(prefix="katex_dl_", dir=HERE)
    tgz = os.path.join(tmp, "katex.tgz")
    sys.stdout.write("fetching KaTeX %s ...\n" % KATEX_VERSION)
    with urllib.request.urlopen(KATEX_TGZ, timeout=60) as resp, open(tgz, "wb") as fh:
        shutil.copyfileobj(resp, fh)
    with tarfile.open(tgz, "r:gz") as tf:
        names = tf.getnames()
        need(any(n.endswith("dist/katex.min.js") for n in names), "katex.min.js in tarball")
        tf.extractall(tmp, filter="data")
    dist = os.path.join(tmp, "package", "dist")
    need(os.path.isdir(dist), "dist directory")
    os.makedirs(VENDOR, exist_ok=True)
    for name in ("katex.min.css", "katex.min.js"):
        shutil.copyfile(os.path.join(dist, name), os.path.join(VENDOR, name))
    contrib = os.path.join(dist, "contrib")
    need(os.path.isfile(os.path.join(contrib, "auto-render.min.js")), "auto-render")
    shutil.copyfile(os.path.join(contrib, "auto-render.min.js"), os.path.join(VENDOR, "auto-render.min.js"))
    fonts_src = os.path.join(dist, "fonts")
    need(os.path.isdir(fonts_src), "fonts directory")
    shutil.copytree(fonts_src, os.path.join(VENDOR, "fonts"))
    shutil.rmtree(tmp)
    need(os.path.isfile(marker), "vendored katex.min.js")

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
    with open(os.path.join(HERE, "references.bib"), encoding="utf-8") as bib:
        entries = re.findall(r"^@\w+\{([^,]+),", bib.read(), re.M)
    need(sorted(entries) == sorted(keys), "bibliography differs from reference list")
    body = "\n".join(lines).split("## References")[0]
    cited = {key.strip() for group in CITE_RE.findall(body) for key in group.split(",")}
    need(cited == set(keys), "unresolved or unused references: %s" % (cited ^ set(keys)))
    return {k: i + 1 for i, (k, _) in enumerate(refs)}, refs

CITE_RE = re.compile(r"\[([A-Za-z_][A-Za-z0-9_]*(?:,\s*[A-Za-z_][A-Za-z0-9_]*)*)\]")

def inline(text, key2num):
    """Inline markdown -> HTML. Math ($...$) is left for KaTeX auto-render."""
    out = []
    # split out code spans first
    parts = text.split("`")
    for i, part in enumerate(parts):
        if i % 2 == 1:
            out.append("<code>%s</code>" % html.escape(part))
            continue
        formulas = []
        def protect(m):
            formulas.append(html.escape(m.group(), quote=False))
            return f"@@MATH{len(formulas)-1}@@"
        seg = html.escape(re.sub(r"\$[^$\n]+\$", protect, part), quote=False)
        # citations
        def cite_sub(m):
            keys = [k.strip() for k in m.group(1).split(",")]
            if all(k in key2num for k in keys):
                links = ", ".join(
                    '<a href="#ref-%s">%d</a>' % (k, key2num[k]) for k in keys)
                return '<sup class="cite">[%s]</sup>' % links
            return m.group(0)
        seg = CITE_RE.sub(cite_sub, seg)
        # bold then italic
        seg = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", seg)
        seg = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", seg)
        for n, math in enumerate(formulas):
            seg = seg.replace(f"@@MATH{n}@@", math)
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
    need(all(len(row)==len(header) for row in rows), "table width mismatch")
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
        # title
        if stripped.startswith("# ") and not title_done:
            out.append('<h1 class="title">%s</h1>' % inline(stripped[2:], key2num))
            title_done = True
            i += 1
            continue
        # headings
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
                # skip md reference list lines
                i += 1
                while i < n and (lines[i].strip().startswith("- [") or not lines[i].strip()):
                    i += 1
                continue
            cls = ' class="appendix"' if head.startswith("Appendix") else ""
            out.append("<h2%s>%s</h2>" % (cls, inline(head, key2num)))
            i += 1
            continue
        # author line: first paragraph after the title containing a middle dot
        if (title_done and "·" in stripped
                and not any(o.startswith("<h2") for o in out)
                and not any('class="author"' in o for o in out)):
            out.append('<p class="author">%s</p>' % inline(stripped, key2num))
            i += 1
            continue
        # figure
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
        # table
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
            kind = {"Scenario": "scenarios", "Gate": "gates", "Obstruction": "witnesses"}.get(header[0], "")
            out.append(f'<table class="data {kind}">' if kind else '<table class="data">')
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
        # display math block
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
        # theorem / proposition / proof paragraphs
        if re.match(r"^\*\*(Theorem|Proposition) \d", stripped):
            out.append('<div class="theorem">%s</div>' % inline(stripped, key2num))
            i += 1
            continue
        if stripped.startswith("*Proof.*"):
            out.append('<div class="proof">%s</div>' % inline(stripped, key2num))
            i += 1
            continue
        # bullet list
        if stripped.startswith("- ") and not stripped.startswith("- ["):
            out.append("<ul>")
            while i < n and lines[i].strip().startswith("- ") \
                    and not lines[i].strip().startswith("- ["):
                out.append("<li>%s</li>" % inline(lines[i].strip()[2:], key2num))
                i += 1
            out.append("</ul>")
            continue
        # plain paragraph (join consecutive lines)
        buf = [stripped]
        i += 1
        while i < n and lines[i].strip() and not lines[i].strip().startswith(
                ("#", "|", "!", "$$", "- [", "- ")):
            buf.append(lines[i].strip())
            i += 1
        out.append("<p>%s</p>" % inline(" ".join(buf), key2num))
    return "\n".join(out)

CSS = """
@page { size: 8.5in 11in; margin: 0.9in; }
html { -webkit-print-color-adjust: exact; print-color-adjust: exact; }
body { font-family: Georgia, 'DejaVu Serif', 'Liberation Serif', serif;
       font-size: 9.8pt; line-height: 1.34; color: #1a1a1a; margin: 0; }
h1.title { font-size: 15.5pt; text-align: center; margin: 0 0 5pt 0; line-height: 1.22; }
p.author { text-align: center; font-size: 10.5pt; margin: 0 0 10pt 0; color: #333; }
h2 { font-size: 11.5pt; margin: 11pt 0 4pt 0; padding-bottom: 2pt;
     border-bottom: 0.8pt solid #888; break-after: avoid; }
h2.appendix { border-bottom: none; }
h3 { font-size: 10.3pt; margin: 8pt 0 3pt 0; break-after: avoid; }
p { margin: 0 0 5pt 0; text-align: justify; }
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
table.data tbody td { border-bottom: none; vertical-align: top; }
table.scenarios th:first-child { width: 16%; }
table.scenarios th:nth-child(2) { width: 23%; }
table.gates th:first-child { width: 9%; }
table.gates th:nth-child(2) { width: 42%; }
table.witnesses th:first-child { width: 18%; }
table.witnesses th:nth-child(2) { width: 49%; }
table.gates td, table.witnesses td, table.scenarios td { padding: 4pt; border-bottom: 0.5pt solid #ccc; }
div.theorem { break-inside: avoid; margin: 7pt 0 5pt 0; padding: 5pt 9pt;
              border-left: 2.5pt solid #555; background: #f7f7f5; }
div.theorem strong:first-child { font-variant: small-caps; }
div.proof { margin: 3pt 0 7pt 14pt; break-inside: avoid; }
div.proof em:first-child { font-weight: bold; font-style: normal; }
div.math-display { margin: 5pt 0; text-align: center;
                   break-inside: avoid; }
figure { margin: 8pt auto; text-align: center; break-inside: avoid; width: 100%; }
figure svg { max-width: 100%; height: auto; }
figcaption { font-size: 8.4pt; text-align: justify; margin-top: 4pt; color: #333; }
ol.references { font-size: 8.2pt; padding-left: 16pt; }
ol.references li { break-inside: avoid; margin-bottom: 3pt; overflow-wrap: anywhere; text-align: left; }
ul { margin: 2pt 0 6pt 0; padding-left: 14pt; }
ul li { margin-bottom: 2.5pt; text-align: justify; }
.katex { font-size: 1.0em; }
.katex-display { margin: 0; }
"""

HTML_TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>%s</title>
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
    throwOnError: false,
    errorCallback: function(message, error) {
      document.body.dataset.renderError = String(error);
    }
  });
  document.body.dataset.katexErrors = String(document.querySelectorAll(".katex-error").length);
  document.body.dataset.katexCount = String(document.querySelectorAll(".katex").length);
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
    doc = HTML_TEMPLATE % (html.escape(lines[0].removeprefix("# ")), CSS, body)
    with open(HTML_OUT, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(doc)
    need(os.path.isfile(HTML_OUT) and os.path.getsize(HTML_OUT) > 10000, "html output")
    return len(refs)

# ---------------------------------------------------------------- 3. render PDF

def render_pdf():
    """Render with headless Chromium's native print pipeline.

    The playwright Python/Node drive of the system Chromium fails in this
    environment (DevTools printToPDF protocol error) and the playwright browser
    download is blocked, so the deterministic native --print-to-pdf path is
    used; page numbers are stamped afterwards with pymupdf.
    """
    need(os.path.isfile(CHROMIUM), "chromium binary")
    # Chromium's Unix-domain singleton socket has a short path limit.
    workspace = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
    with tempfile.TemporaryDirectory(prefix=".chromium_", dir=workspace) as work:
        env = dict(os.environ, TMPDIR=work, TMP=work, TEMP=work)
        cmd = [CHROMIUM, "--headless", "--disable-gpu", "--no-sandbox",
               "--disable-dev-shm-usage", "--virtual-time-budget=15000",
               "--user-data-dir=" + os.path.join(work, "profile"),
               "--no-pdf-header-footer"]
        url = "file://" + HTML_OUT
        dom = subprocess.run(cmd + ["--dump-dom", url], env=env,
                             capture_output=True, text=True, timeout=120)
        if dom.returncode != 0:
            sys.stderr.write(dom.stderr)
            raise SystemExit("Chromium DOM audit failed")
        need('data-katex-errors="0"' in dom.stdout, "KaTeX error nodes")
        need('data-render-error=' not in dom.stdout, "KaTeX render callback")
        count = re.search(r'data-katex-count="(\d+)"', dom.stdout)
        need(count is not None and int(count.group(1)) > 50, "rendered KaTeX expressions")
        print("KaTeX audit: %s expressions, 0 errors" % count.group(1))
        proc = subprocess.run(cmd + ["--print-to-pdf=" + PDF_OUT, url],
                              env=env, capture_output=True, text=True, timeout=300)
        if proc.returncode != 0:
            sys.stderr.write(proc.stderr)
            raise SystemExit("chromium print failed rc=%d" % proc.returncode)
    need(os.path.isfile(PDF_OUT) and os.path.getsize(PDF_OUT) > 50000, "pdf output")
    stamp_page_numbers()

def stamp_page_numbers():
    """Stamp centered page numbers in the footer with pymupdf (venv python)."""
    need(os.path.isfile(AUDIT_PY), "audit interpreter %s" % AUDIT_PY)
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
import json, re, subprocess, sys
import pymupdf

pdf_path, cover_path, md_path = sys.argv[1], sys.argv[2], sys.argv[3]
result = {"ok": True, "errors": []}

def fail(msg):
    result["ok"] = False
    result["errors"].append(msg)

with open(md_path, "r", encoding="utf-8") as fh:
    md_text = fh.read()
tables = sorted(set(int(m) for m in re.findall(r"^Table (\\d+)\\.", md_text, re.M)))
figures = sorted(set(int(m) for m in re.findall(r"^!\\[Figure (\\d+):", md_text, re.M)))
result["tables_expected"] = tables
result["figures_expected"] = figures

doc = pymupdf.open(pdf_path)
pages = doc.page_count
result["pages"] = pages
if not (10 <= pages <= 30):
    fail("page count %d outside 10-30" % pages)

texts = [p.get_text() for p in doc]
full = "\\n".join(texts)

BAD = ["\\\\frac", "\\\\begin{", "\\\\cite{", "\\\\sum", "$$", "PENDING",
       "W18-", "W19-", "W20-", "LPI-", "SOP-", "CS-", "EXP-", "KG-", "AUDIT-",
       "Track S",
       "/home/", "katex-error", "\\\\sqrt", "\\\\operatorname"]
for pat in BAD:
    if pat in full:
        fail("forbidden string in PDF text: %r" % pat)

for i in tables:
    if ("Table %d." % i) not in full:
        fail("missing table caption Table %d." % i)
for i in figures:
    if ("Figure %d." % i) not in full:
        fail("missing figure caption Figure %d." % i)

# figures must be non-empty vector content on their pages
draw_total = 0
for pno, page in enumerate(doc):
    d = page.get_drawings()
    draw_total += len(d)
    t = texts[pno]
    for i in figures:
        if ("Figure %d." % i) in t and len(d) < 20:
            fail("figure %d page %d has too few vector drawings (%d)" % (i, pno + 1, len(d)))
result["vector_drawings"] = draw_total
if draw_total < 200:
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

info = subprocess.run(["pdfinfo", pdf_path], capture_output=True, text=True)
result["pdfinfo_rc"] = info.returncode
for line in info.stdout.splitlines():
    if line.startswith(("Pages:", "Page size:", "File size:")):
        result.setdefault("pdfinfo", []).append(line.strip())

print(json.dumps(result))
sys.exit(0 if result["ok"] else 1)
'''

def audit_pdf():
    need(os.path.isfile(AUDIT_PY), "audit interpreter %s" % AUDIT_PY)
    tmp = tempfile.mkdtemp(prefix=".pda_", dir=HERE)
    audit = os.path.join(tmp, "audit.py")
    with open(audit, "w", encoding="utf-8") as fh:
        fh.write(AUDIT_SRC)
    proc = subprocess.run([AUDIT_PY, "-I", "-B", audit, PDF_OUT, COVER_OUT, MD],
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
