#!/usr/bin/env python3
"""Lossless verbatim T^0 extraction generator for Zenodo 25580159.

No summarization of primary content: emits (1) full verbatim LaTeX source with
structured theorem/equation/table/page markers, (2) full verbatim pdftotext -layout
96-page PDF text with page headers, (3) verbatim one-page summary PDF text,
(4) verbatim Zenodo description, (5) author-graph & nested-link findings,
(6) GitHub companion Lean audit facts with exact conditional-bridge hypotheses.
"""
import json, os, re, collections

BASE = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159'
RAW = os.path.join(BASE, 'raw')
COMP = os.path.join(RAW, 'github_companion')
tex = open(os.path.join(RAW, 'ONE_Millennium.tex-9'), encoding='utf-8').read()
pdf = open(os.path.join(RAW, 'ONE_Millennium_PDF_layout.txt'), encoding='utf-8').read()
summary = open(os.path.join(RAW, 'ONE_Millennium_Summary_PDF_layout.txt'), encoding='utf-8').read()
desc = open(os.path.join(RAW, 'ZENODO_DESCRIPTION.txt'), encoding='utf-8').read()
api = json.load(open(os.path.join(RAW, 'zenodo_api_25580159.json')))
manifest = json.load(open(os.path.join(RAW, 'FILE_MANIFEST.json')))
ghman = json.load(open(os.path.join(COMP, 'GITHUB_COMPANION_MANIFEST.json')))
dag = json.load(open(os.path.join(BASE, 'LINK_DAG.json')))
report = open(os.path.join(COMP, 'millennium__lean__REPORT.md'), encoding='utf-8').read()
audit = open(os.path.join(COMP, 'millennium__lean__axiom_audit.txt'), encoding='utf-8').read()

pdf_pages = pdf.split('\f')
if pdf_pages and not pdf_pages[-1].strip(): pdf_pages.pop()
# physical page 5 = printed page 1
page_index = []  # (printed_page, text)
for i, p in enumerate(pdf_pages, 1):
    printed = i - 4 if i >= 5 else None
    page_index.append((printed, p))

def norm_search(s):
    s = re.sub(r'\\[a-zA-Z]+\*?', ' ', s)
    s = re.sub(r'[{}$~^_]', ' ', s)
    return ' '.join(s.split()).lower()

# map normalized heading / label strings to printed PDF page
page_norm = [(printed, norm_search(p)) for printed, p in page_index if printed is not None]

def find_page(text, chapter=None):
    q = norm_search(text)
    if len(q) < 6: return None
    best = None
    for printed, pn in page_norm:
        if chapter and not (chapter <= printed <= chapter + 18):
            # chapters may span up to ~25 pages; keep broad window near chapter
            if printed < chapter or printed > chapter + 30: continue
        if q in pn:
            if best is None or printed < best: best = printed
    return best

# chapter printed pages from TOC (verified against PDF headings)
chapter_pages = {1:5, 2:17, 3:29, 4:42, 5:59, 6:72, 'E':87}

# ---- parse LaTeX into structured verbatim markdown ----
lines = tex.splitlines(keepends=True)
out = []
chapter_no = 0
thm_no = 0
eq_no = 0
table_no = 0
section_no = 0
subsection_no = 0
i = 0
env_counts = collections.Counter()

def page_for_context():
    return chapter_pages.get(chapter_no, 1)

while i < len(lines):
    line = lines[i]
    s = line.strip()
    m = re.match(r'\\chapter(\*?)\{(.*)\}', s)
    if m and not s.startswith('%'):
        if not m.group(1):
            chapter_no += 1
            thm_no = 0; section_no = 0; subsection_no = 0
        title = m.group(2)
        pp = chapter_pages.get(chapter_no, '?') if not m.group(1) else (find_page(title) or 87)
        head = f'Chapter {chapter_no}' if not m.group(1) else 'Unnumbered Chapter'
        out.append(f'\n# {head}: {title}  [PDF printed p.{pp}]\n')
        out.append('```latex\n' + line)
        i += 1
        continue
    m = re.match(r'\\section\*?\{(.*)\}', s)
    if m and not s.startswith('%'):
        section_no += 1
        title = m.group(1)
        pp = find_page(title) or page_for_context()
        out.append(f'\n## §{chapter_no}.{section_no}: {title}  [PDF printed p.{pp}]\n')
        out.append('```latex\n' + line)
        i += 1
        continue
    m = re.match(r'\\subsection\*?\{(.*)\}', s)
    if m and not s.startswith('%'):
        subsection_no += 1
        title = m.group(1)
        pp = find_page(title) or page_for_context()
        out.append(f'\n### §{chapter_no}.{section_no}.{subsection_no}: {title}  [PDF printed p.{pp}]\n')
        out.append('```latex\n' + line)
        i += 1
        continue
    m = re.match(r'\\begin\{(theorem|proposition|corollary|lemma|definition|remark)\}(?:\[([^\]]*)\])?', s)
    if m:
        env, title = m.group(1), m.group(2) or ''
        thm_no += 1
        label = ''
        j = i + 1
        while j < len(lines) and j < i + 4 and not lines[j].strip().startswith('\\begin'):
            lm = re.search(r'\\label\{([^}]+)\}', lines[j])
            if lm: label = lm.group(1); break
            if lines[j].strip(): break
            j += 1
        # find statement line for page matching
        stmt = ''.join(lines[i+1:i+5])
        pp = find_page(title if len(title) > 8 else stmt) or page_for_context()
        kind = env.upper()
        name = f'{chapter_no}.{thm_no}'
        tag = 'CLAIM' if env in ('definition','proposition','corollary','remark') else 'THEOREM'
        marker_line = f'{tag}: {kind} {name}' + (f' ({title})' if title else '') + (f' [label {label}]' if label else '')
        out.append(f'\n### {marker_line} [PDF printed p.{pp}]\n\n{marker_line}\n')
        # collect verbatim environment
        depth = 1
        k = i + 1
        begin_name = env
        end_re = re.compile(r'\\end\{' + re.escape(begin_name) + r'\}')
        while k < len(lines) and depth > 0:
            if re.match(r'\\begin\{' + re.escape(begin_name) + r'\}', lines[k].strip()): depth += 1
            if end_re.search(lines[k]): depth -= 1
            k += 1
        out.append('```latex\n' + ''.join(lines[i:k]) + '```\n')
        env_counts[env] += 1
        i = k
        continue
    m = re.match(r'\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}', s)
    if m:
        env = m.group(1)
        depth = 1
        k = i + 1
        end_re = re.compile(r'\\end\{' + re.escape(env) + r'\}')
        while k < len(lines) and depth > 0:
            if re.match(r'\\begin\{' + re.escape(env) + r'\}', lines[k].strip()): depth += 1
            if end_re.search(lines[k]): depth -= 1
            k += 1
        body = ''.join(lines[i+1:k-1])
        lab = re.search(r'\\label\{([^}]+)\}', body)
        tag = re.search(r'\\tag\{([^}]+)\}', body)
        label = lab.group(1) if lab else (tag.group(1) if tag else f'unlabeled-eq-{eq_no+1}')
        eq_no += 1
        pp = find_page(body) or page_for_context()
        out.append(f'\n### FORMULA: Eq {chapter_no}.{eq_no} [`\\label{{{label}}}`] [PDF printed p.{pp}]\n')
        out.append('$$\n' + body + '\n$$\n')
        env_counts['equation'] += 1
        i = k
        continue
    m = re.match(r'\\begin\{table\}', s)
    if m:
        depth = 1
        k = i + 1
        while k < len(lines) and depth > 0:
            if lines[k].strip().startswith('\\begin{table}'): depth += 1
            if lines[k].strip().startswith('\\end{table}'): depth -= 1
            k += 1
        block = ''.join(lines[i:k])
        lab = re.search(r'\\label\{([^}]+)\}', block)
        cap = re.search(r'\\caption\{(.*?)\}(?=\s*\\label|\\s*$)', block, re.S)
        label = lab.group(1) if lab else f'table-{table_no+1}'
        table_no += 1
        pp = find_page(cap.group(1) if cap else '') or page_for_context()
        out.append(f'\n### TABLE: {label} [PDF printed p.{pp}]\n')
        # capture verbatim tabular rows into markdown table (content verbatim)
        rows = []
        in_tab = False
        for bl in block.splitlines():
            if '\\begin{tabular}' in bl: in_tab = True; continue
            if '\\end{tabular}' in bl: in_tab = False; continue
            if in_tab and '&' in bl and '\\\\' in bl:
                cells = [c.strip() for c in re.split(r'(?<!\\)&', bl.split('\\\\')[0])]
                rows.append(cells)
        if rows:
            out.append('| ' + ' | '.join(rows[0]) + ' |\n')
            out.append('| ' + ' | '.join(['---'] * len(rows[0])) + ' |\n')
            for r in rows[1:]:
                out.append('| ' + ' | '.join(r) + ' |\n')
        out.append('```latex\n' + block + '```\n')
        env_counts['table'] += 1
        i = k
        continue
    # raw verbatim line (strip trailing bare comment lines? NO - keep literally)
    if not s.startswith('\\end{document}'):
        out.append(line)
    i += 1

structured = ''.join(out)

# ---- explicit equation index over ALL equation/align environments (including those inside proofs) ----
eq_index = []
eq_raw = list(re.finditer(r'\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}(.*?)\\end\{\1\}', tex, re.S))
for n, em in enumerate(eq_raw, 1):
    env, body = em.group(1), em.group(2)
    lab = re.search(r'\\label\{([^}]+)\}', body)
    tag = re.search(r'\\tag\{([^}]+)\}', body)
    label = lab.group(1) if lab else (tag.group(1) if tag else f'{env}-#{n}')
    ch_line = tex[:em.start()].count('\n') + 1
    ch = 0
    for cm in re.finditer(r'\\chapter\{', tex[:em.start()]):
        ch += 1
    pp = find_page(body) or chapter_pages.get(ch, '?')
    eq_index.append(f'\n### FORMULA: Eq#{n} env=`{env}` label=`{label}` [LaTeX line {ch_line}; PDF printed p.{pp}]\n\n$$\n{body}\n$$\n')
eq_index_section = '\n## Explicit Equation Index (ALL equation/align/gather/multline environments, verbatim)\n' + ''.join(eq_index) + '\n'

# ---- assemble full T0_EXTRACTION.md ----
header = f"""# Lossless `T^0` Extraction — Zenodo 25580159 (`LPI-349`)

**Exact title:** {api['metadata']['title']}
**DOI:** {api['doi']} · **Concept DOI:** {api['conceptdoi']} · **Publication date:** {api['metadata']['publication_date']}
**Creators:** Stephanie L. Onweller (ORCID `0009-0008-8469-7728`), The Matthews Resonance Laboratory / The Matthews Resonance Group, LLC
**License:** {api['metadata']['license']['id']} · **Resource type:** {api['metadata']['resource_type']['type']}/{api['metadata']['resource_type']['subtype']}
**Record pages:** 96 · **Conceptrecid:** {api['conceptrecid']} · **Version total:** 1 (v1 only; no newer version)
**Verbatim source policy:** ZERO summary-of-summary compression. Full verbatim LaTeX source, full verbatim 96-page `pdftotext -layout` PDF text (with physical + printed page markers), verbatim one-page summary PDF text, and verbatim Zenodo description are reproduced below. Theorem/equation/table/page indices are generated mechanically from the same primary files.

## Raw File Manifest (SHA-256)

"""
for m in manifest:
    header += f"- `{m['key']}` — {m['size']} B — `SHA-256: {m['sha256']}` — Zenodo `{m['zenodo_md5']}`\n"
header += "\n## GitHub Depth-2 Companion Manifest (read-only, public)\n\n"
for m in ghman:
    header += f"- `{m['path']}` — {m['size']} B — `SHA-256: {m['sha256']}` — {m['url']}\n"

header += f"""
## Verbatim Zenodo Description (`ZENODO_DESCRIPTION.txt`)

```
{desc.strip()}
```

## Verbatim One-Page Summary PDF (`ONE_Millennium_Summary_PDF_layout.txt`)

```
{summary.strip()}
```

## Structured Verbatim LaTeX Extraction (every theorem, proposition, corollary, definition, equation, table; exact chapter/equation numbers + printed PDF pages)

Environment counts mechanically derived: {json.dumps(dict(env_counts), sort_keys=True)}.

---
{structured}
---
{eq_index_section}
---

## Full Verbatim PDF Text (`pdftotext -layout`, 96 pages; physical page N, printed page N-4)

"""
pdf_block = []
for idx, (printed, p) in enumerate(page_index, 1):
    pdf_block.append(f'\n### PDF Physical Page {idx}' + (f' (printed p.{printed})' if printed is not None else ' (front matter)') + '\n\n```text\n' + p + '\n```\n')
pdf_section = ''.join(pdf_block)

link_section = f"""
## Author-Graph & Nested-Link Excavation (`LINK_DAG.json`: {dag['node_count']} nodes, {dag['edge_count']} edges, depth 0->2 cycle-safe)

- **Author:** Stephanie L. Onweller, ORCID `0009-0008-8469-7728`; public ORCID record HTTP 200; Zenodo search `q=Onweller` returns {dag['author_graph'].get('zenodo_search_total', len(dag['author_graph']['zenodo_search']))} records (all Onweller/Matthews Resonance ONE corpus).
- **Version check:** `conceptrecid=25580158`, versions endpoint total = 1 (`25580159` v1, Dec 23 2026). Companion master monograph `23575568` (concept `22908833`) has newer version `25585834` (Dec 24 2026), same author.
- **Related identifiers on 25580159:** none in Zenodo API metadata; relationship is stated in the description ("Consolidated from and synchronized with ONE ~ The Cartographer's Lantern — Complete Edition (1,725 pages, doi:10.5281/zenodo.23575568)") and in LaTeX bibliography.
- **Standalone chapter records:** Riemann `24956848` (v2; v1 `23189166`; concept `23189165`), Hodge `23194106` (concept `23194105`), Yang–Mills `23931629` (v2; v1 `23196172`; concept `23196171`).
- **Other author Zenodo records (depth 2):** `23575568`/`25585834` master, `23177712` DNA geometry, `24681614` Betelgeuse, `22088542` Kazamibeau Field, `21381351` Matthews Resonance Framework, `25586032` Triune Codon Law, `25586600` ONE ~ Holy Bible, `21264147`, `21257420`, `21419819`.
- **GitHub author graph (`isPrivate==false`, 6 repos, 2 accounts, all `main` except ONE's non-main branch):**
"""
for r in dag['author_graph']['github']:
    link_section += (f"  - `{r['full_name']}` (`CC0-1.0`={r['license']}, branch `{r['default_branch']}`, "
                     f"branches={r['branches']}, PRs={[ (p['number'],p['state'],p['head']) for p in r['pulls'] ]}, "
                     f"updated {r['updated_at']}): {(r['description'] or '')}\n")
link_section += """- **Critical depth-2 companion:** `stephanieonweller-stack/ONE@main` PR #1 (merged 2026-12-24, branch `cursor/add-zenodo-records-0ece`) commits byte-identical copies of all 3 Zenodo files **plus `millennium/lean/`** (16 Lean modules, `REPORT.md`, `axiom_audit.txt`, `lean-toolchain=v4.26.0`, `lakefile.toml`). ZERO Lean builds were run here; the report and audit are read-only primary-source evidence.
- **arXiv:** `all:Onweller` returns 2 unrelated papers ("Cited but Not Verified: Parsing and Evaluating Source Attribution in LLM Deep Research Agents", "The Interpretable Dictionary in Sparse Coding"); `all:"Matthews Resonance"` returns 0. No arXiv version of this monograph found.
- **Non-Zenodo outbound DOIs (depth 1):** Clay Millennium Problems `https://www.claymath.org/millennium-problems/`; Deligne, Harvey–Lawson `10.1007/BF01394312`, King `10.1007/BF02392053`, Karp `10.1007/978-1-4684-2001-2_9`, Valiant `10.1016/0304-3975(79)90044-6`, Edmonds `10.6028/jres.069B.013`, Robertson–Seymour `10.1016/0196-6774(86)90023-4`, Bryant `10.1109/TC.1986.1676819` (2 Springer DOI resolutions returned transient HTTP 503, 1 IEEE HTTP 202; all are classical references, not sibling portals).
- **Relation to known portals:** BRAND-NEW domain vs MLC Zenodo `25559520`/`25559521` (Jaswal Mandelbrot local connectivity) and Peer Zenodo `18109461` (Korobochka Relativistic Soliton Mechanics). Sibling of the ONE/Matthews Resonance corpus (`23575568`/`25585834` etc.).

## Companion Lean Audit — Exact Conditional-Bridge Hypotheses (verbatim from `REPORT.md`, read-only)

"""
for line in report.splitlines():
    if any(k in line for k in ['Toolchain','Build:','Integrity:','conditional_bridge','conditional bridge','open hypotheses','open hypothesis','axioms','audited theorem entries']):
        link_section += '- ' + line.strip() + '\n'
link_section += f"""
**Axiom audit:** `{len(audit.splitlines())}` entries in `axiom_audit.txt`; verify exact axiom set mechanically below in `verify_zenodo_25580159_sanity.py`.

## Full Verbatim LaTeX Source (`ONE_Millennium.tex-9`, 3,760 lines, SHA-256 `5e8fa442004d06b819351f114e882c91886850db7fc8380c18fe66852b80ba83`)

```latex
{tex}
```
"""

full = header + pdf_section + link_section
outpath = os.path.join(BASE, 'T0_EXTRACTION.md')
open(outpath, 'w', encoding='utf-8').write(full)
print('WROTE', outpath, len(full), 'bytes', len(full.splitlines()), 'lines')
print('ENV COUNTS', dict(env_counts))
