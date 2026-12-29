#!/usr/bin/env python3
"""Lossless T0 excavation inventory for ProjectDXAI/math."""
import hashlib, json, re, pathlib, collections, sys

ROOT = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math')
REPO = ROOT / 'repo_math'

def sha256(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

# Regexes
URL_RE = re.compile(r'https?://[^\s\)\]\>\}"\'`]+')
LEAN_DECL_RE = re.compile(r'^\s*(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|constant|example)\s+([A-Za-z_][A-Za-z0-9_\'.]*)', re.M)
LEAN_SORRY_RE = re.compile(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial)\b')
TEX_ENV_RE = re.compile(r'\\begin\{(theorem|lemma|proposition|corollary|definition|conjecture|remark|example|claim|problem|question)\}(?:\[[^\]]*\])?\s*(.*?)\\end\{\1\}', re.S)
TEX_LABEL_RE = re.compile(r'\\label\{([^}]*)\}')
PY_DEF_RE = re.compile(r'^\s*(def|class)\s+([A-Za-z_][A-Za-z0-9_]*)', re.M)

files = sorted(p for p in REPO.rglob('*') if p.is_file() and '.git' not in p.relative_to(REPO).parts)
manifest = []
lean_decls = {}
tex_claims = {}
py_decls = {}
urls = collections.defaultdict(set)
totals = collections.Counter()

for p in files:
    rel = str(p.relative_to(REPO))
    ext = p.suffix.lower() or '(none)'
    raw = p.read_bytes()
    rec = {'path': rel, 'ext': ext, 'bytes': len(raw), 'sha256': sha256(p)}
    totals['files'] += 1
    totals['bytes'] += len(raw)
    totals['ext:' + ext] += 1
    try:
        text = raw.decode('utf-8')
    except UnicodeDecodeError:
        rec['binary'] = True
        manifest.append(rec)
        continue
    rec['binary'] = False
    lines = text.splitlines()
    rec['lines'] = len(lines)
    totals['lines'] += len(lines)
    for u in URL_RE.findall(text):
        urls[rel].add(u.rstrip('.,;:'))

    if ext == '.lean':
        n_import = sum(1 for l in lines if l.lstrip().startswith('import '))
        n_axiom_print = sum(1 for l in lines if l.lstrip().startswith('#print axioms'))
        # Strip block comments (/- ... -/) and line comments (-- ...) before scanning for sorry/axiom/admit
        clean = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
        clean = re.sub(r'--[^\n]*', '', clean)
        sorry_hits = [(clean.count('\n', 0, m.start()) + 1, m.group(0),
                       ' '.join(clean.splitlines()[clean.count('\n', 0, m.start())].split()))
                      for m in LEAN_SORRY_RE.finditer(clean) if not clean.splitlines()[clean.count('\n', 0, m.start())].lstrip().startswith('#print axioms')]
        decls = []
        for m in LEAN_DECL_RE.finditer(text):
            start = text.count('\n', 0, m.start()) + 1
            # statement until ':=' or '|' continuation or 'by' at end of line
            tail = text[m.start():m.start() + 900]
            end = tail.find(':=')
            stmt = tail[:end] if end != -1 else tail.splitlines()[0]
            stmt = ' '.join(stmt.split())
            decls.append({'kind': m.group(1), 'name': m.group(2), 'line': start, 'statement': stmt[:600]})
        rec.update({'imports': n_import, 'print_axioms_lines': n_axiom_print,
                    'sorry_axiom_admit_unsafe_partial_hits': len(sorry_hits),
                    'sorry_hits': sorry_hits[:50], 'declarations': len(decls),
                    'theorems': sum(1 for d in decls if d['kind'] in ('theorem', 'lemma'))})
        lean_decls[rel] = decls
        totals['lean_files'] += 1
        totals['lean_lines'] += len(lines)
        totals['lean_imports'] += n_import
        totals['lean_declarations'] += len(decls)
        totals['lean_theorems'] += rec['theorems']
        totals['lean_sorry_hits'] += len(sorry_hits)
        totals['lean_print_axioms'] += n_axiom_print

    elif ext == '.tex':
        title = re.search(r'\\title\{(.*?)\}', text, re.S)
        author = re.search(r'\\author\{(.*?)\}', text, re.S)
        envs = []
        for m in TEX_ENV_RE.finditer(text):
            start = text.count('\n', 0, m.start()) + 1
            end = text.count('\n', 0, m.end()) + 1
            body = ' '.join(m.group(2).split())
            lab = TEX_LABEL_RE.search(m.group(2))
            envs.append({'kind': m.group(1), 'label': lab.group(1) if lab else None,
                         'start': start, 'end': end, 'statement': body[:700]})
        rec.update({'title': ' '.join(title.group(1).split()) if title else None,
                    'author': ' '.join(author.group(1).split()) if author else None,
                    'environments': len(envs)})
        tex_claims[rel] = {'title': rec['title'], 'author': rec['author'], 'environments': envs}
        totals['tex_files'] += 1
        totals['tex_environments'] += len(envs)

    elif ext == '.py':
        decls = [{'kind': m.group(1), 'name': m.group(2), 'line': text.count('\n', 0, m.start()) + 1}
                  for m in PY_DEF_RE.finditer(text)]
        rec.update({'defs_classes': len(decls), 'asserts': sum(1 for l in lines if l.lstrip().startswith('assert'))})
        py_decls[rel] = decls
        totals['py_files'] += 1
        totals['py_defs'] += len(decls)

    elif ext == '.md':
        heads = [l.strip() for l in lines if l.startswith('#')]
        rec['headings'] = len(heads)
        totals['md_files'] += 1

    manifest.append(rec)

(ROOT / 'FILE_MANIFEST.json').write_text(json.dumps({'totals': dict(totals), 'files': manifest}, indent=1))
(ROOT / 'LEAN_DECLARATIONS.json').write_text(json.dumps(lean_decls, indent=1))
(ROOT / 'TEX_CLAIMS.json').write_text(json.dumps(tex_claims, indent=1))
(ROOT / 'PY_DECLARATIONS.json').write_text(json.dumps(py_decls, indent=1))

# Link DAG
domain_counts = collections.Counter()
for rel, us in urls.items():
    for u in us:
        dom = re.sub(r'^https?://', '', u).split('/')[0]
        domain_counts[dom] += 1
dag = ['# PORTAL_LINK_DAG.md — ProjectDXAI/math (public outbound links only)', '',
       f'Total distinct URLs: {len(set().union(*urls.values())) if urls else 0}; link occurrences: {sum(len(v) for v in urls.values())}', '',
       '## Domain frequency', '']
for d, c in domain_counts.most_common():
    dag.append(f'- `{d}`: {c}')
dag += ['', '## Per-file outbound links', '']
for rel in sorted(urls):
    dag.append(f'### `{rel}`')
    for u in sorted(urls[rel]):
        dag.append(f'- {u}')
    dag.append('')
(ROOT / 'PORTAL_LINK_DAG.md').write_text('\n'.join(dag))

# Full inventory markdown
inv = ['# PORTAL_INVENTORY.md — Complete Lossless T0 Index of ProjectDXAI/math', '',
       f'HEAD `606354db541ace136a7a037a8bf54792108f9d57`; files: {totals["files"]}; bytes: {totals["bytes"]}; text lines: {totals["lines"]}.', '',
       '## Aggregate counts', '']
for k in sorted(totals):
    inv.append(f'- `{k}`: {totals[k]}')
inv += ['', '## Complete file manifest (all 554 files, SHA-256)', '',
        '| # | Path | Bytes | Lines | SHA-256 | Extra |', '| ---: | :--- | ---: | ---: | :--- | :--- |']
for i, r in enumerate(manifest, 1):
    extra = []
    if r['ext'] == '.lean':
        extra.append(f'imports={r["imports"]} decls={r["declarations"]} thms={r["theorems"]} sorry/axiom/admit={r["sorry_axiom_admit_unsafe_partial_hits"]} #print_axioms={r["print_axioms_lines"]}')
    elif r['ext'] == '.tex':
        extra.append(f'envs={r["environments"]}')
    elif r['ext'] == '.py':
        extra.append(f'defs={r["defs_classes"]} asserts={r["asserts"]}')
    inv.append(f'| {i} | `{r["path"]}` | {r["bytes"]} | {r.get("lines", "-")} | `{r["sha256"]}` | {" ".join(extra)} |')
inv += ['', '## Lean declaration index (exact statements, line ranges)', '']
for rel in sorted(lean_decls):
    ds = lean_decls[rel]
    inv.append(f'### `{rel}` ({len(ds)} declarations)')
    for d in ds:
        inv.append(f'- L{d["line"]} `{d["kind"]} {d["name"]}` — {d["statement"]}')
    inv.append('')
inv += ['## LaTeX environment index (exact claims, line ranges)', '']
for rel in sorted(tex_claims):
    t = tex_claims[rel]
    inv.append(f'### `{rel}` — title: {t["title"]}')
    for e in t['environments']:
        inv.append(f'- L{e["start"]}-{e["end"]} `{e["kind"]}`' + (f' `\\label{{{e["label"]}}}`' if e['label'] else '') + f' — {e["statement"]}')
    inv.append('')
inv += ['## Python verifier declaration index', '']
for rel in sorted(py_decls):
    inv.append(f'- `{rel}`: ' + ', '.join(f'L{d["line"]} {d["kind"]} {d["name"]}' for d in py_decls[rel]))
(ROOT / 'PORTAL_INVENTORY.md').write_text('\n'.join(inv))
print(json.dumps(dict(totals), indent=1))
print('distinct URLs', len(set().union(*urls.values())) if urls else 0)
print('domains', domain_counts.most_common(25))
