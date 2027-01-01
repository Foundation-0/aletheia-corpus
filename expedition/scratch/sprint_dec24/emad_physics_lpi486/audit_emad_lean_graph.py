#!/usr/bin/env python3
"""LPI-486. Snapshot-specific source census and exact local Lean dependency queries.

Run with no flags for the census, --json for all source and term edges, or
--path Physics.fromTrue Physics.physical for a shortest path. Regenerate the
compiled edge cache separately, starting in this audit directory, with
    cd repo
    lake build +Solution:olean +Derivations:olean +Limits:olean +Reflection.Consolidation:olean
    lake env lean -o .lake/build/lib/lean/Checks.olean Checks.lean
    lake env lean --run ../audit_export.lean > ../edges.tsv
    cd ..
    python3 audit_emad_lean_graph.py --pack edges.tsv
The timed scanner needs only stdlib, repo sources and the supplied cache.
"""
from collections import Counter, deque
from pathlib import Path
import argparse, graphlib, gzip, hashlib, json, re, sys, time

BASE = Path(__file__).resolve().parent
CACHE = BASE / 'emad_terms.tsv.gz'
KEYS = 'theorem lemma def structure class axiom opaque sorry native_decide'.split()
# These files have regular declaration commands, no custom declaration macros.
DECL = re.compile(r'^[ \t]*(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial)\s+)*'
                  r'(theorem|lemma|def|structure|class|axiom|opaque|abbrev|inductive|example|instance)\b'
                  r'[ \t]*([^\s:({\[]*)')
IMPORT = re.compile(r'^(?:public )?import (?:all )?([\w.]+)$')
MARK = re.compile(r'\b(sorry|sorryAx|admit|native_decide)\b')
START = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
NEST = re.compile('/-|-/')


def code(s):
    """Mask nested comments, line comments and string literals, preserving positions."""
    out, i = [], 0
    while m := START.search(s, i):
        out.append(s[i:m.start()])
        j = m.end()
        if m[0] == '/-':
            depth = 1
            while depth:
                k = NEST.search(s, j)
                if not k:
                    raise ValueError('unclosed block comment')
                depth += 1 if k[0] == '/-' else -1
                j = k.end()
        out.append(re.sub('[^\n]', ' ', s[m.start():j]))
        i = j
    return ''.join(out) + s[i:]


def scan(root):
    digest = hashlib.sha256()
    mods = {}
    paths = sorted(p for p in root.rglob('*.lean') if '.lake' not in p.relative_to(root).parts)
    for p in paths + [root/'lean-toolchain', root/'lake-manifest.json']:
        name = p.relative_to(root).as_posix()
        raw = p.read_bytes()
        digest.update(name.encode()+b'\0'+hashlib.sha256(raw).digest())
        if p.suffix != '.lean':
            continue
        rows, imports, count = [], [], Counter()
        for i, line in enumerate(code(raw.decode()).splitlines(), 1):
            if m := DECL.match(line):
                count[m[1]] += 1
                rows.append([i, m[1], m[2]])
            if m := IMPORT.fullmatch(line.strip()):
                imports.append([i, m[1], line.strip()])
            for mark in MARK.findall(line):
                count[mark] += 1
                rows.append([i, mark, ''])
        mods[name[:-5].replace('/', '.')] = dict(file=name, counts=count, commands=rows, imports=imports)
    for m in mods.values():
        m['local'] = sorted({j for _, j, _ in m['imports'] if j in mods})
    graph = {n: m['local'] for n, m in mods.items()}
    list(graphlib.TopologicalSorter(graph).static_order())
    return mods, graph, digest.hexdigest()


def route(graph, start, end=None):
    parent = {start: None}
    q = deque([start])
    while q:
        n = q.popleft()
        if n == end:
            path = []
            while n is not None:
                path.append(n)
                n = parent[n]
            return path[::-1]
        for k in graph[n]:
            if k not in parent:
                parent[k] = n
                q.append(k)
    return set(parent) if end is None else []


def terms(raw, modules):
    edges, owners, axs = {}, {}, {}
    for row in raw.decode().splitlines():
        m, name, *links = row.rstrip('\t').split('\t')
        if m == '!':
            axs[name] = links
        else:
            if name in owners:
                raise ValueError(name)
            edges[name], owners[name] = links, m
    if set(owners.values()) != set(modules) - {'Replay', 'lakefile'}:
        raise ValueError('incomplete module coverage')
    if any(k not in edges for v in edges.values() for k in v):
        raise ValueError('dangling edge')
    if set(axs['*']) != {'propext', 'Classical.choice', 'Quot.sound'}:
        raise ValueError(axs)
    return edges, owners, axs


def main():
    t = time.process_time()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--json', action='store_true')
    p.add_argument('--pack', type=Path)
    p.add_argument('--path', nargs=2, metavar=('FROM','TO'))
    p.add_argument('--source-only', action='store_true')
    args = p.parse_args()
    mods, graph, stamp = scan(BASE / 'repo')
    total = Counter(dict.fromkeys(KEYS, 0))
    for m in mods.values():
        total.update(m['counts'])
    report = dict(sha256=stamp, files=len(mods), totals=total, modules=mods,
                  import_commands=sum(len(m['imports']) for m in mods.values()),
                  local_edges=sum(map(len, graph.values())),
                  closures={n: len(route(graph, n)) for n in ('Derivations','Limits','Determination',
                            'Physics.Cascade.Consequences','Solution','Formulation','Bridge.Systems',
                            'Bridge.Carriers','Bridge.Equations','Bridge.Laws','Checks')})
    if not args.source_only:
        if args.pack:
            payload = args.pack.read_bytes()
            terms(payload, mods)
            CACHE.write_bytes(gzip.compress(stamp.encode()+b'\n'+payload, mtime=0))
        key, payload = gzip.decompress(CACHE.read_bytes()).split(b'\n', 1)
        if key.decode() != stamp:
            sys.exit('Lean inputs changed. Re-export terms or use --source-only.')
        edges, owners, axs = terms(payload, mods)
        roots = ['Physics.fromTrue', 'Physics.oneLaw', 'Physics.determination', 'Physics.commonLaw',
                 'Physics.Entailment.run','Physics.physical','Palomar.oneLaw_iff','Limits.right_limit']
        def summary(n):
            reach = route(edges, n)
            return [len(reach),len({owners[k] for k in reach})]
        report.update(terms=edges, owners=owners, axioms=axs, nodes=len(edges),
                      term_edges=sum(map(len,edges.values())), reach={n:summary(n) for n in roots})
    if args.path:
        g = graph if args.path[0] in graph else report.get('terms', {})
        if any(n not in g for n in args.path):
            sys.exit('Use two exact module names or two exact compiled names.')
        print(' -> '.join(route(g,*args.path)) or 'unreachable')
    elif args.json:
        json.dump(report, sys.stdout, ensure_ascii=False)
    else:
        for k,v in report.items():
            if k not in ('modules','owners','terms'):
                print(k,v)
        for n in ('lakefile','Checks','Replay'):
            print(n, dict(mods[n]['counts']))
    print(f'CPU {time.process_time()-t:.3f}s',file=sys.stderr)


if __name__ == '__main__':
    main()
