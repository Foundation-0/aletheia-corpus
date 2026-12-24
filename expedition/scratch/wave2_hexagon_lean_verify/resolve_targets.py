#!/usr/bin/env python3
"""Resolve Expected.* / Links.* declaration types+values and opaque-kind names
in statement.ndjson and solve.ndjson (one pass, raw expr lines stored, closure rendered)."""
import json, re, sys

IE_FIRST = re.compile(r'^\{"ie":(\d+),')
IE_LAST = re.compile(r',"ie":(\d+)\}$')
STR_RE = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"((?:[^"\\]|\\.)*)"\}\}$')
NUM_RE = re.compile(r'^\{"in":(\d+),"num":\{"i":(-?\d+),"pre":(\d+)\}\}$')
DECL_RE = re.compile(r'^\{"(def|theorem|axiom|opaque|type|ctor|rec|quot)":(\{.*\})\}$')

def load(path):
    strings = {}   # idx -> (pre, text)
    exprs = {}     # ie -> raw line
    decls = []     # (kind, dict)
    n_expr = 0
    with open(path) as f:
        for line in f:
            line = line.rstrip("\n")
            c = line[0]
            if c != '{':
                continue
            if line.startswith('{"in":'):
                m = STR_RE.match(line) or NUM_RE.match(line)
                if m:
                    if m.re is STR_RE:
                        strings[int(m.group(1))] = (int(m.group(2)), m.group(3))
                    else:
                        strings[int(m.group(1))] = (int(m.group(3)), m.group(2))
            elif '"ie":' in line:
                m = IE_FIRST.match(line) or IE_LAST.search(line)
                if m:
                    exprs[int(m.group(1))] = line
                    n_expr += 1
            else:
                m = DECL_RE.match(line)
                if m:
                    decls.append((m.group(1), json.loads(m.group(2))))
    return strings, exprs, decls, n_expr

def make_resolver(strings, exprs):
    def get_str(idx, depth=0):
        if idx not in strings or depth > 300:
            return f"<str#{idx}>"
        pre, s = strings[idx]
        return (get_str(pre, depth+1) if pre else "") + s

    def render(ie, depth=0):
        if ie is None or ie not in exprs or depth > 12:
            return f"<ie#{ie}>" if ie is not None else "?"
        try:
            e = json.loads(exprs[ie])
        except json.JSONDecodeError:
            return f"<badie#{ie}>"
        if 'sort' in e: return f"Sort({e['sort']})"
        if 'bvar' in e: return f"bvar{e['bvar']}"
        if 'const' in e: return get_str(e['const']['name'])
        if 'app' in e:
            return f"({render(e['app']['fn'], depth+1)} {render(e['app']['arg'], depth+1)})"
        if 'forallE' in e:
            fe = e['forallE']
            return f"∀ {get_str(fe.get('name'))}: {render(fe.get('type'), depth+1)}, {render(fe.get('body'), depth+1)}"
        if 'lam' in e:
            la = e['lam']
            return f"fun {get_str(la.get('name'))} => {render(la.get('body'), depth+1)}"
        if 'letE' in e:
            le = e['letE']
            return f"let {get_str(le.get('name'))} := {render(le.get('value'), depth+1)}; {render(le.get('body'), depth+1)}"
        if 'lit' in e: return f"lit({e['lit']})"
        if 'proj' in e: return f"(proj {e['proj'].get('idx')} {render(e['proj'].get('expr'), depth+1)})"
        if 'mdata' in e: return render(e['mdata'].get('expr'), depth+1)
        if 'none' in e: return "none"
        return f"<ie#{ie}:{list(e.keys())}>"
    return get_str, render

def main(path, label):
    print(f"##### {label}: {path}")
    strings, exprs, decls, n_expr = load(path)
    print(f"  exprs: {n_expr}, strings: {len(strings)}, decls: {len(decls)}")
    get_str, render = make_resolver(strings, exprs)

    # opaque-kind decls
    opq = [(get_str(d.get('name')), d.get('type'), d.get('value')) for k, d in decls if k == 'opaque']
    print(f"  opaque-kind decls: {len(opq)}")
    for n, t, v in opq:
        print(f"    opaque: {n} (type_ie={t}, value_ie={v})")

    # target decls
    targets = [d for k, d in decls if k in ('def', 'theorem') and any(
        p in get_str(d.get('name')) for p in ('Expected', 'Links', 'elliptic_discrete_logarithm', 'single_tape', 'SearchAt'))]
    print(f"  target decls: {len(targets)}")
    for d in targets:
        name = get_str(d.get('name'))
        print(f"  --- {name} (kind hints={d.get('hints')})")
        print(f"      type: {render(d.get('type'))}")
        print(f"      value: {render(d.get('value'))}")

    # expr 36 (type of Expected decls per audit_keys)
    if 36 in exprs:
        print(f"  expr#36 = {render(36)}")

main("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/statement.ndjson", "statement")
main("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/solve.ndjson", "solve")
