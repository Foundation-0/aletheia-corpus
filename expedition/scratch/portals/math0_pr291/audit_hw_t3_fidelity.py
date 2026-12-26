#!/usr/bin/env python3
"""Read-only PR291 T3 scanner. Lean --stdin checks the two types, never builds the proof."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
from pathlib import Path
import os
import re
import subprocess

BASE = Path(__file__).resolve().parent
PR, BSD = BASE / 'pr291_repo', BASE / 'bsd-further'
T = PR / 'studies/bsd-further-transfers'
HW, BR = T / 'hasse-weil', T / 'bridge'
FC = BR / '.lake/packages/formal_conjectures'
TOP = HW / 'HasseWeilRat.lean'
UP = FC / 'FormalConjectures/Wikipedia/HasseWeil.lean'
FLAGS = 'axiom axioms sorry admit opaque implemented_by extern unsafe partial native_decide debug.skipKernelTC sorryAx mkSorry addDecl addAndCompile ofReduceBool run_cmd'.split()
TOKEN = re.compile(r'(?<![\w\'])(' + '|'.join(map(re.escape, FLAGS)) + r")(?![\w'])")
OPTION = re.compile(r'\bset_option\s+([.\w]+)\s+false\b')
IMPORT = re.compile(r'^[ \t]*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([.\w]+)[ \t]*$', re.M)
LEX = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"', re.S)
BLOCK = re.compile(r'/-|-/')

def check(ok, detail):
    if not ok:
        raise ValueError(detail)

def code(s):
    """Blank nested comments and string literals, keeping offsets and line numbers."""
    out, pos = [], 0
    while m := LEX.search(s, pos):
        out.append(s[pos:m.start()])
        pos = m.end()
        depth = int(m[0] == '/-')
        while depth:
            b = BLOCK.search(s, pos)
            check(b, 'unterminated comment')
            depth += 1 if b[0] == '/-' else -1
            pos = b.end()
        out.append(re.sub('[^\n]', ' ', s[m.start():pos]))
    return ''.join(out) + s[pos:]

def git(root, *args):
    return subprocess.check_output(['git', '--no-optional-locks', '-C', root, *args]).decode().strip()

def tree(root, rev, sub):
    check(git(root, 'rev-parse', 'HEAD') == rev, root)
    return {row.split('\t')[1]: row.split()[2] for row in
            git(root, 'ls-tree', '-r', rev, '--', sub).splitlines()}

def read(p, root, blobs):
    raw = p.read_bytes()
    blob = sha1(b'blob %d\0' % len(raw) + raw).hexdigest()
    check(blob == blobs[str(p.relative_to(root))], p)
    return raw.decode()

def scan():
    check(TOKEN.findall(code('/- /- axiom -/ sorry -/ "--unsafe" admit -- opaque\npartial def x')) == ['admit', 'partial'], 'mask')
    check(OPTION.findall(code('set_option a.b /-x-/ false in')) == ['a.b'], 'option')
    check(set(TOKEN.findall(' '.join(FLAGS))) == set(FLAGS), 'controls')
    top = read(TOP, PR, tree(PR, 'cd2afeb94a6dcb611016da22cff71effddb48080', TOP.relative_to(PR)))
    up = read(UP, FC, tree(FC, 'c77fdd446d23539302aa73bcfae4a9fa962b8382', UP.relative_to(FC)))
    blobs = tree(BSD, '1446e4a2e8e4e4ca21710aa47ace935c2db14e9f', 'OAI')
    todo, seen, hits, data = ['HasseWeilRat'], set(), defaultdict(list), []
    opts, counts = Counter(), Counter()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        path = name.replace('.', '/') + '.lean'
        raw = top if name == 'HasseWeilRat' else read(BSD / path, BSD, blobs)
        s = code(raw)
        deps = IMPORT.findall(s)
        check(len(deps) == len(re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)*import\b', s)), path)
        local = [d for d in deps if d.startswith('OAI.')]
        check(all(d.split('.')[0] in {'Mathlib','OAI','Lean','Init','Std'} for d in deps), deps)
        todo.extend(local)
        if name == 'HasseWeilRat':
            check(len(set(local)) == 6, deps)
            check(not TOKEN.search(s) and not OPTION.search(s), path)
        else:
            data.append((path, raw.count('\n') + int(not raw.endswith('\n')), len(raw.encode())))
            counts['edges'] += len(local)
        for regex in (TOKEN, OPTION):
            for m in regex.finditer(s):
                kind = m[1] if regex is TOKEN else 'set_option ' + m[1] + ' false'
                hits[kind].append(f"{path}:{s.count(chr(10), 0, m.start()) + 1}")
                if regex is OPTION:
                    opts[m[1]] += 1
        for key in ('Classical.choose', 'Classical.choice', 'noncomputable def', ':= True', ': 0 = 0'):
            counts[key] += len(re.findall(re.escape(key)+r'\b', s))
        check(not re.search(r"\b(?:def|structure|class|abbrev|inductive)\s+(?:[\w.]+\.)?(?:IsElliptic|AnalyticAt|LFunction|LSeries|WeierstrassCurve|localPolynomial)\b", s), path)
    dims = len(data), sum(d[1] for d in data), sum(d[2] for d in data)
    check(dims == (1405, 188376, 7211768), dims)
    print('OAI modules lines bytes', *dims, 'plus clean wrapper, 6 roots. Git blobs match.')
    print('Lexical counts', sorted(counts.items()))
    for key in FLAGS:
        print(key, len(hits[key]))
    print('set_option false', sum(opts.values()), sorted(opts.items()))
    for key, sites in sorted(hits.items()):
        for site in sorted(sites):
            print(key, site)
    check(not any(hits[k] for k in FLAGS if k not in ('opaque','partial')), 'review flag')
    return top, up

def exact():
    # First curve has discriminant 37. Remaining models have v_5(Δ) < 12.
    check(Fraction(3,2) < 2 and Fraction(3,2) - Fraction(1,2) == 1, 'strip')
    for p,a,b,c,d,e,expected in [(2,0,1,-1,0,2,-2),(3,0,1,-1,0,3,-3),
                                 (5,1,0,0,5,0,1),(5,2,0,0,5,0,-1),(5,0,0,0,5,0,0)]:
        # y² + b y = x³ + a x² + c x + d. Count all points, including a node/cusp and infinity.
        card = 1 + sum((y*y+b*y-x**3-a*x*x-c*x-d) % p == 0 for x in range(p) for y in range(p))
        tr = p + 1 - card
        check(tr == expected and (e or tr == sum(y*y % p == a for y in range(p))-1), 'trace')
        pp = [1,tr]
        for _ in range(7):
            pp.append(tr*pp[-1] - e*pp[-2])
        for k in range(9):
            check(sum(v*pp[k-j] for j,v in enumerate((1,-tr,e)) if j <= k) == int(k == 0), 'inverse')
        print('p card trace det pp[0:4]',p,card,tr,e,pp[:4])

def signature(top, up):
    # Re-elaborate both types on HW. On BR compare against the upstream declaration TYPE only.
    def prop(src):
        m = re.search(r'theorem exists_hasAnalyticContinuation_rat\s+([^\n]+)\s*:\s*(.*?)\s*:=', code(src), re.S)
        check(m, 'theorem missing')
        return '∀ ' + m[1].strip() + ', ' + m[2]
    body = re.search(r'def HasAnalyticContinuation .*?:=\s*[^\n]+', code(up)).group()
    var = re.search(r'variable (\{K .*?\[NumberField K\])', code(up)).group(1)
    subject, ref = prop(top), prop(up)
    check(subject.split() == '∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s'.split(), subject)
    src = '''import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Analytic.Basic
variable VARS
BODY
def Target : Prop := REF
example : (SUBJECT) = Target := rfl
open Lean Elab Command Term in
run_cmd liftTermElabM do
  let t ← elabType (← `(SUBJECT))
  synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  if t.hasMVar then throwError "mvar"
  unless ← Meta.isDefEq t (mkConst ``Target) do throwError "mismatch"
  let env ← getEnv
  for c in t.getUsedConstants do
    let some i := env.getModuleIdxFor? c | throwError "local {c}"
    logInfo m!"CONST {c} {env.header.moduleNames[i.toNat]!}"
'''.replace('VARS', var).replace('BODY', body).replace('REF', ref).replace('SUBJECT', subject)
    bridge = 'import FormalConjectures.Wikipedia.HasseWeil\nopen Lean ' + src.split('open Lean ')[1]
    bridge = bridge.replace('(mkConst ``Target)', '(← getConstInfo ``HasseWeil.exists_hasAnalyticContinuation_rat).type')
    for pkg, ver, commit, text in [
            (HW, '4.34.1', 'd13f23b723b8a846827a245b89c10fc7d3f11612', src),
            (BR, '4.33.1', '0df444a360eaa60ab8c11dca51a86af692955474', bridge)]:
        pk = pkg / '.lake/packages'
        check(git(pk/'mathlib','rev-parse','HEAD') == commit, 'Mathlib')
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in sorted(pk.glob('*/.lake/build/lib/lean')) if 'bsd-further' not in p.parts))
        lean = Path.home()/f'.elan/toolchains/leanprover--lean4---v{ver}/bin/lean'
        out = subprocess.run([lean, '-DautoImplicit=false','--stdin'], input=text, text=True, env=env, cwd=BASE, capture_output=True)
        check(out.returncode == 0, out.stderr + out.stdout)
        const = dict(re.findall(r'^CONST (\S+) (\S+)$',out.stdout,re.M))
        check({'AnalyticAt','WeierstrassCurve','WeierstrassCurve.IsElliptic','WeierstrassCurve.LSeries','Complex.re'} <= const.keys(), const)
        for k,v in sorted(const.items()):
            print('CONST',ver,k,v)
        origins = Counter(m.split('.')[0] for m in const.values())
        other = sum(n for k,n in origins.items() if k not in ('Mathlib','Init','Lean','Std'))
        print('Extracted signature defeq',ver,sorted(origins.items()),'custom',other)
        check(other == 0, origins)

if __name__ == '__main__':
    sources = scan()
    exact()
    signature(*sources)
    print('PASS source and type checks only')
