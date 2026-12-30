"""Inspect the four sources as syntax and run controlled one-edit probes in disposable copies."""
from pathlib import Path
import ast
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
src=root/sys.argv[1]
for f in sorted(src.glob('*.py')):
    t=ast.parse(f.read_bytes())
    nodes=list(ast.walk(t))
    print(f.name,'imports',sorted(ast.unparse(n) for n in nodes if isinstance(n,(ast.Import,ast.ImportFrom))))
    for desc,pred in [
        ('assert',lambda n:isinstance(n,ast.Assert)),
        ('inexact literal',lambda n:isinstance(n,ast.Constant) and type(n.value) in (float,complex)),
        ('direct float call',lambda n:isinstance(n,ast.Call) and ast.unparse(n.func).split('.')[-1] in ('float','complex')),
        ('division',lambda n:isinstance(getattr(n,'op',None),(ast.Div,ast.FloorDiv))),
        ('power',lambda n:isinstance(getattr(n,'op',None),ast.Pow)),
        ('numeric conversions',lambda n:isinstance(n,ast.Call) and ast.unparse(n.func) in ('int','divmod','bool','pow')),
        ('exception cases',lambda n:isinstance(n,(ast.ExceptHandler,ast.Try,ast.Pass))),
        ('identity comparison',lambda n:isinstance(n,ast.Compare) and ast.dump(n.left)==ast.dump(n.comparators[0])),
        ('boolean literal',lambda n:isinstance(n,ast.Constant) and type(n.value) is bool)]:
        print(desc,sorted(set(n.lineno for n in nodes if pred(n))))
    print('calls',sorted(set(ast.unparse(n.func) for n in nodes if isinstance(n,ast.Call))))
    if f.name.startswith('mutate'):
        table=next(n.value for n in t.body if isinstance(n,ast.Assign) and ast.unparse(n.targets[0])=='MUTANTS')
        for a in table.elts:
            key={'I':'independent_recheck','V':'verify_kp599'}[a.elts[1].id]
            old,new=[x.value for x in a.elts[2:]]
            s=(src/(key+'.py')).read_text()
            if s.count(old)!=1 or old==new: raise ValueError('invalid edit')
            ast.parse(s.replace(old,new))
        print('valid unique replacements',len(table.elts))
V='verify_kp599.py'
I='independent_recheck.py'
tests=[
    ('truthy integer',V,'ok = bool(ok)','ok = 7'),
    ('boolean coordinate',V,'(8, HALF, 0), (0, 8, HALF)','(8, HALF, False), (0, 8, HALF)'),
    ('implicit inexact power',V,'HALF = Fraction(1, 2)','HALF = Fraction(2 ** -1)'),
    ('aliased conversion',V,'HALF = Fraction(1, 2)','alias = float\nHALF = Fraction(alias("0.5"))'),
    ('tangent excluded',V,'t * t > 4 * Ri * Rj','t * t >= 4 * Ri * Rj'),
    ('tangent excluded',I,'t * t > 4 * Ra * Rb','t * t >= 4 * Ra * Rb'),
    ('changed sample',I,'st = 2026','st = 2027'),
    ('skipped section',V,'C2, C3, C4, C5','C2, C3, C5'),
    ('boolean denominator',I,'Q(1)] * 16','Q(True)] * 16'),
    ('wrong small displacement',V,'c = Fr(1, 100)','c = Fr(1, 101)'),
    ('integer claim',I,'len(P) == N)','7)'),
    ('integer check',V,'N == exp["N"])','7)')]
with TemporaryDirectory(dir=root) as tmp:
    p=Path(tmp)
    for f in (I,V): shutil.copyfile(src/f,p/f)
    for name,f,old,new in tests:
        s=(src/f).read_text()
        if s.count(old)!=1:
            print('no longer applicable',name)
            continue
        (p/f).write_text(s.replace(old,new))
        r=subprocess.run([sys.executable,'-I','-B',f],cwd=p,capture_output=True,timeout=30)
        g=(src/'R4_logs'/(f[:-3]+'.IB.out')).read_bytes()
        print('probe',f,name,'rc',r.returncode,'stderr bytes',len(r.stderr),'same stdout',r.stdout==g)
        (p/f).write_text(s)
