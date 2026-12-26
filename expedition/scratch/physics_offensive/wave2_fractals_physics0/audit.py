import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

repo = sys.argv[1]
base = Path(os.environ['C']) / repo
work = Path(os.environ['W'])
folder, branch = ('F', 'FB') if repo == 'fractals' else ('P', 'PB')
path, name = os.environ[folder], os.environ[branch]
study = base / path
files = sorted('README.md ANALYSIS.md FUTURE_BACK_UNLOCKS.md verify.py CERT.json SHA256SUMS'.split())
author = 'Ahraz Arifuddin <shahid@askaconsult.com>'

def require(ok, what):
    if not ok:
        raise ValueError(what)

def git(*args):
    return sp.check_output(['git', *args], cwd=base).decode().strip()

require(git('branch', '--show-current') == name, 'branch')
require(git('var', 'GIT_AUTHOR_IDENT').startswith(author + " "), 'author')
if git('rev-parse','HEAD') != git('rev-parse','origin/main'):
    require(git('log','-1','--format=%an <%ae>') == author, 'author after commit')
    require(git('log','-1','--format=%cn <%ce>') == author, 'committer')
    require(git('log','-1','--format=%B') == (work/f'{repo}-title.txt').read_text().strip(), 'message')
require(git('diff', '--cached', '--name-only', 'origin/main').splitlines() ==
        sorted(f'{path}/{f}' for f in files), 'diff scope')
git('diff','--cached','--check','origin/main')
require(git('diff','--name-only') == '', 'unstaged changes')
require(sorted(p.name for p in study.iterdir()) == files, 'unexpected output')
require(not list(base.rglob('__pycache__')), 'bytecode')
bad = re.compile(r'\b(?:LPI-|EXP-|SOP-|WALL-|K-\d|Track\s+S\d|co-authored-by|openai|anthropic|claude|gpt|chatgpt|qwen|copilot|codex|deepseek|gemini|grok|mistral|llama|shahid|google ai|model_id)|/home/|/Users/|(?:gh[pousr]_|github_pat_|sk-[a-z0-9_-]{12}|AKIA[A-Z0-9]{16}|-----BEGIN .*PRIVATE KEY|(?:token|secret|password|api[_-]?key)\s*[=:])', re.I)
for f in [study/x for x in files] + [work/f'{repo}-title.txt',work/f'{repo}-pr.md']:
    require(not bad.search(f.read_text()), str(f.name)+' hygiene')
tree = ast.parse((study/'verify.py').read_text())
for node in ast.walk(tree):
    require(not isinstance(node, ast.Assert), 'assert')
    require(not (isinstance(node,ast.Constant) and isinstance(node.value,(complex,float))), 'literal')
    require(not (isinstance(node,ast.Name) and node.id in ('float','complex')), 'constructor')
sp.run(['sha256sum','-c','SHA256SUMS'], cwd=study, check=True)
data = (study/'CERT.json').read_bytes()
modes = ['-I -B', '-I -O -B', '-I -B -W error','-I -O -B -W error']
for mode in modes:
    result=sp.run(['python3',*mode.split(), 'verify.py'],cwd=study,check=True,capture_output=True)
    require(result.stdout==data and not result.stderr, mode)
    print(mode, hashlib.sha256(data).hexdigest())
require(sum(json.loads(data)['by_test'].values()) == json.loads(data)['checks'], 'sum')
print('checks', json.loads(data)['checks'])
with tempfile.TemporaryDirectory(dir=work) as d:
    d=Path(d)
    src=(study/'verify.py').read_text()
    (d/'verify.py').write_text(src)
    for defect in [data.replace(b'"checks": ',b'"checks": 1'), data[:-1], b'{}',data+b'{}']:
        (d/'CERT.json').write_bytes(defect)
        r=sp.run(['python3','-I','-O','-B','verify.py'],cwd=d,capture_output=True)
        require(r.returncode!=0 and b'ValueError: certificate mismatch' in r.stderr,'bad cert accepted')
    print('4 malformed or corrupted certificate tests rejected')
    mutants = [('27*h*h','26*h*h'),('0 < (x-u)','0 <= (x-u)'),('a*v**3, b*A','a*v**2, b*A'),('3*u*u','2*u*u')] if repo=='fractals' else [('2*u + v, u','2*u - v, u'),('Q(4)/D**2','Q(5)/D**2'),('(-1)**k*comb','1**k*comb'),('Q(11, 24)','Q(10, 24)')]
    for old,new in mutants:
        require(old in src, 'mutation target '+old)
        (d/'verify.py').write_text(src.replace(old,new,1))
        r=sp.run(['python3','-I','-O','-B','verify.py','--emit'],cwd=d,capture_output=True)
        require(r.returncode!=0 and b'ValueError: ' in r.stderr,'mutant '+old+' '+r.stderr.decode()[-120:])
        print(old,'->',new, r.stderr.decode().splitlines()[-1])
require(not list(base.rglob('__pycache__')), 'post bytecode')
print('R4_PARITY=PASS HYGIENE_SCAN=PASS CACHE=0')
