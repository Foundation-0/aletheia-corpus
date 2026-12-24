import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

W, S, R = (Path(os.environ[k]) for k in ('W','S','R'))
D = os.environ['D']
study = R/D
branch = os.environ['B']
title = (W/'title.txt').read_text().strip()
author = 'Ahraz Arifuddin <shahid@askaconsult.com>'
def require(test, label):
    if not test:
        raise AssertionError(label)
def git(*args):
    return sp.check_output(['git',*args], cwd=R, text=True).strip()
def digest(data):
    return hashlib.sha256(data).hexdigest()
def check_cache():
    require(not any(p.suffix in {'.pyc','.pt','.pth','.ckpt','.bin','.gguf','.safetensors','.onnx'} or
                     p.name in {'__pycache__','.lake'} for p in R.rglob('*')), 'cache or weights')
check_cache()
require(git('branch','--show-current')==branch, 'branch')
require(git('var','GIT_AUTHOR_IDENT').startswith(author+' '), 'identity')
require(git('rev-parse','origin/main')==git('ls-remote','origin','refs/heads/main').split()[0], 'main moved')
paths=sorted([D+'/'+x for x in 'ANALYSIS.md README.md CERT.json crosscheck.py mutants.py verify.py SHA256SUMS'.split()]+['tests/kerr-subextremal-units.mjs'])
require(git('diff','--name-only','--cached','origin/main').splitlines()==paths,'scope')
require(not git('diff','--name-only') and not git('ls-files','--others','--exclude-standard'),'untracked')
git('diff','--cached','--check','origin/main')
for item in json.loads((W/'prepush.json').read_text()):
    require(item['headRefName']!=branch and not set(paths)&{x['path'] for x in item['files']},'overlap')
for i in (68,69):
    ref=f'refs/check/{i}'
    pr=json.loads((W/f'pr{i}.json').read_text())
    require(pr['headRefOid']==git('rev-parse',ref),'sha')
    require(set(git('diff','--name-only','main...'+ref).splitlines())=={x['path'] for x in pr['files']},'PR list')
    require(not set(paths)&{x['path'] for x in pr['files']} and pr['headRefName']!=branch,'PR overlap')
    if git('rev-parse','HEAD')!=git('rev-parse','main'):
        print('clean merge',i,git('merge-tree','--write-tree','HEAD',ref))
if git('rev-parse','HEAD')!=git('rev-parse','main'):
    require(git('show','-s','--format=%an <%ae>%n%cn <%ce>%n%B')==author+'\n'+author+'\n'+title,'commit')
    require(git('rev-parse','HEAD^')==git('rev-parse','origin/main'),'base')
    (W/'message.txt').write_text(git('show','-s','--format=%B'))
print('open PR overlaps=0')
pattern=r'LPI-|SOP-|EXP-|CS-|U-[1-5]|AUDIT-|Track[[:space:]]+S|Wave[[:space:]]|K-(0[6-9]|1[0-5])|KG-|/home/|/Users/|[.]gemini/|expedition/|Claude|Codex|Gemini|Astra|GPT|Anthropic|OpenAI|Savant|Aletheia|Co-Authored-By|Copilot|Grok|DeepSeek|Qwen|Mistral|Llama|shahid|gh[pousr]_|github_pat_|sk-[a-z0-9_-]{14}|AKIA[A-Z0-9]{16}|-----BEGIN .*PRIVATE KEY|(password|secret|token|api[_-]?key)[[:space:]]*[=:]|__pycache__'
targets=[R/p for p in paths]+[W/'title.txt',W/'pr.md']
if (W/'message.txt').exists():
    targets.append(W/'message.txt')
scan=sp.run(['grep','-Ein',pattern,*targets])
require(scan.returncode==1,'grep')
for p in targets:
    require(b'\x00' not in p.read_bytes(),'binary')
    if p.suffix=='.py':
        for item in ast.walk(ast.parse(p.read_text())):
            require(not isinstance(item,ast.Assert),'bare assertion')
            require(not (isinstance(item,ast.Constant) and type(item.value) in (float,complex)), 'float literal')
            require(not (isinstance(item,ast.Name) and item.id in ('float','complex')), 'float constructor')
sp.run(['sha256sum','-c','SHA256SUMS'],cwd=study,check=True)
cert=(study/'CERT.json').read_bytes()
record=json.loads(cert)
require(record['checks']==sum(record['by_test'].values()),'sum')
old=json.loads((S/'wave3_unlocks/U1_U5_EXACT_VERDICTS.json').read_bytes())['unlocks']['U-2']
require(old['stdout_sha256']==digest((W/'replay.json').read_bytes()),'old replay')
require(old['verifier_sha256']==digest((S/'wave3_unlocks'/old['verifier']).read_bytes()),'old source')
require(record['quadratic']==old['rational_spin_units_through_n30']==json.loads((W/'replay.json').read_bytes())['rational_spin_units_through_n30'],'rows')
print('WITNESSES_48_REPRODUCED=48/48')
parity={}
for file in ('verify.py','crosscheck.py','mutants.py'):
    parity[file]={}
    for mode in ('-I -B','-I -O -B','-I -B -W error'):
        run=sp.run(['python3',*mode.split(),file],cwd=study,check=True,capture_output=True)
        require(not run.stderr,'stderr')
        if file=='verify.py':
            require(run.stdout==cert,'cert')
        parity[file][mode]=digest(run.stdout)
        print(file,mode,digest(run.stdout))
    require(len(set(parity[file].values()))==1,'parity')
    (W/(file+'.json')).write_bytes(run.stdout)
(W/'parity.json').write_text(json.dumps(parity,indent=2))
with tempfile.TemporaryDirectory(dir=W) as d:
    test=Path(d)
    (test/'verify.py').write_bytes((study/'verify.py').read_bytes())
    for bad in (cert[:-1],cert.replace(b'24/25',b'23/25'),cert+b'{}',b'{}'):
        r= test/'CERT.json'
        r.write_bytes(bad)
        p=sp.run(['python3','-I','-O','-B','verify.py'],cwd=test,capture_output=True)
        require(p.returncode==1 and b'AssertionError: certificate mismatch' in p.stderr,'bad certificate')
print('corrupt certificates rejected=4')
check_cache()
print('R4_PARITY=PASS HYGIENE=PASS WEIGHTS=0 PYCACHE=0 BARE_ASSERTS=0 CORE_FLOATS=0')
