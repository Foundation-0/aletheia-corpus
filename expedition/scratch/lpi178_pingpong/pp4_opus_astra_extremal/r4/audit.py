from pathlib import Path
from collections import Counter
from hashlib import sha256
import sys, re, os, subprocess, ast, json
def require(test, label):
    if not test: raise RuntimeError(str(label))
name = "EvenRowBipartiteRamsey"
source = Path(name + ".lean")
data = source.read_text()
require(re.findall('^import .*', data, re.M) == ['import Init'], 'imports')
require(not re.search(r'\b(?:sorry|sorryAx|axiom|admit|partial|unsafe|implemented_by|extern|native_decide|ofReduceBool|run_tac|run_cmd|opaque|noncomputable|trustCompiler|exact\?|admitAx)\b', data), 'forbidden')
stack = []
decls = []
for line in data.splitlines():
    if line.startswith("namespace "): stack.extend(line.split()[1].split('.'))
    if line.startswith("end "):
        segs = line.split()[1].split('.')
        require(stack[-len(segs):] == segs, line)
        del stack[-len(segs):]
    m = re.match(r'^(?:theorem|lemma)\s+(\S+)', line)
    if m: decls.append('.'.join([*stack, m.group(1)]))
require(not stack and len(set(decls)) == len(decls) and len(decls) >= 53, decls)
require(len(re.findall(r'\btheorem\b',data)) == len(decls),'theorem tokens')
heads = re.findall(r'^#print axioms (\S+)',data,re.M)
require(set(heads)<=set(decls),'headline')
Path('Audit.lean').write_text('import '+name+'\n' + ''.join('#print axioms '+d+'\n' for d in decls))
p=subprocess.run(['lean','-DwarningAsError=true','Audit.lean'],env={**os.environ,'LEAN_PATH':os.getcwd()},capture_output=True)
Path('axioms.log').write_bytes(p.stdout+p.stderr)
require(p.returncode==0 and not p.stderr,p.stderr)
lines=p.stdout.decode().splitlines()
require(len(lines)==len(decls),lines[-5:])
sets=Counter()
for d, l in zip(decls,lines):
    a=re.fullmatch("'"+re.escape(d)+"' depends on axioms: "+r"\[(.*?)\]",l)
    if a:
        ax=tuple(a.group(1).split(', '))
    else:
        require(l=="'"+d+"' does not depend on any axioms",l)
        ax=()
    require(set(ax)<={'propext','Classical.choice','Quot.sound'},(d,ax))
    sets[ax]+=1
print(len(decls),'theorems',sets)
Path('names.json').write_text(json.dumps([decls,heads],indent=2))
verifier=Path(os.environ["V"])
nodes=list(ast.walk(ast.parse(verifier.read_text())))
counters={'float_nodes':sum(isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)) for x in nodes),
          'assert_nodes':sum(isinstance(x,ast.Assert) for x in nodes),
          'true_divisions':sum(isinstance(x,ast.Div) for x in nodes),
          'float_calls':sum(isinstance(x,ast.Name) and x.id=='float' for x in nodes)}
print('AST', counters)
require(not any(counters.values()),counters)
modes=['-I -B','-I -O -B','-I -B -W error']
runs=[]
for i,mode in enumerate(modes):
    p = subprocess.run([sys.executable,*mode.split(),str(verifier)],capture_output=True)
    require(p.returncode==0 and not p.stderr,(mode,p.stderr))
    runs.append(p.stdout)
    Path(f'verify-{i}.stdout').write_bytes(p.stdout)
    print(mode,'rc=0',len(p.stdout),sha256(p.stdout).hexdigest())
require(len(set(runs))==1,'modes')
print(runs[0].decode(),end='')
Path('verifier.json').write_text(json.dumps({'engine':'exact integer arithmetic',**counters,'runs':['python3 '+f for f in modes],'stdout_byte_identical':True,'stdout':runs[0].decode(),'stdout_sha256':sha256(runs[0]).hexdigest()},indent=2))
