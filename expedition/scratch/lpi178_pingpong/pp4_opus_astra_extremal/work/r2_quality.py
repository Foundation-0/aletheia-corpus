from pathlib import Path
import ast
import os
import subprocess
import sys
D=Path(__file__).resolve().parent
module="EvenRowBipartiteRamsey"
src=(D.joinpath((module+'.lean'))).read_text()
def check(ok,why):
    if not ok: raise ValueError(why)
stack=[]
theorems=[]
for line in src.splitlines():
    if line.startswith("namespace "):
        stack.append(line.split()[1])
    if line.startswith("end "):
        check(stack.pop()==line.split()[1],line)
    if line.startswith("theorem "):
        theorems.append('.'.join(stack+[line.split()[1]]))
check(not stack and len(theorems)==len(set(theorems)),'namespaces')
program='import '+module+'\n'+''.join('#print axioms '+name+'\n' for name in theorems)
res=subprocess.run(['lean','-DwarningAsError=true','--stdin'],cwd=D,env=dict(os.environ,LEAN_PATH='.'),
                   input=program,capture_output=True,text=True,check=True)
(D.joinpath('r2_axioms.log')).write_text(res.stdout)
lines=res.stdout.splitlines()
check(len(lines)==len(theorems),res.stdout)
for line,name in zip(lines,theorems):
    check(line.startswith("'"+name+"'"),line)
    if 'does not depend on any axioms' in line: continue
    check('depends on axioms: [' in line and line.endswith(']') and
          set(line.split('[')[-1][:-1].split(', '))<={'propext','Quot.sound','Classical.choice'},line)
print(len(lines),'theorems audited')
for script in list(D.glob('r2_*.py'))+[D.joinpath('verify_even_row_bipartite_ramsey.py')]:
    for node in ast.walk(ast.parse(script.read_text())):
        check(not isinstance(node,(ast.Assert,ast.Div)) and
              not(isinstance(node,ast.Constant) and isinstance(node.value,float)),script)
print('No bare assertions, float literals or true division in Round 2 scripts')
logs=[]
for flags in [[],['-O'],['-W','error']]:
    p=subprocess.run([sys.executable,'-I','-B',*flags,'verify_even_row_bipartite_ramsey.py'],
                     cwd=D,check=True,capture_output=True,text=True)
    logs.append(p.stdout)
check(len(set(logs))==1,logs)
print('All 3 verifier runs byte-identical')
(D.joinpath('r2_verify.log')).write_text(''.join(logs))
print(logs[0],end='')
