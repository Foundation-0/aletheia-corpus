import json,subprocess,re
c=json.load(open('certificates.json'))[:122]
out=["import OrderLatticeCombinatorics.Soundness\nnamespace OrderLatticeCombinatorics\nset_option profiler true\nset_option profiler.threshold 60"]
idx={}
line=5
for i,x in enumerate(c):
    out.append(f"theorem t{i} : (check ⟨{x['kind']}, {json.dumps(x['fields'])}⟩).code = 0 := by decide +kernel"); idx[line]=i; line+=1
open('../work/Prof.lean','w').write("\n".join(out)+"\nend OrderLatticeCombinatorics\n")
r=subprocess.run(['lake','env','lean','../work/Prof.lean'],capture_output=True,text=True).stdout
for m in re.finditer(r"Prof.lean:(\d+):\d+: info: type checking took ([\d.]+)(ms|s)|Prof.lean:(\d+).*\n?.*type checking took (\S+)",r):
    pass
cur=None
for l in r.split('\n'):
    m=re.search(r"Prof.lean:(\d+):",l)
    if m: cur=int(m.group(1))
    m=re.search(r"type checking took ([\d.]+)(m?s)",l)
    if m and cur in idx:
        i=idx[cur]; print(i,c[i]['kind'],c[i]['fields'][0],m.group(0))
