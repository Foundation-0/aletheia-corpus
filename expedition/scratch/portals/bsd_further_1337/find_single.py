import subprocess, pathlib, re
b=pathlib.Path(__file__).parent; repo=b/'repo'
files=subprocess.run(['lean','--run','checks/Closure.lean','.','--list'],cwd=repo,capture_output=True,text=True,check=True).stdout.splitlines()
excluded=set((b/'excluded_files.txt').read_text().splitlines())|set((b/'shared_costs_files.txt').read_text().splitlines())
items=[]
for f in files:
 if f in excluded: continue
 s=(repo/f).read_text(); n=len(s.splitlines())
 if n<180 or n>1000: continue
 decl=re.findall(r'(?m)^\s*(?:(?:private|public|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|structure|class|instance|abbrev)\s+([\w.]+)',s)
 public=[name for kind,name in decl if kind in ('theorem','lemma')]
 if 1<=len(public)<=4 and 'meta import' not in s: items.append((n,len(public),f,','.join(public)))
for x in sorted(items,reverse=True)[:50]:print(*x)
