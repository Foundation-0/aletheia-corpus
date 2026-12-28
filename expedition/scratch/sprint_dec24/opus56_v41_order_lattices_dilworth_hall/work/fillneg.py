import subprocess,re
p='NegativeControls.lean'
s=open(p).read()
out=subprocess.run(['lake','env','lean',p],capture_output=True,text=True).stdout
msgs=re.findall(r"does not match generated message:\n\n-\n((?:\+ .*\n?)+)",out)
parts=s.split("#guard_msgs in")
if len(msgs)!=len(parts)-2: raise SystemExit((len(msgs),len(parts)))
new=parts[0]
for i,q in enumerate(parts[1:]):
    if i<len(msgs):
        body="\n".join(l[2:] for l in msgs[i].rstrip("\n").split("\n"))
        new+="/--\n"+body+"\n-/\n"
    new+="#guard_msgs in"+q
open(p,'w').write(new)
a=open('AxiomAudit.lean').read()
a=a.replace("""  let mut all : Array (Name × ConstantInfo) := #[]
  for (n, c) in env.constants.map₁.toList do
    if inLibrary n then all := all.push (n, c)
  all := all.qsort""","""  let all := env.constants.fold (init := (#[] : Array (Name × ConstantInfo))) fun acc n c =>
    if inLibrary n then acc.push (n, c) else acc
  let all := all.qsort""")
open('AxiomAudit.lean','w').write(a)
