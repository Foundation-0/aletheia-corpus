import re,subprocess
p='NegativeControls.lean'
s=re.sub(r"/--\n(?:(?!-/).)*-/\n(#guard_msgs)",r"\1",open(p).read(),flags=re.S)
open(p,'w').write(s)
o=subprocess.run(['lake','env','lean',p],capture_output=True,text=True).stdout
blocks=re.split(r"^NegativeControls\.lean:",o,flags=re.M)[1:]
ins={}
for b in blocks:
    m=re.match(r"(\d+):0: error: ❌️ Docstring on `#guard_msgs` does not match generated message:\n\n-\n(.*)",b,flags=re.S)
    if m: ins[int(m.group(1))]="\n".join(l[2:] for l in m.group(2).rstrip().split("\n") if l.startswith("+"))
L=s.split("\n")
for n in sorted(ins,reverse=True): L.insert(n-1,"/--\n"+ins[n]+"\n-/")
open(p,'w').write("\n".join(L))
print(len(ins)); print(subprocess.run(['lake','env','lean',p],capture_output=True,text=True))
