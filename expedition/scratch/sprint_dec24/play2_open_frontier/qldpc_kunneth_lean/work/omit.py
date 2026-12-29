import re,sys
# usage: omit.py File 'name:[Inst a] [Inst b]' ...
p=sys.argv[1]; s=open(p).read()
for a in sys.argv[2:]:
    n,o=a.split(":",1)
    m=re.search(r"^(@\[[^\n]*\]\s*)?(theorem|def|instance) "+re.escape(n)+r"(?=[\s:{(\[])",s,re.M)
    if not m: print("missing",n); continue
    i=m.start()
    # step above a doc comment
    pre=s[:i]
    if pre.rstrip().endswith("-/"):
        i=pre.rindex("/--")
    s=s[:i]+"omit "+o+" in\n"+s[i:]
open(p,"w").write(s)
