import sys
# usage: ed.py file <<< blocks separated: <<<OLD ... === ... >>>
p=sys.argv[1]; s=open(p).read(); d=sys.stdin.read()
for b in d.split("<<<<\n")[1:]:
    b=b.split(">>>>")[0]
    o,n=b.split("====\n")
    o=o.rstrip("\n"); n=n.rstrip("\n")
    c=s.count(o)
    if c!=1: print("COUNT",c,repr(o[:80]))
    s=s.replace(o,n,1)
open(p,'w').write(s)
