import re
s=open('backup.lean').read()
for x,y in [('def skip ','def search '),('def Cut ','theorem below '),('theorem noCut ','theorem kept '),('        cases e : skip','          obtain ⟨ys,cy,ly,sub,edges⟩')]:
 s=s[:s.index(x)]+s[s.index(y):]
i=s.index('          obtain ⟨ys,cy,ly,sub,edges⟩');j=s.index('\ndef nonedge')
s=s[:i]+re.sub('^  ','',s[i:j],flags=re.M)+s[j:]
for a,b in [(' {cut : Nat} (limit : Cut g cut)',''),(' (l : Cut g cut)',''),(' (cut : Nat)',''),('if skip cut (d+1) (x :: xs) then true else',''),('  if skip cut (d+1) (x :: vertices x) then true else\n',''),('cut d n','d n'),('g near cut','g near'),('sound l _','sound _'),(' (noCut _)',''),('=> \n','=>\n'),('def search ','''-- The pool is ordered. Common neighbours can occur on either side of the root.
def search '''),('theorem sound ','''-- Split a putative clique according to whether it contains the first candidate.
theorem sound '''),('def adj ','''-- Bit x*n+y represents the ordered pair (x,y).
def adj ''')]:
 s=s.replace(a,b)
s=re.sub(r'(: row [abc] (?:true|false)) 0 ',r'\1 ',s)
open('deliverable/lean/Bounds.lean','w').write(s)
