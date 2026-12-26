import re,sys
from fractions import Fraction as Q
from math import lcm,gcd
from itertools import permutations
ns={};exec(open('work2/cert7.txt').read(),ns)
sys.path.insert(0,'.');import verify_erdos23 as V
code=lambda t:t[0]+3*t[1]+9*t[2]
def full(tri): n=len(tri);return [[tri[max(i,j)][min(i,j)] for j in range(n)] for i in range(n)]
def gram(P):
    """c*P = sum d_k l_k l_k^T with integer l_k, d_k>0"""
    n=len(P);a=[[Q(x) for x in r] for r in P];L=[];D=[]
    for k in range(n):
        p=a[k][k]
        if p==0: continue
        row=a[k][:];l=lcm(*[x.denominator for x in row]);v=[int(x*l) for x in row];g=gcd(*v);v=[x//g for x in v]
        L.append(v);D.append(p*Q(g,l)**2/p/p)
        a=[[a[i][j]-row[i]*row[j]/p for j in range(n)] for i in range(n)]
    c=lcm(*[d.denominator for d in D]);D=[int(d*c) for d in D]
    return c,D,L
f=lambda m:'[' + ',\n  '.join('['+', '.join(map(str,r))+']' for r in m)+']'
out=[];names=[]
for t,tri in ns['BLOCKS49']:
    nm='One' if t=='one' else 'T%d%d%d'%t;names.append((nm,t));P=full(tri);c,D,L=gram(P);n=len(P)
    print(nm,n,len(str(c)),max(len(str(x)) for r in L for x in r),file=sys.stderr)
    out.append(f"def P{nm} : List (List Int) := {f(P)}\ndef D{nm} : List Int := {D}\ndef L{nm} : List (List Int) := {f(L)}\n"
    f"theorem gram{nm} : gramCheck {n} {len(D)} {c} P{nm} D{nm} L{nm} = true := by decide +kernel\n"
    f"/-- The block `P{nm}` is positive semidefinite. -/\ntheorem psd{nm} (v : Nat → Int) : 0 ≤ quad {n} P{nm} v := psd_of_check _ _ _ _ _ _ gram{nm} v\n")
# index tables
arms=[];idx=[]
ts=sorted({b[0] for b in ns['BLOCKS49'] if b[0]!='one'}|{c[0] for c in ns['CUTS49']})
for t in ts:
    pid=V.patterns(t,True);tab=[99]*27
    for p,i in pid.items(): tab[code(p)]=i
    cl=[(s,l) for a,s,l in ns['CUTS49'] if a==t]
    cs='['+', '.join('(%d, [%s])'%(l,', '.join(s)) for s,l in cl)+']'
    P='P'+dict((b,a) for a,b in names)[t] if t in [b for a,b in names] else '[]'
    idx.append(f"  | {code(t)} => some ⟨{tab}, {cs}, {P}⟩")
one=[99]*27
for i,k in enumerate(ns['ONE49']): one[code(k)]=i
st=V.structures(True)
sq=[V.square(g,5) for g in st]
tight={V.canon(tuple(V.c7_colour(w[i]-w[j]) for i,j in V.PAIRS),5) for w in __import__('itertools').product(range(7),repeat=5)}
chunks=[sq[i:i+16] for i in range(0,len(sq),16)]
cert="structure Root where\n  idx : List Nat\n  cuts : List (Int × List Int)\n  mat : List (List Int)\n\ndef root : Nat → Option Root\n"+'\n'.join(idx)+"\n  | _ => none\n"
cert+=f"def oneIdx : List Nat := {one}\ndef perms : List (List Nat) := [{', '.join(str(list(p)) for p in permutations(range(5)))}]\n"
cert+=open('work2/phi.lean').read()
for i,ch in enumerate(chunks):
    cert+=f"def colourings{i} : List (List (List Nat)) := [\n  "+',\n  '.join(str(a) for a in ch)+"]\n"
    cert+=f"theorem row{i} : (colourings{i}.all fun g => decide (phi g ≤ 0)) = true := by decide +kernel\n"
n=len(chunks)
cert+="/-- All 127 admissible colourings, up to relabelling. -/\ndef colourings : List (List (List Nat)) :=\n  "+' ++ '.join(f'colourings{i}' for i in range(n))+"\n"
cert+="theorem colourings_length : colourings.length = 127 := by decide +kernel\n"
cert+="/-- The combined certificate row is nonpositive on every listed colouring. -/\ntheorem combined_row_nonpos : ∀ g ∈ colourings, phi g ≤ 0 := by\n  intro g hg\n  simp only [colourings, List.mem_append] at hg\n  have key : ∀ l : List (List (List Nat)), (l.all fun g => decide (phi g ≤ 0)) = true → g ∈ l → phi g ≤ 0 :=\n    fun l h hm => of_decide_eq_true (List.all_eq_true.mp h g hm)\n  rcases hg with "+'('*(n-2)+'h | h'+''.join(') | h' for _ in range(n-2))+"\n"+'\n'.join(f'  · exact key _ row{i} h' for i in range(n))+"\n"
src=open('work2/base.lean').read().replace('--@BLOCKS','\n'.join(out)).replace('--@CERT',cert)
src=src.replace('--@POLY',open('work2/poly.lean').read())
src+='\n'.join('#print axioms Erdos23.'+x for x in re.findall(r'^theorem (\w+)',src,re.M) if not re.match(r'gram|row|sum_',x))+'\n'
open('Erdos23Bounds.lean','w').write(src)
