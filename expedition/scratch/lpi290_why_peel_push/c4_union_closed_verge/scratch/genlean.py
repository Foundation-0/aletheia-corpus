import sys; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
def gen(texts):
    out=''
    for tx in texts:
        L0=parse(tx); n=max(L0).bit_length(); r=solve_lp(L0,n); O=r['oracle']; C=O.C
        L=mem(O.spanL); t=O.certificate(r['w'],r['v']); 
        D=lcm(*[a.denominator for a in r['w']+[r['v']]]); w=[int(a*D) for a in r['w']]; c=int(r['v']*D)
        def go(t,I):
            K=I|O.spanL|1
            if t[0]==0:
                fl=[]
                for A,B,q in t[1]:
                    g=next(g for g in mem(K) if A|g==B); assert g; fl.append((A,g,q))
                return '.leaf ['+','.join('(%d,%d,%d)'%f for f in fl)+']'
            _,a,t1,t2=t; J=C.span(I|C.orw(K,a)); new=mem(J&~I&~(1<<a)); js=[next(g for g in mem(K) if a|g==b) for b in new]
            return '.split %d [%s]\n (%s)\n (%s)'%(a,','.join(map(str,js)),go(t1,J),go(t2,I))
        nm='_'.join(tx.split(','))
        # the generators suffice as hypothesis: the rest of the span is derived in `gens`
        out+='def t_%s : T := %s\n'%(nm,go(t,1<<(1<<n)-1))
        gs=' '.join('g%d'%i for i in range(len(L0)))
        out+='/-- %s: some point of 1..%d lies in at least %s of the members. -/\n'%(show(L0),n,r['v'])
        out+='theorem bound_%s (F : Nat → Nat → Bool) (h : Family %s (2^%d) F) (K : Nat) :\n'%(nm,L0,n)
        out+='    ∃ i, i < %d ∧ %d * size (2^%d) K F ≤ %d * freq (2^%d) K i F :=\n'%(n,r['v'].numerator,n,r['v'].denominator,n)
        ex=[g for g in L if g not in L0]
        out+='  main (L := %s) (w := %s) (c := %d) (n := %d) (p := %d) (q := %d) t_%s (by decide +kernel) F\n'%(L,w,c,n,r['v'].numerator,r['v'].denominator,nm)
        out+='    (span_family h (by decide +kernel)) K\n\n'
    return out
open(sys.argv[1],'w').write(open('scratch/head.lean').read()+open('scratch/span.lean').read()+gen(sys.argv[2:])+'end Cluster4\n'+''.join('#print axioms Cluster4.bound_%s\n'%t.replace(',','_') for t in sys.argv[2:]))
