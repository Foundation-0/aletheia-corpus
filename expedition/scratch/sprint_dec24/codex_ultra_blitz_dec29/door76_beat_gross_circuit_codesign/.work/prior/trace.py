from invariant import *
def trace3(h):
 d=[sum(1<<j for j in r) for r in h]
 a=[[(x & y).bit_count() for y in d] for x in d]
 return sum(b[i]*b[j]*a[i][j] for b in a for i,c in enumerate(b) if c for j,w in enumerate(b) if w)
def rank(h):
 S={}
 for w in h:
    t=sum(1<<q for q in w)
    while t:
        j=t.bit_length()-1
        if not j in S:S[j]=t;break
        t^=S[j]
 return len(S)
if __name__=='__main__':
 for label,t in allcodes():
    x,z=rows(t),rows(dual(t))
    print(label,rank(x),rank(z),trace3(x),trace3(z),trace3(x+z))
