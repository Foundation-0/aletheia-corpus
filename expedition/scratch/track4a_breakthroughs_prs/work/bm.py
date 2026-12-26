from fractions import Fraction as Fr
def bm(seq):
    s=[Fr(x) for x in seq]; C=[Fr(1)]; B=[Fr(1)]; L=0; m=1; b=Fr(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L+1))
        if d==0: m+=1; continue
        T=C[:]; coef=d/b
        C=C+[Fr(0)]*(len(B)+m-len(C))
        for i in range(len(B)): C[i+m]-=coef*B[i]
        if 2*L<=n: L=n+1-L; B=T; b=d; m=1
        else: m+=1
    return L, C[:L+1]
t=[12,150,888,10380,60528,705624,4112736,47941680,279424704,3257213280,18984430464,221298739392,1289823575808,15035285431680]
print('full', bm(t))
print('even', bm(t[1::2]))
print('odd', bm(t[0::2]))
c=[]
for x in t:
    while x%2==0: x//=2
    while x%3==0: x//=3
    c.append(x)
print('cop6', c)
print('bm cop6 even', bm(c[1::2])); print('bm cop6 odd', bm(c[0::2]))
