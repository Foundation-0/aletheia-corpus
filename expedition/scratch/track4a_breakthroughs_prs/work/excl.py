def primes(n):
    s=[1]*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=[0]*len(s[i*i::i])
    return [i for i in range(5,n+1) if s[i]]
def hits(p, fam):
    # returns True if p divides some term n>=1 of the family; scan one full period of state mod p
    if fam=='2^m-1': return True
    if fam=='2^m+1':
        o=1; x=2%p
        while x!=1: x=x*2%p; o+=1
        return o%2==0
    if fam=='fam6_1':  # 2^{2n+1}+1
        return any((pow(2,2*n+1,p)+1)%p==0 for n in range(1,p+2))
    if fam=='fam6_2':  # Phi6(2^{2n+1})
        return any((pow(2,4*n+2,p)-pow(2,2*n+1,p)+1)%p==0 for n in range(1,p+2))
    # Pell P and half-companion H mod p: P0=0,P1=1,P_{k}=2P_{k-1}+P_{k-2}; H0=1,H1=1 same recurrence
    P=[0,1]; H=[1,1]
    for k in range(2, 4*p*p+8):
        P.append((2*P[-1]+P[-2])%p); H.append((2*H[-1]+H[-2])%p)
    if fam=='A':
        return any((P[n] if n%2 else H[n])%p==0 for n in range(1,2*p*p+4))
    if fam=='B':
        inv3=pow(3,-1,p)
        return any((3*H[2*n]-1)%p==0 for n in range(1,2*p*p+1))
PR=primes(200)
for fam in ('2^m-1','2^m+1','fam6_1','fam6_2','A','B'):
    ex=[p for p in PR if not hits(p,fam)]
    print(fam,'excluded<200:',ex[:30], 'count', len(ex), 'of', len(PR))
both=[p for p in PR if not hits(p,'A') and not hits(p,'B')]
print('faithful ord8 (A or B) excluded:', both)
both6=[p for p in PR if not hits(p,'fam6_1') and not hits(p,'fam6_2')]
print('faithful ord6 excluded:', both6)
print('B hits only p=1 mod 4:', all(p%4==1 for p in PR if hits(p,'B')), 'B hits all p=1 mod 4?', [p for p in PR if p%4==1 and not hits(p,'B')])
