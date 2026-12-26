"""Independent min-copy interval audit using the next dyadic boundary after lo."""
def minimum(m,M,limit):
    for r in range(3,limit+1):
        # When lo ranges from rm to r(m+1), the next power can change at most once.
        # Between jumps the best choice is the smallest d, with hi minimal.
        t = r*m
        power = 1 << (t-1).bit_length()
        for d in (0,power-t+1):
            if d<=r:
                lo,hi = t+d,r*M+d
                if lo&(lo-1) and lo.bit_length()==hi.bit_length():
                    return r
    return None

def brute(m,M,limit):
    # Mark exactly which offsets each power excludes.
    for r in range(3,limit+1):
        possible=(1 << (r+1))-1
        P=4
        while P<=r*(M+1) and possible:
            a=max(P-r*M,0)
            b=min(P-r*m,r)
            if a<=b:
                possible &= ~(((1<<(b-a+1))-1)<<a)
            P*=2
        if possible:
            return r
    return None

total=0
for m in range(1,97):
    for M in range(m,2*m+2):
        a=minimum(m,M,2*m+3)
        b=brute(m,M,2*m+3)
        if a!=b or (a is None)!=(M>2*m):
            raise ArithmeticError((m,M,a,b))
        total+=1
print("direct and dyadic minima",total)
for m in range(1,2049):
    r=minimum(m,2*m,2*m+3)
    if not r or ((m+1)&m==0 and r!=2*m+3):
        raise ArithmeticError((m,r))
print("extreme windows through 2048, including m=1")

