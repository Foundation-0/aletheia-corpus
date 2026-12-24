import sys
N=int(sys.argv[1]); S=40
print(S)
for k in range(2,2000):
    lo,hi=0,1
    T=N<<(S*k)
    while hi**k<=T: hi*=2
    while hi-lo>1:
        md=(lo+hi)//2
        if md**k<=T: lo=md
        else: hi=md
    assert lo**k<=T<(lo+1)**k and lo+1<2**63
    print(k,lo,lo+1)
