import itertools,sys
for D in range(2,13):
    eps=lambda t:(2*t<D-1)-(2*t>D-1)
    bad=0
    for xl,xr,zl,zr in itertools.product(range(D),repeat=4):
        if xl==zl or xr==zr or xl==xr or zl==zr or (xl<zl)!=(xr<zr): continue
        if (eps(xl)+eps(zr))*(eps(xr)+eps(zl))<0: bad+=1
    v=0
    for m in range(1,D):
        for n in (D-m,D-m-1):
            if n<1 or (n==D-m-1 and D%2==0) : continue
            for f in itertools.combinations(range(D),m):
                rest=[t for t in range(D) if t not in f]
                for g in itertools.combinations(rest,n):
                    if sum(map(eps,f))*sum(map(eps,g))>0: v+=1
    print(D,'square violations',bad,'vertex violations',v,flush=True)
