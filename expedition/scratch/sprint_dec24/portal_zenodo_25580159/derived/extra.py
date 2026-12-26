def controls():
    # Independent Sturm checks for selected finite eigenvalues.
    for n,k,x in [(8,1,"6.88296"),(10,1,"6.838466267024652"),(10,2,"21.585797165420"),
                  (5000,1,"6.792337852003778"),(5000,2,"20.675647461513")]:
        counts = []
        for sign in (-1,1):
            z = Q(x)+Q(sign,2*10**len(x.split(".")[1]))
            A,D = z.numerator,z.denominator
            u,v,count = 0,1,0
            for j in range(n):
                p,q = P[j:j+2]
                w = (D*(p*p+q*q)-A)*v-(D*q*P[j-1])**2*u
                check(w!=0,"nonzero minor")
                count += (w<0)!=(v<0)
                u,v=v,w
            counts.append(count)
        check(counts==[k-1,k],"Sturm bracket")
        print("Sturm N,level,rounded value,inertias",n,k,x,counts)
    ps = primes_up_to(620000)
    trace = cap = 0
    rounded = {10:2506983422,100:2904332797,1000:3065001816,10000:3150126924,50000:3189313371}
    for i in range(50000):
        cap += ps[i]**2
        trace += (10**20*cap)//(ps[i]*ps[i+1])**2
        if i+1 in (10,100,1000,10000,50000):
            check(abs(trace-rounded[i+1]*10**10)+i+1 < 5*10**9, "partial trace")
    print("All five partial Green traces pass through N=50000")
    # Gram monotonicity in the minimum need not imply matrix order.
    # Even diagonal positive amplification can lower a fixed-vector energy.
    G = gram(2)
    check(dot([1,3],mv(G,[1,3]))>dot([2,3],mv(G,[2,3])),"congruence null")
    check(positive([[v-C*(i==j) for j,v in enumerate(row)] for i,row in enumerate(G)]),"floor")
    # The coordinate map clX=0 cannot lift R=I. Testing rationals is unnecessary
    # since the composite has exactly the zero matrix for any symbolic scalar.
    check(mm([[0]],[[1]])!=eye(1),"image of zero")
    H = [[0,0,0],[0,Q(1,2),0],[0,0,1]]
    check(mv(H,[0,0,1])==[0,0,1] and mv(H,[0,1,0])==[0,Q(1,2),0],"missed level")
    check(Q(3,100)*16**2-Q(47,100)*16-Q(1,2*(16**4-1))>Q(15,100),"conditional bias at cutoff")
    print("Controls: matrix order can fail, zero cycle map misses identity, single probe misses level 1/2.")
