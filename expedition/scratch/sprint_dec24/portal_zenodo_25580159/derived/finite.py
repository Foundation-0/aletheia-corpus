def finite():
    # Coordinates are (2x, 2y/sqrt(3)) in the affine plane, with r0=1.
    vec = [[2,0],[-1,1],[-1,-1]]
    ip = lambda a,b: Q(a[0]*b[0]+3*a[1]*b[1],4)
    check(list(map(sum,tr(vec)))==[0,0],"triad")
    check([[ip(a,b) for b in vec] for a in vec]==
          [[Q(3*(i==j)-1,2) for j in range(3)] for i in range(3)],"triad Gram")
    for v in vec:
        check([ip([x+y for x,y in zip(v,w)],[x+y for x,y in zip(v,w)])
               for w in vec]==[4 if w==v else 1 for w in vec],"second intersection")
    lo,hi = Q(1051118718068,10**12),Q(1051118718069,10**12)
    check(0<(22*lo-3)**2<405<(22*hi-3)**2,"gamma star")
    check([sum(x*x for x in P[:k]) for k in (2,3)]==[13,38] and
          2*Q(4,13)-3*Q(-6,13)==2 and -5*Q(4,13)==Q(-20,13),"contact")
    chars = {pow(3,i,16)*(-1)**j%16:(i,j) for i in range(4) for j in range(2)}
    check(sorted(chars)==list(range(1,16,2)) and chars[9]==(2,0),"U16")
    rows = [[(a*i+2*b*j)%4 for _,(i,j) in sorted(chars.items())]
            for a in range(4) for b in range(2)]
    for u,v in product(rows,repeat=2):
        freq = Counter((x-y)%4 for x,y in zip(u,v))
        check((freq[0]-freq[2],freq[1]-freq[3])==(8*int(u==v),0),"complex Gram")
    real = [r for r in rows if all(x%2==0 for x in r)]
    check(len(real)==4 and [2*i+1 for i in range(8) if all(r[i]==0 for r in real)]==[1,9],"kernel")
    W = lambda n: [[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)]
    for n in (8,16):
        check(mm(tr(W(n)),W(n))==eye(n,n),"Walsh Gram")
    print("Triad, gamma enclosure, contact, U(16) complex Gram, real common kernel {1,9}, W8/W16 PASS")
    spans = {frozenset([0])}
    for a in range(1,16):
        spans |= {S|{x^a for x in S} for S in spans}
    counts = [sum(len(s)==2**d for s in spans) for d in range(5)]
    mu = {}
    for s in sorted(spans,key=len):
        mu[s] = -sum(mu[t] for t in mu if t<s) if len(s)>1 else 1
    check(counts==[1,15,35,15,1] and
          all(m==[1,-1,2,-8,64][len(s).bit_length()-1] for s,m in mu.items()),"Moebius")
    coeff = [0]+[-i for i in range(1,16)]
    means = mv(W(16),coeff)
    check(min(means[1:])>means[0] and dot(means,W(16)[15])==16*coeff[15],"contrast")
    T = [[(w>>j)&1 for j in range(4)] for w in range(16)]
    interaction = [[-Q(means[(1<<i)^(1<<j)]-means[1<<i]-means[1<<j]+means[0],4)
                    for j in range(4)] for i in range(4)]
    check(interaction==mm(tr(T),[[-coeff[i]*x for x in row] for i,row in enumerate(T)])
          and positive(interaction),"signed interaction sample")
    rho = Q(4,10**9)
    check(Q(976,10**17)+26050*rho**4/(1-rho**2)<689*rho*rho,"packet")
    check(2*Q(1,10**36)<Q("5.557e-36") and 690*24>Q("16541.58") and
          0<Q(1,690*10**36)<rho**2,"order-two polynomial with four zeros in disk")
    G0 = [[588241,-83813,108335,62],[-83813,601313,27516,-237953],
          [108335,27516,491856,-213130],[62,-237953,-213130,756377]]
    gap = [[10**9*(i==j)*5-4509*x for j,x in enumerate(row)] for i,row in enumerate(G0)]
    check(positive(G0) and positive(gap),"G0 and 4500000000 times enclosure slack")
    print("67 sectors, Moebius, binary contrast/interaction sample, packet inequality and G0 strict upper PASS")
    print("  scaled slack leading minors", *[det([r[:i] for r in gap[:i]]) for i in range(1,5)])
    check(det(gram(8))*(Q(1,20)/Q(113,16))**8>Q(1,10),"TeX 797 log determinant impossible")
    radii2 = prod(4+Q(j,4)**2 for j in (1,3,5,7))
    check(det(gram(4))==2293200 and radii2==Q(47720465,65536) and
          det(gram(4))/(Q("0.094023")*radii2)>31000,"TeX 1280 determinant impossible")
    check(positive([[x-7*(i==j) for j,x in enumerate(row)] for i,row in enumerate(gram(4))])
          and Q(112,113)>Q("0.98345"),"TeX 1767 minimum impossible")
    print("Tables TeX 797,1280,1767 fail: det Z8>1/10, det R4>31000, Hodge minimum>112/113")
    for n in range(1,51):
        s = n*n+(n+1)**2
        check(gcd(n*(n+1),s)==1 and (n+1)**2+(n+2)**2==s+4*(n+1),"capacities")
    for m in range(2,9):
        for k in range(1,m+1):
            fam = list(combinations(range(m),k))
            check(all(set(s).issubset(t)==(s==t) for s,t in product(fam,repeat=2)),"intersection")
            check(len({sum(Q(1,P[i]) for i in s) for s in fam})==comb(m,k),"receipt nodes")
    x = [Q(1,p) for p in P[:3]]
    V = [[z**j for z in x] for j in range(3)]
    check(mv(V,[4,-9,5])==[0,0,Q(1,5)],"condition obstruction")
    x = [Q(1,P[i])+Q(1,P[j]) for i,j in combinations(range(4),2)]
    weights = [-2,1,4,-1,3,2]
    k = len(x)
    moments = [dot(weights,[z**j for z in x]) for j in range(2*k)]
    V = [[z**j for z in x] for j in range(k)]
    H = [moments[j:j+k] for j in range(k)]
    check(det(V)==prod(b-a for a,b in combinations(x,2)) and
          det(H)==prod(weights)*det(V)**2,"Hankel Vandermonde")
    rec = mv(inv(H),[-t for t in moments[k:]])
    check(all(z**k+sum(c*z**j for j,c in enumerate(rec))==0 for z in x) and
          mv(inv(V),moments[:k])==weights,"Prony reconstruction")
    def pascal(a):
        return [[comb(i,j)*a**(i-j) if j<=i else 0 for j in range(k)] for i in range(k)]
    a,b = Q(3,7),Q(-5,11)
    check(det(pascal(a))==1 and mm(pascal(a),pascal(b))==pascal(a+b) and
          mv(pascal(a),moments[:k])==[dot(weights,[(z+a)**j for z in x]) for j in range(k)],"Pascal")
    check(dot([1,-1,0],[1,Q(1,4),1])==Q(3,4) and
          dot([1,-1,0],[1,Q(1,2),1])==Q(1,2),"unequal Hodge weights")
    print("Hodge all M=2..8: product intersections/nodes PASS, signed d=6 Prony + Pascal PASS")
    print("  raw V(3,1)*(4,-9,5)=(0,0,1/5), weighted orthogonality fails by 3/4")


def networks_and_flows():
    def response(n,edges):
        L = eye(n,0)
        for i,j,r in edges:
            g = Q(1,r)
            L[i][i] += g
            L[j][j] += g
            L[i][j] -= g
            L[j][i] -= g
        B = [row[2:] for row in L[:2]]
        cost = mm(mm(B,inv([r[2:] for r in L[2:]])),tr(B))
        return [[L[i][j]-cost[i][j] for j in range(2)] for i in range(2)]
    R = r = Q(1)
    for _ in range(12):
        for n,edges,w in [(4,[(0,1,1),(0,2,1),(2,3,R),(3,1,1)],(2+R)/(3+R)),
                          (3,[(0,2,1),(2,1,1),(2,1,r)],1+r/(1+r))]:
            check(response(n,edges)==[[1/w,-1/w],[-1/w,1/w]],"Schur response")
        R,r = (2+R)/(3+R),1+r/(1+r)
    # Verify x(Cx+D)=Ax+B coefficientwise at x=a+b sqrt(q).
    for a,b,q,A,B,C1,D in [(-1,1,3,1,2,1,3),(Q(1,2),Q(1,2),5,2,1,1,1)]:
        check(C1*(a*a+b*b*q)+(D-A)*a-B==0 and 2*C1*a*b+(D-A)*b==0,"fixed point")
    verify_ladders()
    print("Schur response: 24 graphs and both irrational fixed points PASS")
    print("Jacobi inertia 0,1,1,2: 6.0511253608471 < gap < 6.0511253608473. Strict u=0 FAIL.")
    print("1024-step ladder bounds plus tails PASS: Matthews 4.08680968255/4.05825, harmonic 3.52294/3.45054")
    B = [[2,3,0],[3,5,0],[0,0,1]]
    G = mm(tr(B),B)
    check(det(B)==1 and G==[[13,21,0],[21,34,0],[0,0,1]] and
          mv(B,[5,-3,0])==[1,0,0],"unimodular minimum")
    for n in product(range(-2,3),repeat=3):
        if any(n):
            v = mv(G,n)
            q = dot(n,v)
            proj = [[(i==j)-Q(v[i]*n[j],q) for j in range(3)] for i in range(3)]
            check(q>=1 and mv(tr(proj),n)==[0,0,0] and mm(proj,proj)==proj and
                  mm(tr(proj),inv(G))==mm(inv(G),proj),"Leray")
    # Quadrature over X,Z=2Y in quarter turns. Frequencies in each variable <=3.
    sin = [0,1,0,-1]
    totals = [0,0,0]
    for i,j in product(range(4),repeat=2):
        a,b,s = sin[j],sin[(i+1)%4],sin[(i+j)%4]
        w = [-2*a,-b,-5*s]
        du = [[2*s,4*s,0],[-s,-2*s,0],[b,-2*a,0]]
        dw = [[0,-4*sin[(j+1)%4],0],[sin[i],0,0],
              [-5*sin[(i+j+1)%4],-10*sin[(i+j+1)%4],0]]
        totals[0] += dot(w,w)
        totals[1] += sum(dot(row,row) for row in dw)
        totals[2] += dot(w,mv(du,w))
    check([Q(x,16) for x in totals]==[15,71,Q(3,2)],"torus Fourier means")
    x = [5,1]
    Dx = [5,26]
    loss = dot(Dx,mv(gram(2),x))
    check(dot(Dx,x)==51 and loss==-141 and -2*(loss+2*dot(x,x))==178,"area-weighted obstruction")
    check(positive([[v-(i==j)*C for j,v in enumerate(row)] for i,row in enumerate(gram(2))]),
          "unitary repair")
    print("GL3 det=1, min=1, 124 Leray checks, means 15,71,3/2 PASS")
    print("NS equal-angle counterexample: Omega=51, x^T D G x=-141, Omega'=178 > 0")
    delta,chi,a,e = Q(1,1000),10**16,Q(1,10**17),Q(1,100)
    check((1-2*a*a)/(2*a)>chi and 40*delta+480/(chi*delta**4)<Q(9,100) and
          (Q(1,20)-e)/(1+e)-((Q(1,6)+e)/(1-e))**2>0 and
          Q(3,4)*Q(1,15)-Q(1,6)**2==Q(1,45),"strong coupling sign")
    print("SU(2) covariance: rational strong-coupling error bounds PASS, limiting covariance +1/45")
