def rows(M,n):
    R=[]
    for z in range(n):
        l=[z];s=z
        while s: s=R[s-1][(M-1-z)%len(R[s-1])]; l.append(s)
        R.append(l)
    return R
for m in (7,8,9,10,11):
    M=1<<m;R=rows(M,M);seen=set();st=[M-2]
    while st:
        z=st.pop()
        if z in seen: continue
        seen.add(z)
        for s in R[z]:
            if s: st.append(s-1)
    print(m,len(R[M-2]),"closure rows",len(seen),"entries",sum(len(R[z]) for z in seen),"of",sum(map(len,R)))
