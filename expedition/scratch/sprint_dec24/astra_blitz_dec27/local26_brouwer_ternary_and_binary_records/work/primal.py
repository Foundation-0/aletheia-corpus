from pathlib import Path
s=Path('deliverable/search.py').read_text()
s=s[:s.index('if __name__')];s=s.replace('return a[-1][-1],',"""u=[F(0)]*n
            for i,j in enumerate(B):
                if j<n:u[j]=a[i][-1]
            return a[-1][-1], u,""").replace('val, u = solve(rr + cuts)','''val, v, u = solve(rr + cuts)
    v = [F(1)]+[z*(m-1)/(val-1) for z in v]
    for row in rr+cuts:
        if sum(z*y for z,y in zip(row,v))<0:raise ArithmeticError
    print(q,n,d,w,m,val, v)
    print([sum(z*y for z,y in zip(row,v)) for row in rr+cuts])
    return''')
exec(s)
trial(2,30,12,10,156)
trial(2,28,6,11,103232)
