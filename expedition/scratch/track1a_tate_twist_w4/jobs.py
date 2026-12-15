"""Fixed signed parameter grid, with an explicit precision per row."""
def cases():
    work = {}
    def add(p, s, m, n, r):
        key = p,s,m,n
        work[key] = max(work.get(key,0),r)
    for p in (2,3,5,7,11,13,17,19,23,29):
        for s in range(1,7):
            for m in (-p*p-1,-p,-3,-1,0,1,2,p,p*p,101):
                for n in sorted({1,2,5,p,p+1,13,23,31}):
                    r=1
                    while n*p**(r+1)<= (120000 if p<=7 else 45000) and r<10:
                        r+=1
                    add(p,s,m,n,r)
            for m in (-1,1,p):
                add(p,s,m,1,{2:12,3:10,5:8,7:7,11:5,13:5}.get(p,4))
    for s in range(1,7):
        for m,n in [(1,1),(-1,1),(5,2),(-5,5),(7,5),(2,13)]:
            add(5,s,m,n,10 if n==1 else 9 if n==2 else 8)
        for n in range(1,26):
            for m in (-6,-2,1,5,6):
                add(5,s,m,n,5)
        add(13,s,13,5,5)
        add(7,s,-1,1,8)
    for (p,s,m,n),r in work.items():
        cap=min({2:60,3:60,5:47,7:41,11:34,13:32,17:29,19:28,23:26,29:24}[p], max(18,5*r+3+5*int(n%p==0)))
        yield p,s,m,n,r,cap

if __name__ == '__main__':
    for row in cases():
        print(*row)
