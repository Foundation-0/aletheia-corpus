from itertools import combinations
def out(n,E,o):
    a=[0]*n
    for i,j in E:a[i]|=1<<j;a[j]|=1<<i
    def clq(c,s):
        if s==0:return True
        while c:
            v=(c&-c).bit_length()-1;c&=c-1
            if clq(c&a[v],s-1):return True
        return False
    if clq((1<<n)-1,4):return 0
    o.write("%d 1 %s\n"%(n," ".join(map(str,a))));return 1
def myc(n,E):return 2*n+1,list(E)+[(i,j+n) for i,j in E]+[(j,i+n) for i,j in E]+[(i+n,2*n) for i in range(n)]
def cone(n,E):return n+1,list(E)+[(i,n) for i in range(n)]
c=0
with open("circ.txt","w") as o:
    for n in range(10,22):
        for m in range(1,1<<(n//2)):
            S=[k+1 for k in range(n//2) if m>>k&1]
            c+=out(n,{tuple(sorted((i,(i+s)%n))) for i in range(n) for s in S},o)
print("circulants",c);c=0
cyc=lambda n:(n,[(i,(i+1)%n) for i in range(n)])
with open("named.txt","w") as o:
    def add(g):
        global c;c+=out(*g,o)
    for n in(5,7,9):
        g=cyc(n);add(cone(*g));m=myc(*g);add(m);add(cone(*m));
        if n<9:add(myc(*cone(*g)))
    add(myc(*myc(*cyc(5))));add(cone(*myc(*myc(*cyc(5)))))
    V=range(16);bc=lambda x:bin(x).count('1')
    cl=[(i,j) for i,j in combinations(V,2) if bc(i^j) in(1,4)];add((16,cl));add(cone(16,cl));add(myc(3,[(0,1),(1,2),(0,2)]))
    add((16,[(4*a+b,4*c_+d) for (a,b),(c_,d) in combinations([(a,b) for a in range(4) for b in range(4)],2) if ((c_-a)%4,(d-b)%4) in((0,1),(0,3),(1,0),(3,0),(1,1),(3,3))]))
    ch=[(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),(3,4),(3,7),(3,9),(4,5),(4,8),(5,10),(5,11),(6,10),(6,11),(7,8),(7,11),(8,10),(9,10),(9,11)];add((12,ch));add(cone(12,ch))
    # Schlafli complement (27 lines, 10-regular): ai,bi,cij
    L=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',i,j) for i,j in combinations(range(6),2)]
    def meet(x,y):
        if x[0]>y[0]:x,y=y,x
        if x[0]=='a'and y[0]=='b':return x[1]!=y[1]
        if x[0]in'ab'and y[0]=='c':return x[1] in y[1:]
        return x[0]==y[0]=='c' and not set(x[1:])&set(y[1:])
    add((27,[(i,j) for i,j in combinations(range(27),2) if meet(L[i],L[j])]))
    P=[(0,1),(1,2),(2,3),(3,4),(4,0)]+[(i,i+5) for i in range(5)]+[(5,7),(7,9),(9,6),(6,8),(8,5)];add(cone(10,P))
    K=list(combinations(range(6),2));add((15,[(i,j) for i,j in combinations(range(15),2) if not set(K[i])&set(K[j])]))
print("named",c)
