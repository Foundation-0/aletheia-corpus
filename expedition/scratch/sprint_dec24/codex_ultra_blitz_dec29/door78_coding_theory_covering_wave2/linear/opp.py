from tabs import tab
def specs(n,s):
    q=9
    def rec(i,h,t,c,a):
        if t<0 or c<0 or i*h<t or (i-1)*t<c:return
        if not i:
            if not t and not c:yield [h]+a
            return
        if i==1:
            if c==0 and (t==0 or 10*s-n-9>=s-1):yield [h-t,t]+a
            return
        for x in range(min(h,t//i,c//(i*(i-1)))+1):
            if x and 10*s-n-9<s-i:continue
            yield from rec(i-1,h-x,t-i*x,c-i*(i-1)*x,[x]+a)
    yield from rec(s,91,n*10,n*(n-1),[])
if __name__=='__main__':
 for (n,k),v in tab(9).items():
    if k==3 and len(v)==2:
        s=n-v[-1];a=list(specs(n,s)); print(n,s,len(a),a[:4])
