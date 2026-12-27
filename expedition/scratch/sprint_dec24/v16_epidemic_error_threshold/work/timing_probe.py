def fin(b,g,s,i,n=4000):
    for _ in range(n):
        s,i=s*(1-b*i),i*(1-g+b*s)
    return s
for b,g,i0,c in [(.5,.25,.01,.25),(.5,.25,.01,.5),(.5,.25,.01,.1),(.4,.2,.01,.25),(.6,.2,.01,.25),(.3,.1,.01,.25),(.5,.25,.05,.25),(.25,.125,.01,.25),(.8,.4,.02,.25),(.5,.2,.01,.5),(.5,.3,.01,.5)]:
    h=g/b; s,i=1-i0,i0
    res=[];T=None
    for t in range(80):
        if T is None and s<=h: T=t
        res.append((fin(b,g,s,c*i),t))
        s,i=s*(1-b*i),i*(1-g+b*s)
    base=fin(b,g,1-i0,i0)
    best=sorted(res,reverse=True)[:3]
    print(b,g,i0,c,'h',h,'none %.5f'%base,'cross',T,[(t,round(v,6)) for v,t in best])
