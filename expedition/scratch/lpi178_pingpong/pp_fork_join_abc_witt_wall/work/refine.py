exec(open('est.py').read().split('if __name__')[0])
def corrections(d,w,c):
    q=ex((d+w)*L)
    z=ex(w*L)
    v=ex((d+c-w)*L)
    t=(c-2*w)*L
    # saving at s=tau in [0,t] and beyond
    # main term: (exp(-v)-exp(-v exp(tau))) >= exp(-v)*(v*(exp(tau)-1)-v^2*(exp(tau)-1)^2/2)
    # tail at tau>=t: exp(-v) full saving
    # simpler extension up to log(1+1/v) ~ 3.85, or restricted
    out=F(0)
    for k in range(2,50):
        a=rt(q*z**(k-1))
        def intg(j):
            return (1-(v/q)**j)/j if j else t
        for j in [1,2]:
            u=k*j
            b=v*(intg(u-1)-intg(u))-v*v/2*(intg(u-2)-2*intg(u-1)+intg(u))+(v/q)**u/u
            out+= (-1)**(j-1)*a**j/j * b
    return rt(3*ex(v)*out)
for C in (11720,11730,11740,11750,11760):
    arg=F(6880,3200),F(896,3200),F(C,3200)
    print(C,calc(*arg),corrections(*arg)*10**9//1)
