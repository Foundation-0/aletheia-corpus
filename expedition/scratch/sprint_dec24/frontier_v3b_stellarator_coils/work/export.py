from lab import *
B0R0=1.0
def export(tag,name,path,npt=96,desc=''):
    p,x=load(tag); cs,ss=p.split(x); out=[]; J2A=B0R0*2*pi/(4e-7*pi)
    for k,(c,(J,q),gr) in enumerate(zip(p.coils,cs,p.grp)):
        cc=mk(c.kind,getattr(c,'M',0),npt); X=cc.geo(q)[0]
        for gi,(S,sg) in enumerate(gr): out.append(dict(name='c%d_%d'%(k+1,gi+1),type=k+1,current_A=float(J*sg*J2A),points_m=(X@S.T).round(12).tolist(),links_axis=c.kind!='ring'))
    f=p.surfs; st=[]
    for fr,(io,d) in zip(f,ss): st.append(float((fr.basis(np.zeros(1),np.zeros(1))[0]@d)[0,0]))
    ax=float((f[1].basis(np.zeros(1),np.zeros(1))[0]@ss[1][1])[0,0]); 
    inn=float((f[1].basis(np.zeros(1),np.array([pi]))[0]@ss[1][1])[0,0]); axg=.5*(ax+inn)
    s=st[0]-axg; starts=[axg+s*t for t in (.25,.5,.75)]+[st[0]]
    json.dump(dict(name=name,description=desc,nfp=p.nfp,units='m, A; R0=1 m, B0=1 T at R=1 m',axis_guess_R_m=axg,fieldline_start_R_m=starts,coils=out),open(path,'w'))
if __name__=='__main__':
    import os; os.makedirs('js',exist_ok=True)
    for t in sys.argv[1:]: export(t,t,'js/%s.json'%t)
