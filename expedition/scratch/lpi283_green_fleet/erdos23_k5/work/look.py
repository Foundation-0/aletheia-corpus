from face121 import *
with threadpool_limits(4):
    l,cnt,ps,bases=setup();cuts,r=pickle.load(open('face121.pkl','rb'));p=r['p'];N=np.where(cnt==0)[0]
    lin=np.array([l.cutcol(b,k,2,1/121) for b,k in cuts]).T;sc=abs(lin).max(0)
    print('sumN',p[N].sum(),'minN',p[N].min(),'dual t UB',-(p@lin/sc).min(),'t',r['t'],'lam*sc top',np.sort(r['lam']*sc)[-5:])
    print('eigs min per Q',[ '%.1e/%.1e'%(np.linalg.eigvalsh(q)[0],np.linalg.eigvalsh(q)[-1]) for q in r['Q']])
    print('n lam>1e-6',(r['lam']>1e-6).sum(),'smallest slacks',np.sort(r['s'])[:12],'#s<1e-6',(r['s']<1e-6).sum())
    o=N[np.argsort(-p[N])][:12]
    for h in o:print('%.4f'%p[h],l.g[h][np.triu_indices(4,1)].tolist(),l.l[h].tolist(),'s %.1e'%r['s'][list(N).index(h)])
