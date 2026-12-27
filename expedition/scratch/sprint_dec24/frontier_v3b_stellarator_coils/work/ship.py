import sys; sys.dont_write_bytecode=True
from export import *
sys.path.insert(0,'../deliverable')
import independent_fieldline_verifier as V
from multiprocessing import Pool
M=[('N35','invented_8coil','8 low-curvature shaped coils, 2 coil types, single-stage coil + Boozer-surface solve with a magnetic-well constraint'),
('N40','invented_8coil_wide','as invented_8coil with a coil-to-plasma clearance target of 0.40 R0'),
('H35','hybrid_4planar_4shaped','4 exactly planar non-circular coils + 4 shaped coils, same constraints as invented_8coil except curvature cap 4.5'),
('B35k5L8','baseline_16coil_k5','conventional 16-coil set (4 types), same solver and same caps as invented_8coil except curvature cap 5'),
('B35k3L8','baseline_16coil_k3','conventional 16-coil set (4 types), same solver and same caps as invented_8coil'),
('TS_c7_n4_d0.35','baseline_two_stage_16coil','conventional two-stage design: coil-free QA target first, then 16 coils fitted to it, curvature cap 5'),
('TS_c7_n2_d0.35','baseline_two_stage_8coil','two-stage design with 8 coils, curvature cap 5')]
def go(a):
    t,n,de=a; path='../deliverable/coils/%s.json'%n; export(t,n,path,desc=de); d=json.load(open(path)); C=V.Coils(d); ax=V.find_axis(C,d['axis_guess_R_m']); r=d['fieldline_start_R_m'][-1]-ax[0]; h=[]
    for it in range(4):      # outermost line at aspect ratio 5.91 for every set
        tt,R,Z,chi,U,_=V.trace(C,np.array([ax[0],ax[0]+r]),np.zeros(2)+ax[1],60,32,1e-9,1e-11); io=V.analyse_line(tt,R[1],Z[1],chi[1],U[1],R[0],Z[0],1,32,2)[0]; Vv=Ac=0.
        for k in range(16):
            rr,z=R[1,k::16],Z[1,k::16]; o=np.argsort(np.mod(io*tt[k::16],2*np.pi)); rr,z=rr[o],z[o]; r2,z2=np.roll(rr,-1),np.roll(z,-1); Vv+=abs(np.sum((rr*rr+rr*r2+r2*r2)/6*(z2-z)))*2*np.pi/16; Ac+=abs(np.sum((rr+r2)/2*(z2-z)))/16
        A=Vv/(2*np.pi*Ac)/np.sqrt(Ac/np.pi); h.append(A)
        if abs(A-5.91)<2e-3: break
        r*=A/5.91
    d.pop('axis_guess_R_m'); d['axis_R_m']=float(ax[0]); d['fieldline_start_R_m']=[float(ax[0]+r*f) for f in (.25,.5,.75,1.)]; c=d.pop('coils'); d['coils']=c; json.dump(d,open(path,'w')); return n,h
if __name__=='__main__':
    with Pool(7) as p:
        for r in p.imap(go,M): print(r,flush=True)
    st={}
    for t,n,_ in M:
        if t.startswith('TS'): continue
        d=pickle.load(open('L_%s.pkl'%t,'rb')); st[n]=dict(nfp=d['nfp'],shapes=[list(s) for s in d['shapes']],surfaces=[list(s) for s in d['surf']],options={k:v for k,v in d['o'].items()},x=d['x'].tolist())
    json.dump(st,open('../deliverable/coils/solver_states.json','w'))
