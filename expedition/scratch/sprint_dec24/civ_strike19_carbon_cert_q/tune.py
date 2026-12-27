import sys,time
sys.path.insert(0,'deliverable')
from carbon_engine import *
KS=Q(sys.argv[4])
PH=dict(E_stab=150000,E_site=280000,T_ref_ox=95,k_stab=KS,k_site=Q(25,10**9),dH_ox=Q(450),alpha_gas=Q(600),N_site=Q(5),
 K_O2=Q(20),p_O2_air=Q(212,10),dH_CO2=Q(85),b_CO2=Q(140),T_ref_iso=25,q_CO2_max=Q(5,2),omega_hum=Q(1,4),q_half_hum=Q(3),
 dH_H2O=Q(45),p_sat_ref=Q(3169,1000),gab_K=Q(4,5),gab_c=Q(8),gab_qm=Q(11,5),C_dry=Q(1200))
Z=dict(U=[Q(8),Q(8),Q(5),Q(4),Q(7),Q(8)],leak_weight=[Q(1,5),Q(3,5),Q(8,5),Q(11,5),Q(4,5),Q(3,5)],G=Q(3,4),Gp=Q(1,2000))
Z1=dict(U=[sum(Z['U'])/6],leak_weight=[sum(Z['leak_weight'])/6],G=0,Gp=0)
def heat(leak,dur,dt=10,Tw=92,**k):
    d=dict(duration=dur,dt=dt,T_wall=Tw,leak=leak,pump=Q(1,20),p_CO2=Q(3,2),p_H2O=Q(4),x_cap=Q(1,2),k_CO2=Q(1,1500),k_H2O=Q(1,1500)); d.update(k); return d
HOLD=int(sys.argv.pop())
STOP=170
D1,D2,TW=Q(sys.argv[1]),Q(sys.argv[2]),Q(sys.argv[3])
def job(a):
    leak,z,hi=a
    t0=time.time(); tb=OneSided(PH,z,hi); tb.start(dict(T=25,p=Q(5),qc=2,qw=3)); cross=None; e='';snap=[]
    def stp(tb):
        nonlocal cross
        if cross is None and max(tb.y[0])>115*S: cross=(float(tb.t),float(Q(tb.mean_peak,S*tb.M)))
        if tb.t%1800==0: snap.append(round(float(Q(max(tb.y[0]),S)),2))
        return max(tb.y[2])*20>S
    try:
        tb.run(heat(leak,3600,D1,TW),stp) or tb.run(heat(leak,HOLD,D2,TW),stp)
    except EngineError as ex: e=str(ex)
    return "leak %.5f M%d %s t=%s peak %.2f mean %.2f cross %s L %.2e ox %.3f p %.2f steps %d %.1fs %s %s"%(float(leak),tb.M,"UP" if hi else "LO",tb.t,float(Q(max(tb.peak),S)),float(Q(tb.mean_peak,S*tb.M)),cross,float(Q(max(tb.y[2]),S)),float(Q(max(tb.ox),S)/600),float((max(tb.y[1])-max(tb.y[0]))/tb.beta/S),tb.steps,time.time()-t0,e,snap)
if __name__=='__main__':
    js=[(Q(l),Z,h) for l in sys.argv[5:] for h in (0,1)]+([(Q(sys.argv[-1]),Z1,1)])
    print(float(OneSided(PH,Z,0).__class__(PH,Z,0).G))
    with multiprocessing.get_context("fork").Pool(15) as P:
        for r in P.imap(job,js): print(r,flush=True)
