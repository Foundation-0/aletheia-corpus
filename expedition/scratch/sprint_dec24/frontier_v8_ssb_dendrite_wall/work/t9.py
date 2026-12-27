import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
job=sys.argv[1]; t0=time.time(); np.set_printoptions(precision=4,linewidth=160)
if job=='chk':
    S.ops(); print('setup',time.time()-t0)
    for se,h in (('LLZO',1),('LLZO',10),('LPSCl',1)):
        c=S.make_case(se,25,20e-6,2e-7,5e6,harden=h); print(se,h,'%.8g'%(S.ccd(c)[0]/10))
    x=np.array([.1,.5,.9]); print('hbar vs published fit',S.hbar(np.sqrt(1-x)), 2*math.sqrt(2/math.pi)*(1+.6147*(1-x)+.2502*(1-x)**2))
if job=='skin':
    for se,jt,asr in (('LLZO',50,None),('LLZO',100,1e-4),('LPSCl',50,1e-4)):
        kw={} if asr is None else dict(asr=asr)
        for d in (20e-6,):
            sg=15e6; c=S.make_case(se,25,d,d/100,sg,**kw); k=S.load_line_skin(c,jt,d)
            step=max(S.demand(c,jt,a,c['KIc'])/(S.moments()[0]*math.sqrt(a)) for a in np.linspace(1e-6,d,60))
            print(se,jt/10,asr,'onset um %.2f peak MPa %.0f impulse MPa.um %.0f'%(k['onset']*1e6,k['s'].max()/1e6,k['impulse']),'dual min %.2e gap %.1e'%(k['dual_min'],k['dual_gap']),'step MPa %.0f impulse %.0f ratio %.3f'%(step/1e6,step*d,step*d/k['impulse']),'tension H=100um %.0f H=500um %.1f'%(S.balance(k['impulse'],d,1e-4)/1e6,S.balance(k['impulse'],d,5e-4)/1e6))
            fl=[S.floor_ccd(dict(c,a=a*1e-6,skin=k['skin']))/10 for a in (1,2,5,8,12,16,20,22,25,30)]; print('   floor by depth',np.array(fl))
    for m in (20,40,80,160):
        c=S.make_case('LLZO',25,20e-6,2e-7,15e6); k=S.load_line_skin(c,50,20e-6,m=m); print(m,k['impulse'],k['s'].max(),k['dual_min'])
if job.startswith('pulse'):
    h=int(job[5:]); c=S.make_case('LLZO',25,10e-6,1e-7,5e6,harden=h); jc=S.ccd(c,(6,2,12))[0]; jc=min(jc,300); print('ccd',jc/10)
    for T in ((.1,3) if h==1 else (3,100)):
        r=S.pulse(c,.9*jc,T,.5); print(h,'T',T,'peak/dc %.4f mean/dc %.4f cycles %d'%(r['K_peak']/r['K_dc'],r['K_mean']/r['K_dc'],r['cycles']),'t',round(time.time()-t0,1),flush=True)
print(job,'t',round(time.time()-t0,1))
