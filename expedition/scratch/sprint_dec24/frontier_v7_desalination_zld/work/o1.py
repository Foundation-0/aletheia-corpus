import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/work')
from opt import *
from multiprocessing import Pool
def job(a):
    nm,cap,S=a; ph=Phys(S_um=S); t=time.time()
    if nm=='ro': o=optimise('ro_mvr',dec_ro,[[1.2]],[0.7],[1.6],ph,cap)
    elif nm=='bat': o=optimise('batch_mvr',dec_batch,[[1.3,1.0]],[0.7,0.2],[1.6,3.0],ph,cap,rand=16)
    elif nm[:3]=='cas':
        N=int(nm[3:]); o=optimise('cascade',mk_casc(N),[[0.5]+[ (1.3/4.69)**(1/N)]*N,[0.6]+[ (1.4/4.69)**(1/N)]*N],[0.05]+[0.4]*N,[0.9]+[0.98]*N,ph,cap,rand=60)
    elif nm=='hyb3':
        o=optimise('hybrid',mk_hyb(3),[[1.0,.64,.8,.9,.1,.67,.1,1.,.4,.62,.02,1.]],[.2]+[.4,.02,.1,0]+[.4,0,.1,0]+[.4,0,.1],[3.]+[.95,2.,1.,.9]+[.95,2.,1.,.9]+[.95,1.,1.],ph,cap,rand=80)
    elif nm=='hyb3m':
        o=optimise('hybrid',mk_hyb(3,mtop=True),[[.9,1.0,.64,.8,.9,.1,.67,.1,1.,.4,.62,.02,1.]],[.4,.2]+[.4,.02,.1,0]+[.4,0,.1,0]+[.4,0,.1],[1.,3.]+[.95,2.,1.,.9]+[.95,2.,1.,.9]+[.95,1.,1.],ph,cap,rand=80)
    return nm,cap,S,o and {k:v for k,v in o.items() if k!='r'},o and {k:v for k,v in o['r'].items() if k[0]!='_'},time.time()-t
if __name__=='__main__':
    jobs=[(n,c,S) for S in (400.,) for c in (8.,14.) for n in ('ro','bat','cas2','cas3','cas4','hyb3','hyb3m')]
    with Pool(14) as p:
        for nm,cap,S,o,r,t in p.imap_unordered(job,jobs):
            if o is None: print(nm,cap,S,'infeasible',round(t,1)); continue
            print(nm,cap,S,'SEC %.4f area %.3f heat %.2f mvr %.3f'%(o['SEC'],o['area'],r['heat_exchanger_area'],r['mvr_share']),json.dumps(o['design']),round(t,1),flush=True)
