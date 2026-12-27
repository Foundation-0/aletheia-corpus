import sys,time; sys.path.insert(0,'deliverable')
from carbon_engine import *
def j(a):
    t=time.time()
    try: r=job_hot(a)
    except Exception as e: r=repr(e)
    return a[:3],enc(r),time.time()-t
if __name__=='__main__':
    js=[('safe','%d/100000'%l,'14400',None) for l in (1043,1044,1045,1046)]+[('runaway','%d/100000'%l,'16200',None) for l in (1047,1048,1049,1050)]
    with multiprocessing.get_context('fork').Pool(8) as P:
        for r in P.imap(j,js): print(r)
