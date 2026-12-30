import time,multiprocessing
from verify_codesign_exact import *
def test(pair):
 s,j=pair
 try:
    t=time.monotonic()
    print(auditsector(s,j),int(time.monotonic()-t),flush=True)
 except Exception:
    import traceback
    print('FAIL',s,j,flush=True)
    traceback.print_exc()
if __name__=='__main__':
 with multiprocessing.Pool(5) as pool:pool.map(test,[(s,0) for s in ['144-12-12-r','180-12-12','168-4-14','126-12-10','132-2-14','150-30-11','154-6-11','144-12-12','140-20-9','144-18-10','160-32-10']],chunksize=1)
