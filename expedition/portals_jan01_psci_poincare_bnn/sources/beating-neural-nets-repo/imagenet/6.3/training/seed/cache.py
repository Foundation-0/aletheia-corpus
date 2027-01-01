import sample as s
import numpy as np
import os,sys,time,resource
import multiprocessing as mp
S=288
def rows():
    done=np.zeros(len(s.y),bool)
    parts=[]
    for a in [s.subset('dev',4),s.subset('dev',-1),s.subset('fit',64),s.subset('fit',192),s.subset('fit',-1)]:
        parts.append(a[~done[a]])
        done[a]=True
    assert done.all()
    z=np.concatenate(parts)
    assert (np.sort(z)==np.arange(len(z))).all()
    return z
def write(i):
    arr=s.getbatch((order[i:i+128],S))
    view=memoryview(arr).cast('B')
    pos=i*S*S*3
    while view:
        a=os.pwrite(fd,view,pos)
        pos+=a
        view=view[a:]
    return len(arr)
if __name__=='__main__':
    order=rows()
    np.save('order.npy',order)
    fd=os.open('pix',os.O_WRONLY|os.O_CREAT,0o600)
    n=len(order)
    t=time.time()
    j=0
    with mp.get_context('fork').Pool(54) as pool:
        for a in pool.imap(write,range(0,n,128)):
            j+=a
            if j in [8192,32768] or j%65536==0 or j==n:
                print(j,round(time.time()-t,1),round(j/(time.time()-t),1),'images/s')
    os.fsync(fd)
    print(os.fstat(fd).st_size,'bytes',time.time()-t,'sec','child max MiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024)
    os.close(fd)
