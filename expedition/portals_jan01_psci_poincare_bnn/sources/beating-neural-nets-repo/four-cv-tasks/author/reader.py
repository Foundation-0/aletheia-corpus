"""Pillow RGB input, parallelized over short runs of consecutive samples."""
import multiprocessing as mp
import time
import numpy as np
import cv2
import dataio

cv2.setNumThreads(1)

def resize(rgb, side):
    h,w = rgb.shape[:2]
    return cv2.resize(rgb,(side,side),interpolation=cv2.INTER_AREA if min(h,w)>side else cv2.INTER_LINEAR)

def batch(arg):
    rows,side = arg
    out = np.empty((len(rows), side, side, 3),np.uint8)
    for j,i in enumerate(rows):
        out[j] = resize(dataio.rgb(i),side)
    return out

def _init(storage,shape):
    global buf
    buf=np.frombuffer(storage,np.uint8).reshape(shape)

def variant(rgb,side,params):
    # A less distorted central view with a small brightness and orientation change.
    r,u,v,w=params
    h,width=rgb.shape[:2]
    shape=.08+.46*u
    frac=.885+.11*r
    m=min(h,width)
    a=int((h-((1-shape)*m+shape*h)*frac)/2)
    b=int((width-((1-shape)*m+shape*width)*frac)/2)
    z=resize(rgb[a:h-a,b:width-b],side)
    lut=np.round((np.arange(256)/255.)**(.68+.44*v)*255).astype('uint8')
    z=cv2.LUT(z,lut)
    rot=cv2.getRotationMatrix2D(((side-1)/2,(side-1)/2),14*w-7,1.)
    return cv2.warpAffine(z,rot,(side,side),flags=cv2.INTER_CUBIC,borderMode=cv2.BORDER_REFLECT_101)

def _fill(arg):
    slot,i,rows,params=arg
    for j,r in enumerate(rows):
        rgb=dataio.rgb(r)
        if buf.ndim==6:
            buf[slot,j,0]=resize(rgb,buf.shape[3])
            buf[slot,j,1]=variant(rgb,buf.shape[3],params[j])
        elif params is None:
            buf[slot,j]=resize(rgb,buf.shape[2])
        else:
            buf[slot,j]=variant(rgb,buf.shape[2],params[j])
    return slot,i,len(rows)

def stream(ids,side=384,n=32,workers=27,slots=112,params=None,dual=False):
    """Yield batches and original offsets, bounded shared memory. Consumer copies to GPU before advancing."""
    ctx=mp.get_context("fork")
    shape=(slots,n,2,side,side,3) if dual else (slots,n,side,side,3)
    store=ctx.RawArray('B',int(np.prod(shape)))
    array=np.frombuffer(store,np.uint8).reshape(shape)
    import queue
    pending=queue.SimpleQueue()
    with ctx.Pool(workers,initializer=_init,initargs=(store,shape)) as p:
        starts=iter(range(0,len(ids),n))
        def put(slot):
            i=next(starts,None)
            if i is not None:
                p.apply_async(_fill,((slot,i,ids[i:i+n],None if params is None else params[i:i+n]),),callback=pending.put,error_callback=pending.put)
        for slot in range(slots): put(slot)
        for _ in range(0,len(ids),n):
            ready=pending.get()
            if isinstance(ready,Exception): raise ready
            slot,i,m=ready
            yield i,array[slot,:m]
            put(slot)
