from pathlib import Path
import struct
import numpy as np
w=Path('upstream_aurel/weights/aurel.q8').read_bytes()
print(struct.unpack_from('<8s4I',w))
pos=24
scales=[]
for i in range(40):
    n,b=struct.unpack_from('<II',w,pos)
    pos+=8
    d=np.frombuffer(w,dtype=[('s','<f2'),('q','i1',(32,))],offset=pos,count=b)
    scales.extend(d['s'].astype(float))
    pos+=34*b
    a=(d['s'][:,None].astype('f')*d['q']).ravel()[:n]
    print(i,n,b)
    if i==0: print(a)
    if i in (12,30):
        for row in a.reshape(3,44):
            print(row.min(),row.mean(),row.max(),row.tolist())
print(len(scales),min(scales),max(scales),pos)
