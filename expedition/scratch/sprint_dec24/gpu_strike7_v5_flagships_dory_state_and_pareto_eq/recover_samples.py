"""Recover only the typed telemetry sequence from our own aborted measurement."""
import mmap,struct,subprocess,bisect,tempfile,glob,csv,gzip
from pathlib import Path
(p,)=glob.glob('/var/lib/systemd/coredump/core.python3.1000.*.1993267.*.zst')
with tempfile.TemporaryFile(dir='temporary') as f:
 subprocess.run(['zstd','-dc',p],stdout=f,check=True)
 f.flush()
 with mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as buf:
    def get(fmt,at):return struct.unpack_from('<'+fmt,buf,at)
    def word(at):return get('Q',at)[0]
    start=word(32)
    step,num=get('HH',54)
    maps=[]
    for i in range(num):
        t,flags,o,va,_,n,_,_=get('II6Q',start+i*step)
        if t==1 and n:maps.append((va,va+n,o))
    maps.sort()
    def addr(p):
        i=bisect.bisect_right(maps,(p+1,))-1
        x,y,o=maps[i]
        if not x<=p<y-24: raise ValueError()
        return p-x+o
    def floating(p):
        at=addr(p)
        if word(at+8)!=0x129ddf0: raise ValueError()
        return get('d',at+16)[0]
    def integer(p):
        at=addr(p)
        if word(at+8)!=0x12b57f8:raise ValueError()
        return get('I',at+24)[0]
    def sample(p):
        at=addr(p)
        ref,typ,n,t,w,c,a,m,b=get('9Q',at)
        if n!=6 or not 164610<floating(t)<164645:raise ValueError()
        name=addr(word(addr(typ)+24))
        if buf[name:name+7]!=b'Sample\0':raise ValueError()
        row=(floating(t),floating(w),integer(c),integer(a),integer(m),floating(b))
        if row[4]!=2047 or not (1<row[1]<180 and 20<row[2]<110 and 0<row[5]<8192):raise ValueError()
        return row
    records={}
    needle=struct.pack('<Q',6)
    for va,end,o in maps:
        if end-va>256*2**20: continue
        i=o+16
        while (i:=buf.find(needle,i,o+end-va))!=-1:
            p=va+i-o-16
            if p%16==0:
                try: records[p]=sample(p)
                except (ValueError,struct.error): pass
            i+=8
    pairs=sorted(records.items(),key=lambda q:q[1][0])
    print('named samples',len(pairs))
    if not pairs: raise ValueError('no records')
    # Verify an actual contiguous list of pointers in timestamp order.
    seq=b''.join(struct.pack('<Q',k) for k,_ in pairs)
    if buf.find(seq)<0: raise ValueError('missing list')
    print('verified list',pairs[0][1],pairs[-1][1])
    with gzip.open('interrupted.csv.gz','wt') as out:
        w=csv.writer(out)
        w.writerow('t power temp active supported memory_mib'.split())
        w.writerows(row for _,row in pairs)
