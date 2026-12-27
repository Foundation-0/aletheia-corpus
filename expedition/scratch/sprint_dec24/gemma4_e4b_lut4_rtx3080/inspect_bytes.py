"""Compare the safetensors payloads in bounded 8 MiB reads, independently of the loaders."""
from pathlib import Path
import sys,struct,json,math,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import *
import numpy as np
bf=Path.home()/'.cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots'/read('build-B.json')['recipe']['base_revision']
class Archive:
    def __init__(self,folder):
        self.path=folder/'model.safetensors'
        self.f=self.path.open('rb')
        size=struct.unpack('<Q',self.f.read(8))[0]
        self.base=size+8
        self.header=json.loads(self.f.read(size))
        self.header.pop('__metadata__',None)
        ranges=sorted(v['data_offsets'] for v in self.header.values())
        check(ranges[0][0]==0 and ranges[-1][1]+self.base==self.path.stat().st_size and
              all(a[1]==b[0] for a,b in zip(ranges,ranges[1:])),self.path.name)
    def blocks(self,k):
        lo,hi=self.header[k]['data_offsets']
        self.f.seek(self.base+lo)
        while lo<hi:
            b=self.f.read(min(8388608,hi-lo))
            check(len(b)>0,k)
            yield b
            lo+=len(b)
    def sig(self,k):
        h=hashlib.sha256()
        for b in self.blocks(k): h.update(b)
        return h.hexdigest()
    def identical(self,k,other,alt=None):
        alt=alt or k
        u,v=self.header[k],other.header[alt]
        return (u['shape']==v['shape'] and u['dtype']==v['dtype'] and self.sig(k)==other.sig(alt))

def main():
    a,b,c,base,orig=[Archive(p) for p in [tmp/'A',tmp/'B',tmp/'raw',v2,bf]]
    pins=set(read('sensitivity.json')['protected'])
    active=set(read('validation.json')['active'])
    identical=0
    small=0
    count=0
    for k,v in b.header.items():
        path=k.rsplit('.',1)[0]
        if v['dtype']=='BF16':
            check(b.identical(k,orig,k.replace('model.','model.language_model.',1)),k)
            check(b.identical(k,c),k)
            small+=1
        if path not in pins:
            check(b.identical(k,a),k)
            identical+=1
    emb={}
    for name in ('model.embed_tokens','model.embed_tokens_per_layer'):
        for suffix in ('.qweight_i8','.scales_f16'):
            k=name+suffix
            check(b.identical(k,base) and b.identical(k,c),k)
            emb[k]=b.sig(k)
    errors=diffs=0
    for p in sorted(pins):
        k=p.replace('model.','model.language_model.',1)+'.weight'
        scales=np.frombuffer(b''.join(b.blocks(p+'.scales_f16')),dtype='<f2')
        q=np.frombuffer(b''.join(b.blocks(p+'.qweight_i8')),dtype=np.int8)
        offset=0
        for block in orig.blocks(k):
            bits=np.frombuffer(block,dtype='<u2').astype('<u4')<<16
            w=bits.view('<f4').reshape(-1,64)
            s=(np.max(np.abs(w),axis=1)/np.float32(127)).astype('<f2')
            errors+=int(np.count_nonzero(s!=scales[offset:offset+len(w)]))
            z=np.rint(w/np.maximum(s.astype('<f4'),1e-8)[:,None]).clip(-127,127).astype(np.int8)
            diffs+=int(np.count_nonzero(z.flatten()!=q[offset*64:(offset+len(w))*64]))
            offset+=len(w)
        check(offset==len(scales) and len(q)==64*len(scales),p)
        count+=len(q)
    info=dict(embedding_tensor_sha256=emb,identical_unprotected_tensors=identical,original_small_tensors=small,
        group_w8_recreated=count,w8_scale_mismatches=errors,w8_mismatches=diffs,active_projections=len(active))
    print(info)
    save('bytes.json',info)
    check(errors==diffs==0 and small==320 and len(active)==343,'independent replay')
if __name__=='__main__': main()
