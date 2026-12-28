"""Write two contiguous shards without accumulating an entire state dict."""
import struct, collections
from common import *
import quantize as q

class Writer:
    def __init__(self,folder,name,schema):
        self.dest=folder/name
        self.tmp=folder/(name+'.partial')
        self.file=self.tmp.open('wb')
        header={'__metadata__':{'format':'pt'}}
        self.schema=schema
        self.names=iter(schema)
        self.payload=0
        for key,(dtype,shape) in schema.items():
            start=self.payload
            self.payload+=math.prod(shape)*{'F16':2,'BF16':2,'U8':1}[dtype]
            header[key]=dict(dtype=dtype,shape=shape,data_offsets=[start,self.payload])
        raw=json.dumps(header,separators=(',',':')).encode()
        raw+=b' '*(-len(raw)%8)
        self.file.write(struct.pack('<Q',len(raw))+raw)
        self.offset=self.file.tell()
    def put(self,k,t):
        dtype,shape=self.schema[k]
        check(k==next(self.names) and list(t.shape)==shape and t.dtype=={'F16':torch.float16,'BF16':torch.bfloat16,'U8':torch.uint8}[dtype],k)
        self.file.write(tbytes(t))
    def finish(self):
        check(next(self.names,None) is None and self.file.tell()==self.offset+self.payload,'payload')
        self.file.close()
        with safe_open(self.tmp,framework='pt') as f:
            check(set(f.keys())==set(self.schema),'header keys')
        self.tmp.replace(self.dest)

def inventory():
    info={}
    hashes={}
    for name in sorted(set(INDEX.values())):
        path=SRC/name
        digest=sha(path)
        check(digest==path.readlink().name,'source SHA-256 '+name)
        hashes[name]=digest
        with safe_open(path,framework='pt') as f:
            for k in f.keys():
                sl=f.get_slice(k)
                check(sl.get_dtype()=='BF16' and INDEX[k]==name,k)
                info[k]=sl.get_shape()
    meta=rt.architecture(SRC,'cpu')
    check(info=={k:list(v.shape) for k,v in meta.state_dict().items()},'upstream geometry')
    check(2*sum(math.prod(x) for x in info.values())==read(SRC/'model.safetensors.index.json')['metadata']['total_size'],'BF16 bytes')
    return info,hashes

def error(w,y):
    # Compute complete sums, without allocating double precision copies of full matrices.
    def dot(a,b):
        return (a*b).sum(dtype=torch.float64).item()
    x=y.float()
    e=w-x
    a,b,c,d=dot(w,w),dot(x,x),dot(e,e),dot(w,x)
    return dict(signal=a,reconstruction=b,error=c,dot=d,sqnr_db=10*math.log10(a/c),cosine=d/math.sqrt(a*b),max_abs=e.abs().amax().item())

def pack_pair(path,seed,lut,rtn,h,wl,wr):
    w=source(path+'.weight').cuda().float()
    d=q.signvec(w.shape[1],seed)
    z=q.rotate(w*d,h)
    codes,scale=q.pack(z,lut,3)
    validation=q.validate_pack(z,codes,scale,lut,3)
    scale2=scale.float()
    for writer,book,signs,arm in [(wl,lut,d,'lut4'),(wr,rtn,None,'rtn4')]:
        if arm=='rtn4': codes,scale=q.uniform(w)
        writer.put(path+'.qindices_u4',codes)
        writer.put(path+'.scales_f16',scale)
        y=rt.expand(codes,scale,signs,book,torch.bfloat16)
        stats=error(w,y)
        if arm=='lut4': a=stats
        else: b=stats
        del y
    # Disproportionate error in groups beyond the outer centroid is a testable source of distortion.
    tails=(z.view(-1,64).abs()>scale2.view(-1,1)*lut[-1])
    e=(z.view(-1,64).abs()-scale2.view(-1,1)*lut[-1]).clamp_min_(0)
    return dict(layer=int(path.split('.')[2]),shape=list(w.shape),seed=seed,lut4=a,rtn4=b,validation=validation,
        kurtosis_raw=(w.pow(4).mean()/w.square().mean().square()).item(),
        kurtosis_rotated=(z.pow(4).mean()/z.square().mean().square()).item(),
        beyond_outer_fraction=tails.float().mean().item(),
        excess_squared_over_error=e.square().sum(dtype=torch.float64).item()/a['error'])

def run(s,arm):
    check(arm=='both','build modes')
    check(not (ROOT/'SHA256SUMS').exists(),'sealed release')
    WORK.mkdir(exist_ok=True)
    RTN.mkdir(exist_ok=True)
    info,hashes=inventory()
    copy_sidecars()
    keep={k:('BF16',v) for k,v in sorted(info.items()) if not k.endswith('_proj.weight')}
    order=[k[:-7] for i in range(34) for k in sorted(info) if k.startswith(f'model.layers.{i}.') and k.endswith('_proj.weight')]
    check(len(order)==238 and len(keep)==71,'projection count')
    seeds={p:20261227+23*(j//7)+j%7 for j,p in enumerate(order)}
    schema={'lut4.levels':('F16',[16])}
    for p in order:
        n,k=info[p+'.weight']
        schema[p+'.qindices_u4']=('U8',[n,k//2])
        schema[p+'.scales_f16']=('F16',[n,k//64])
    names=[f'model-0000{i}-of-00002.safetensors' for i in [1,2]]
    kept=Writer(ROOT,names[0],keep)
    for key in keep: kept.put(key,source(key))
    kept.finish()
    with safe_open(ROOT/names[0],framework='pt') as f:
        for key in keep:
            check(torch.equal(f.get_tensor(key).view(torch.int16),source(key).view(torch.int16)),key)
    for item in FILES+[names[0]]:
        if (RTN/item).exists(): (RTN/item).unlink()
        os.link(ROOT/item,RTN/item)
    lut=q.levels('lut')
    rtn=torch.arange(-8,8,dtype=torch.float16,device='cuda')
    h=q.had()
    wl,wr=[Writer(folder,names[1],schema) for folder in (ROOT,RTN)]
    wl.put('lut4.levels',lut)
    wr.put('lut4.levels',rtn)
    rows={}
    for i,path in enumerate(order):
        rows[path]=pack_pair(path,seeds[path],lut,rtn,h,wl,wr)
        if (i+1)%7==0:
            torch.cuda.empty_cache()
            print('layer',i//7,'MiB',round(torch.cuda.max_memory_allocated()/2**20,2),rows[path]['lut4']['sqnr_db'])
    wl.finish()
    wr.finish()
    total=sum(map(math.prod,info.values()))
    retained=sum(math.prod(x[1]) for x in keep.values())
    for folder,book in [(ROOT,'normal-lloyd-max'),(RTN,'uniform-rtn')]:
        cfg=read(SRC/'config.json')
        cfg['lut4_config']=dict(loader='nemotron_lut4.load_packed',group_size=64,codebook=book,base_revision=REV,
            scale_iterations=3 if folder==ROOT else 0,diagonal_seeds=seeds if folder==ROOT else dict.fromkeys(order),
            transform='D64 then H64' if folder==ROOT else 'none')
        save(folder/'config.json',cfg)
        save(folder/'model.safetensors.index.json',dict(metadata=dict(total_size=kept.payload+wl.payload),
             weight_map={k:n for n,keys in zip(names,[keep,schema]) for k in keys}))
    sizes={n:(ROOT/n).stat().st_size for n in names}
    size=sum(sizes.values())
    result=dict(source=REPO,revision=REV,source_shard_sha256=hashes,source_index_sha256=sha(SRC/'model.safetensors.index.json'),
        model_sha256={n:sha(ROOT/n) for n in names},shard_bytes=sizes,model_bytes=size,logical_parameters=total,
        retained_parameters=retained,quantized_parameters=total-retained,bits_per_parameter=size*8/total,
        payload_bytes=wl.payload+kept.payload,payload_by_dtype=dict(BF16=kept.payload,U8=(total-retained)//2,F16=32+(total-retained)//32),
        format='SphereMap v3 LUT4, group 64. Low nibble first. FP16 scale and levels. BF16 expanded weights for prefill.',
        levels=rt.GAUSSIAN,recipe=read(ROOT/'config.json')['lut4_config'],retained_bit_exact=list(keep),
        tensors=info,diagnostics=rows,config_sha256=sha(ROOT/'config.json'),loader_sha256=sha(ROOT/'nemotron_lut4.py'),
        rtn4_projection_sha256=sha(RTN/names[1]),rtn4_model_bytes=sum((RTN/n).stat().st_size for n in names))
    save(ROOT/'quant_manifest.json',result)
    print({k:result[k] for k in ['logical_parameters','retained_parameters','model_bytes','bits_per_parameter','model_sha256']})
