from common import *
import quant_core as qc
import struct,statistics,shutil,time,os
from predictor import analyze
qc.QUANT_CHUNK_ELEMS=4*1024**2
def stats(v):
    return dict(n=len(v),min=min(v),median=statistics.median(v),mean=statistics.mean(v),max=max(v))
def schema(inv):
    mapping={}
    specs={}
    for key,v in inv.items():
        if v['codec']=='omit': continue
        k=key.replace('model.language_model.','model.')
        stem=k.removesuffix('.weight')
        if v['codec']=='original':
            parts=[(k,v['dtype'],v['shape'])]
        else:
            n,d=v['shape']
            parts=([(stem+'.qweight_i8','I8',[n,d])] if v['codec']=='w8' else
                   [(stem+'.tfp6_'+suffix+'_u8','U8',[n,d//4]) for suffix in ('coarse','fine')])
            parts.append((stem+'.scales_f16','F16',[n] if v['codec']=='w8' else [n,d//64]))
        mapping[key]=[a for a,b,c in parts]
        for a,b,c in parts: specs[a]=dict(dtype=b,shape=c)
    pos=0
    header={}
    widths={'F32':4,'BF16':2,'F16':2,'U8':1,'I8':1}
    for a in sorted(specs,key=lambda k:(-widths[specs[k]['dtype']],k)):
        v=specs[a]
        end=pos+math.prod(v['shape'])*widths[v['dtype']]
        header[a]=dict(**v,data_offsets=[pos,end])
        pos=end
    return mapping,header,pos
def assets():
    for name in ('tokenizer.json','tokenizer_config.json','chat_template.jinja','generation_config.json'):
        shutil.copyfile(BASE/name,DEST/name)
    cfg=read(BASE/'config.json')['text_config']
    cfg.update(architectures=['Gemma4ForCausalLM'],eos_token_id=[1,106,50])
    save(DEST/'config.json',cfg)
    shutil.copyfile(HOME/'hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/LICENSE',DEST/'LICENSE')
    (DEST/'NOTICE_UPSTREAM_LICENSE.txt').write_text(
        'Derived from Google Gemma 4 E4B IT, Apache-2.0 per the upstream model card.\n'
        'https://huggingface.co/google/gemma-4-E4B-it/tree/'+BASE.name+'\n'
        'Modified for text-only generation. Multimodal towers and adapters removed. Text config extracted, '
        'generation stop IDs applied. Tokenizer, template and generation config retained. '
        'Use gemma4_spheremap.load_packed with this custom IH-4 and row-wise W8 checkpoint. '
        'The tied head shares the token embedding. CUDA runtime included. Metal execution untested.\n')

def rowwise(w):
    q=torch.empty_like(w,dtype=torch.int8)
    scale=torch.empty(len(w),dtype=torch.float16)
    sig=err=0.
    for i in range(0,len(w),1024):
        x=w[i:i+1024].cuda().float()
        s=(x.abs().amax(dim=1)/127).half()
        sc=s.float()[:,None]
        z=(x/torch.where(sc>0,sc,1.)).round().clamp_(-127,127).to(torch.int8)
        q[i:i+len(x)].copy_(z)
        scale[i:i+len(x)].copy_(s)
        sig+=x.double().square_().sum().item()
        err+=(x.double()-z.float()*sc).square_().sum().item()
    return [q,scale],10*math.log10(sig/err)

def encode(key,v):
    w=load(key)
    if v['codec']=='original': return [w],None
    if v['codec']=='w8':
        return rowwise(w)
    if (".k_proj." in key or ".v_proj." in key) and not torch.count_nonzero(w).item():
        n,k=w.shape
        return [torch.zeros((n,k//4),dtype=torch.uint8),torch.zeros((n,k//4),dtype=torch.uint8),torch.zeros((n,k//64),dtype=torch.float16)],None
    a,b,c,s=qc.quantize_tier2_tfp6_ih4(w,beam_w=8,beam_backend='triton',compute_device='cuda')
    check(s['beam_backend_used']=='triton_tfp6_ih4_beam','backend')
    return [a,b,c],s['sqnr_db']
def run(s,mode):
    inv=inventory()
    check(inv==read('inventory.json') and len(read('features.json'))==42,'raw features first')
    assets()
    mapping,header,size=schema(inv)
    params=sum(math.prod(inv[k]['shape']) for k in mapping)
    print('payload',size,params)
    tmp=DEST/'model.safetensors.partial'
    dst=DEST/'model.safetensors'
    check(not dst.exists(),'output exists')
    buf=json.dumps(header,separators=(',',':')).encode()
    buf+=b' '*(-len(buf)%8)
    start=time.monotonic()
    scores={}
    ds=[down(i) for i in range(42)]
    order=ds+sorted(set(mapping)-set(ds),key=lambda k:(inv[k]['shard'],k))
    with tmp.open('wb') as f:
        f.write(struct.pack('<Q',len(buf))+buf)
        offset=f.tell()
        f.truncate(offset+size)
        for i,k in enumerate(order):
            tensors,db=encode(k,inv[k])
            for name,t in zip(mapping[k],tensors,strict=True):
                l,r=header[name]['data_offsets']
                check(list(t.shape)==header[name]['shape'] and t.nbytes==r-l,name)
                f.seek(offset+l)
                f.write(memoryview(t.contiguous().view(torch.uint8).numpy()).cast('B'))
            del tensors,t
            if db is not None:
                scores[k]=db
                print(i,k,db,round(time.monotonic()-start,2),torch.cuda.max_memory_allocated()/2**20)
            if i==41:
                save('down_scores.json',scores)
                save(DEST/'cliff_predictor_receipt.json',analyze(scores))
        f.flush()
        os.fsync(f.fileno())
    with safe_open(tmp,framework='pt') as f:
        check(set(f.keys())==set(header),'keys')
        for k,v in header.items():
            t=f.get_slice(k)
            check(t.get_shape()==v['shape'] and t.get_dtype()==v['dtype'],k)
    check(torch.cuda.max_memory_allocated()<4*2**30,'memory')
    tmp.replace(dst)
    summary=dict(all_quantized=stats(list(scores.values())),ih4=stats([v for k,v in scores.items() if inv[k]['codec']=='ih4']),
        down_ih4=stats([scores[k] for k in ds]),down_raw_lut4=stats([r['lut4_db'] for r in read('features.json')]))
    manifest=dict(name='Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4',base='google/gemma-4-E4B-it',revision=BASE.name,
        scope='Text causal LM only. No vision or audio. Retains unused shared-layer K/V and k_norm for completeness, skipped by upstream text model. SQNR undefined for all-zero matrices.',
        tier=DEST.name,format='TFP6 IH-4 beam 8, row-major H64, coarse and fine uint8 planes, FP16 group RMS. Symmetric row W8 embeddings with tied head, FP16 max-abs/127 scale. Other tensors unchanged.',
        group_size=64,projection_bpw=4.25,w8_bpw=[8+16/2560,8+16/10752],parameters=params,payload_bytes=size,
        file_bytes=dst.stat().st_size,file_bpw=8*dst.stat().st_size/params,model_sha256=sha(dst),
        sqnr_summary_db=summary,sqnr_db=scores,packed_tensors=len(header),source_to_output=mapping)
    save(DEST/'quant_manifest.json',manifest)
    print(summary,manifest['model_sha256'])
