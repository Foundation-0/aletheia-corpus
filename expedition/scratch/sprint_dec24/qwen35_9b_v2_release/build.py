from common import *
import quant_core as qc
import struct,statistics,shutil,time,os
from exp2 import analyze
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
            parts.append((stem+'.scales_f16','F16',[n,d//64]))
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
    for name in ('config.json','tokenizer.json','tokenizer_config.json','vocab.json','merges.txt','LICENSE','chat_template.jinja'):
        shutil.copyfile(BASE/name,DEST/name)
    save(DEST/'generation_config.json',dict(_from_model_config=True,eos_token_id=read(BASE/'config.json')['text_config']['eos_token_id'],use_cache=True,do_sample=False))
    (DEST/'NOTICE_UPSTREAM_LICENSE.txt').write_text(
        'Derived from Qwen/Qwen3.5-9B by the Qwen team, distributed under Apache-2.0.\n'
        'https://huggingface.co/Qwen/Qwen3.5-9B/tree/'+BASE.name+'\n'
        'The upstream licence and tokenizer are included. The text decoder is repacked with IH-4 and W8. '
        'Vision and multi-token prediction tensors are omitted. Generation defaults were derived from the text configuration.\n')
def encode(key,v):
    w=load(key)
    if v['codec']=='original': return [w],None
    if v['codec']=='w8':
        a,b,s=qc.quantize_symmetric_int_g64(w,compute_device='cuda')
        return [a,b],s['sqnr_db']
    a,b,c,s=qc.quantize_tier2_tfp6_ih4(w,beam_w=8,beam_backend='triton',compute_device='cuda')
    check(s['beam_backend_used']=='triton_tfp6_ih4_beam','backend')
    return [a,b,c],s['sqnr_db']
def run(s,mode):
    inv=inventory()
    check(inv==read('inventory.json') and len(read('features.json'))==32,'raw features first')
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
    ds=[down(i) for i in range(32)]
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
            if i==31:
                save('down_scores.json',scores)
                save('exp2_qwen35_cliff_predictor.json',analyze(scores))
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
    manifest=dict(name='Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4',base='Qwen/Qwen3.5-9B',revision=BASE.name,
        scope='Text causal LM only. Vision and MTP excluded. Use text_config. Greedy generation config derived locally.',
        tier=DEST.name,format='TFP6 IH-4 beam 8, row-major H64, coarse and fine uint8 planes, FP16 group RMS. Symmetric W8 embedding and head. Other tensors unchanged.',
        group_size=64,projection_bpw=4.25,w8_bpw=8.25,parameters=params,payload_bytes=size,
        file_bytes=dst.stat().st_size,file_bpw=8*dst.stat().st_size/params,model_sha256=sha(dst),
        sqnr_summary_db=summary,sqnr_db=scores,packed_tensors=len(header),source_to_output=mapping)
    save(DEST/'quant_manifest.json',manifest)
    print(summary,manifest['model_sha256'])
