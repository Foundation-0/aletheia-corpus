"""Test the staged loader, architecture, tokenizer and weights in a fresh process."""
import gc, hashlib, importlib.util, math, sys, time
from pathlib import Path
import torch
import torch.nn.functional as F
from tokenizers import Tokenizer
from jinja2.sandbox import ImmutableSandboxedEnvironment
from analyse import require as check, read, write as save, digest
from telemetry import energy

root=Path.home()/'hf-releases/dory-2.0-4b-spheremap-v3-lut4'

def perplexity(model,tok,winner,quality):
    import pyarrow.parquet as pq
    corpus=Path.home()/'.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1'
    path,=corpus.glob('test-*.parquet')
    check(digest(path)==quality['test_sha256'],'test data')
    text='\n\n'.join(pq.read_table(path,columns=['text'])['text'].to_pylist())
    ids=torch.tensor(tok.encode(text,add_special_tokens=False).ids)
    check(hashlib.sha256(ids.numpy().tobytes()).hexdigest()==quality['ids_sha256'],'test tokenisation')
    source=read(f'eval-{winner}.json')['batches']
    # Use the original batch shapes, including the final padded window.
    samples=[]
    for i in (0,len(source)-1):
        labels=ids[i*2048:(i+1)*2048].cuda()
        n=len(labels)
        batch=F.pad(labels,(0,(-n)%512),value=11).reshape(-1,512)
        inputs=F.pad(batch[:,:-1],(1,0),value=1)
        hidden=model.model(input_ids=inputs,num_loops=4)[0].flatten(0,1)[:n].contiguous()
        losses=[]
        for j in range(0,n,128):
            z=model.lm_head(hidden[j:j+128]).float()
            losses.append(-z.log_softmax(-1).gather(1,labels[j:j+128,None]).flatten())
            del z
        losses=torch.cat(losses).double().cpu()
        for k,(count,expected,*_) in enumerate(source[i]['windows']):
            loss=losses[512*k:512*(k+1)]
            total=loss.sum().item()
            check(len(loss)==count and math.isfinite(total) and abs(total-expected)<1e-6,'window NLL mismatch')
            samples.append(dict(window_index=i*4+k,targets=len(loss),sum_nll=total,reference_sum_nll=expected))
    count=sum(s['targets'] for s in samples)
    ppl=math.exp(sum(s['sum_nll'] for s in samples)/count)
    print('staged PPL',ppl,'targets',count)
    return dict(windows=samples,tokens=count,ppl=ppl,match=True)

def cached_decode(s,model,tok,ref):
    def step(x,cache):
        out=model(input_ids=x,past_key_values=cache,use_cache=True,num_loops=4,
                  kv_cache_mode='per_loop',logits_to_keep=1)
        check(torch.isfinite(out.logits).all().item(),'nonfinite logits')
        return out.logits[0,-1].argmax().reshape(1,1),out.past_key_values
    prompt=[1]+tok.encode(ref['prompt'],add_special_tokens=False).ids
    x,cache=step(torch.tensor([prompt],device='cuda'),None)
    for _ in range(8):
        x,cache=step(x,cache)
    torch.cuda.synchronize()
    tokens=[]
    start=time.monotonic()
    for _ in range(128):
        x,cache=step(x,cache)
        tokens.append(x)
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    ids=torch.cat(tokens).flatten().tolist()
    check(all(ids==r['tokens'] for r in ref['repeats']),'cached decode diverged')
    samples=list(s.samples)
    timing=energy(samples,start,end,len(ids),s.source)
    timing.update(tok_s=len(ids)/(end-start),tokens=ids,match=True,start=start,end=end,
                  used_mib=max(a.memory_mib for a in samples if start<=a.t<=end))
    print('staged cached decode matched',len(ids),'tokens at',timing['tok_s'],'tok/s')
    return timing

def run(s,mode):
    check(mode=='sealed' and 'dory_spheremap' not in sys.modules,'isolated import')
    receipt=read('eval_nvml_receipt.json')
    winner=receipt['decision']['winner']
    meta=receipt['weights'][winner]
    check(digest(root/'model.safetensors')==meta['sha256'],'checkpoint identity')
    check((root/'model.safetensors').stat().st_size==meta['file_bytes'],'checkpoint size')
    spec=importlib.util.spec_from_file_location('released_dory',root/'dory_lut4.py')
    package=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=package
    spec.loader.exec_module(package)
    tok=Tokenizer.from_file(str(root/'tokenizer.json'))
    ref=receipt['chat'][winner]['arithmetic']
    template=ImmutableSandboxedEnvironment().from_string((root/'chat_template.jinja').read_text())
    text=template.render(messages=[dict(role='user',content=ref['prompt'])],add_generation_prompt=True,enable_thinking=False)
    prompt=[1]+tok.encode(text,add_special_tokens=False).ids
    check(prompt==ref['input_ids'],'chat template')
    ids=torch.tensor([prompt])
    model=package.load_packed(root,'cuda')
    check(Path(sys.modules[type(model).__module__].__file__).resolve()==root/'modeling_dory2.py','staged model')
    check(Path(sys.modules[type(model.config).__module__].__file__).resolve()==root/'configuration_dory2.py','staged config')
    check(sum(isinstance(m,package.PackedLinear) and m.fused for m in model.modules())==231-len(meta['config']['w8_down']),'fused layers')
    z=model(input_ids=ids.cuda(),use_cache=True,logits_to_keep=1).logits[0,-1].float().cpu()
    actual=list(package.generate(model,ids.cuda(),96))
    check(ref['ids']==actual,'staged chat parity')
    print('generated',repr(tok.decode(actual)))
    ppl=perplexity(model,tok,winner,receipt['quality'][winner])
    decode=cached_decode(s,model,tok,receipt['decode'][winner])
    del model
    gc.collect()
    torch.cuda.empty_cache()
    model=package.load_packed(root,'cpu',accelerated=False)
    cpu=model(input_ids=ids,use_cache=True,logits_to_keep=1).logits[0,-1].float()
    p,q=z.log_softmax(-1),cpu.log_softmax(-1)
    result=dict(model_sha256=meta['sha256'],loader_sha256=digest(root/'dory_lut4.py'),
        perplexity=ppl,decode=decode,cuda_ids=actual,chat_match=True,first_cuda=z.argmax().item(),first_cpu=cpu.argmax().item(),
        kl_cuda_cpu=float((p.exp()*(p-q)).sum()),logit_rmse=float((z-cpu).square().mean().sqrt()))
    check(torch.isfinite(cpu).all() and torch.isfinite(z).all(),'staged logits')
    check(result['first_cpu']==result['first_cuda']==actual[0],'first-token mismatch')
    save('smoke.json',result)
    print({k:v for k,v in result.items() if k not in ('decode','perplexity')})
