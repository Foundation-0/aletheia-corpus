from common import *
import statistics as st
from evaluate import model
from protocol import set_causal
from telemetry import energy, Sample
import csv,gzip
import teacher

def timed(s,arm,kind,rep,n,fn):
    torch.cuda.synchronize()
    start=time.monotonic()
    result=fn()
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    data=list(s.samples)
    a=max(i for i,x in enumerate(data) if x.t<=start)
    b=next(i for i,x in enumerate(data) if x.t>=end)
    trace=data[a:b+1]
    rec=energy(trace,start,end,n,s.source)
    rec.update(start=start,end=end,seconds=end-start,units=n,peak_nvml_mib=max(x.memory_mib for x in trace),
               repeat=rep,window=kind,peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,**result)
    if kind=='native':
        rec['energy_j_per_read']=rec.pop('energy_j_per_tok')
        rec['reads_per_j']=rec.pop('energy_tok_per_j')
        rec.update(reads_s=n/(end-start),mean_read_ms=(end-start)*1000/n,output_tokens=0)
    else:
        rec.update(tok_s=n/(end-start))
    with gzip.open(WORK/f'{arm}-{kind}-{rep}.csv.gz','wt',newline='') as out:
        writer=csv.writer(out)
        writer.writerow(['arm','window','repeat',*Sample._fields])
        writer.writerows([arm,kind,rep,*r] for r in trace)
    return rec

def native(m,s,arm):
    p=read(ROOT/'eval_protocol.json')
    batch,=m.prepare_decisions(p['cases'][0]['request'],tokenizer=m._get_decision_tokenizer())
    expected=m.decide(**batch.model_inputs)[0].tolist()
    check(expected==read(HERE/f'{arm}-decisions.json')['rows'][0]['option_logits'],'native replay')
    n=4 if arm=='bf16' else 32
    def measure():
        for _ in range(n):
            actual=m.decide(**batch.model_inputs)[0].tolist()
            check(actual==expected,'decision repeat')
        return dict(input_tokens=batch.model_inputs['input_ids'].numel(),option_logits=expected)
    return timed(s,arm,'native',0,n,measure)

def greedy(m,ids,steps):
    x=torch.tensor([ids],device='cuda')
    torch.cuda.synchronize()
    start=time.monotonic()
    out=m.model(input_ids=x,use_cache=True)
    cache=out.cache
    def pick(h):
        z=m.lm_head(h[:,-1])
        check(torch.isfinite(z).all().item(),'finite decode')
        return int(z.argmax())
    first=pick(out.last_hidden_state)
    torch.cuda.synchronize()
    ttft_ms=(time.monotonic()-start)*1000
    def decode():
        item=first
        tokens=[]
        for _ in range(steps):
            h=m.model(input_ids=torch.tensor([[item]],device='cuda'),cache=cache,use_cache=True).last_hidden_state
            item=pick(h)
            tokens.append(item)
        check(cache.get_seq_length()==len(ids)+steps,'cache length')
        return dict(ttft_ms=ttft_ms,first_token=first,token_ids=tokens,distinct_ids=len(set(tokens)))
    return decode

def run(s,arm):
    m=model(arm)
    if arm=='bf16':
        teacher.stream(m,resident=8)
    ids=read(ROOT/'eval_protocol.json')['benchmark_ids']
    nd=native(m,s,arm)
    print(arm,'native',nd)
    torch.cuda.empty_cache()
    set_causal(m,True)
    greedy(m,ids,2 if arm=='bf16' else 8)()
    runs=[]
    for rep in range(1 if arm=='bf16' else 3):
        decode=greedy(m,ids,128)
        run=timed(s,arm,'decode',rep,128,decode)
        if runs: check(run['token_ids']==runs[0]['token_ids'] and run['first_token']==runs[0]['first_token'],'greedy repeat')
        runs.append(run)
        print(arm,rep,run['tok_s'],run['ttft_ms'],run['nvml_avg_power_w'],run['measured_hz'])
        del decode
    median={k:st.median(r[k] for r in runs) for k in ['tok_s','ttft_ms','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run']}
    result=dict(native=nd,runs=runs,median=median,backend={'bf16':'8 resident layers, 26 streamed, dense BF16','lut4':'fused Triton D64/H64 LUT4','rtn4':'Triton unpack then dense BF16'}[arm])
    save(HERE/f'{arm}-timing.json',result)
    print(median)
