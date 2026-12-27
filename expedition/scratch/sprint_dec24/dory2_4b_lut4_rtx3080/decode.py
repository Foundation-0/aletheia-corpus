from common import *
from telemetry import energy
import statistics as stats
prompts={
 'arithmetic':'The sum of 17 and 25 is',
 'python':'def square(x):\n    """Return x squared."""\n    return',
 'science':'A sealed syringe contains a fixed amount of ideal gas. If the volume is halved at constant temperature, the pressure',
 'prose':'When Mira returned to the lighthouse at dawn,'}
timing='In the first chapter of the history of astronomy, we learn that'
def forward(m,ids,cache):
    out=m(input_ids=ids,past_key_values=cache,use_cache=True,kv_cache_mode='per_loop',num_loops=4,logits_to_keep=1)
    logits=out.logits[0,-1]
    check(torch.isfinite(logits).all().item(),'invalid logits')
    return logits.argmax().reshape(1,1),out.past_key_values
def encode(tok,p):
    return torch.tensor([[1]+tok.encode(p,add_special_tokens=False).ids],device='cuda')
def repeat(s,m,ids,n):
    x,cache=forward(m,ids,None)
    for _ in range(8): x,cache=forward(m,x,cache)
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(0)
    tokens=[]
    start=time.monotonic()
    for _ in range(n):
        x,cache=forward(m,x,cache)
        tokens.append(x)
    torch.cuda.synchronize()
    end=time.monotonic()
    peak=torch.cuda.max_memory_allocated()/2**20
    s.through(end)
    samples=list(s.samples)
    data=energy(samples,start,end,n,s.source)
    data.update(seconds=end-start,tok_s=n/(end-start),start=start,end=end,
        peak_allocated_mib=peak,used_mib=max(a.memory_mib for a in samples if start<=a.t<=end),
        tokens=torch.cat(tokens).view(-1).tolist())
    print(n,'greedy',data['tok_s'],data['energy_j_per_tok'],data['measured_hz'],peak,data['used_mib'])
    return data
def sanity(m,tok):
    suite={}
    for key,prompt in prompts.items():
        ids=encode(tok,prompt)
        past=None
        ids_out=[]
        for i in range(48):
            ids,past=forward(m,ids,past)
            t=ids.item()
            if t in (2,11): break
            ids_out.append(t)
        text=tok.decode(ids_out,skip_special_tokens=False)
        rep=[(j,w) for j in range(len(ids_out)) for w in range(1,17) if j+w*3<=len(ids_out) and ids_out[j:j+w]*3==ids_out[j:j+3*w]]
        suite[key]=dict(prompt=prompt,completion=text,ids=ids_out,triple_repeats=rep,replacement_character='\ufffd' in text)
        print(key,repr(text))
    return suite
def run(s,arm):
    tok=tokenizer()
    m=load(arm)
    ids=encode(tok,timing)
    records=[]
    for i in range(3):
        records.append(repeat(s,m,ids,128))
        save('decode-'+arm+'.partial.json',records)
    median={k:stats.median(row[k] for row in records) for k in ['tok_s','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run','measured_hz']}
    for k in ['peak_allocated_mib','used_mib','gpu_temp_c']: median[k]=max(row[k] for row in records)
    save('decode-'+arm+'.json',dict(prompt=timing,repeats=records,summary=median,
         same_trajectory=all(r['tokens']==records[0]['tokens'] for r in records),sanity=sanity(m,tok)))
