from common import *
import statistics
from launch import release
from teacher import checked
from telemetry import energy,Sample
from protocol import repeated
import gemma4_lut4 as v3
def decode(model,p,s,tok,capture,backend):
    ids=p['benchmark_ids']
    capacity=len(ids)+128
    expected=[]
    if capture:
        eager=backend.ShortDecoder(model,capacity)
        t=int(checked(eager.prefill(ids)).argmax())
        eager_first=t
        for _ in range(128):
            v=checked(eager.step(t))
            t=int(v.argmax())
            expected.append(v.cpu())
        del eager,v
    decoder=backend.ShortDecoder(model,capacity,capture)
    t=int(checked(decoder.prefill(ids)).argmax())
    first=t
    if capture: check(first==eager_first,'prefill')
    tokens=[]
    torch.cuda.synchronize()
    setup_peak=torch.cuda.max_memory_allocated()/2**20
    torch.cuda.reset_peak_memory_stats()
    start=time.monotonic()
    for i in range(128):
        t=int(checked(decoder.step(t)).argmax())
        tokens.append(t)
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    trace=tuple(s.samples)
    lo=max(i for i,x in enumerate(trace) if x.t<=start)
    hi=next(i for i,x in enumerate(trace) if x.t>=end)
    trace=trace[lo:hi+1]
    report=energy(trace,start,end,128,s.source)
    report.update(setup_peak_mib=setup_peak,window='128 M=1 greedy steps after prefill and first output, CPU PLE, full capped head, finite check and argmax, fixed length',
                  start=start,end=end,seconds=end-start,tok_s=128/(end-start),peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
                  peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,peak_nvml_mib=max(x.memory_mib for x in trace),
                  trace_columns=Sample._fields,trace=trace,token_ids=tokens,first_token=first,graph=capture,
                  triple_repeat=repeated([first]+tokens))
    if capture:
        check(tokens==[int(v.argmax()) for v in expected],'graph tokens')
        del decoder
        verify=backend.ShortDecoder(model,capacity,True)
        verify.prefill(ids)
        for i,tokid in enumerate([first]+tokens[:-1]):
            check(torch.equal(verify.step(tokid).cpu(),expected[i]),f'graph logits {i}')
        report['graph_exact_logits_steps']=128
    return report

def trial(s,arm,tok):
    torch.cuda.reset_peak_memory_stats()
    m=load_model(arm)
    backend=rt if arm=='ih4' else v3
    result=decode(m,P,s,tok,True,backend)
    if arm=='ih4':
        check(result['token_ids']==PRIOR['ih4']['decode']['token_ids'],'v2 decode tokens')
    return result

def run(s,mode):
    tok=tokenizer()
    arms=['ih4','A','B']
    orders=[arms[i:]+arms[:i] for i in range(3)]
    results={name:dict(repeats=[]) for name in arms}
    for i,order in enumerate(orders):
        for arm in order:
            print(i,arm)
            rec=trial(s,arm,tok)
            release()
            print(arm,rec['tok_s'],rec['energy_j_per_tok'],rec['peak_nvml_mib'],rec['measured_hz'])
            trials=results[arm]['repeats']
            if trials: check(trials[0]['token_ids']==rec['token_ids'],'repeat tokens')
            trials.append(rec)
            save('interleaved.partial.json',results)
    for data in results.values():
        runs=data['repeats']
        summary={k:statistics.median(r[k] for r in runs) for k in
            ['tok_s','measured_hz','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run']}
        for k in ['peak_allocated_mib','peak_reserved_mib','peak_nvml_mib','gpu_temp_c','setup_peak_mib']:
            summary[k]=max(r[k] for r in runs)
        data['summary']=summary
        print(summary)
    save('interleaved.json',dict(orders=orders,runs=results))
