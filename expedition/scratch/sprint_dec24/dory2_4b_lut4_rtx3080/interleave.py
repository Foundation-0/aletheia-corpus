"""Repeat the same cached decode workload, rotating the arm order and logging CPU contention."""
from common import *
import decode
import statistics
from launch import release

ORDERS=[['bf16','lut','ih4','protected','fused'],
        ['ih4','fused','bf16','lut','protected'],
        ['protected','fused','lut','ih4','bf16']]

def pressure():
    s=Path('/proc/pressure/cpu').read_text().splitlines()[0]
    return int(s.split('total=')[1])

def trial(s,arm,tok):
    model=load(arm)
    ids=decode.encode(tok,decode.timing)
    start=time.monotonic()
    p=pressure()
    record=decode.repeat(s,model,ids,128)
    record['cpu_pressure_pct_including_prefill']=100*(pressure()-p)*1.e-6/(time.monotonic()-start)
    original=read(f'decode-{arm}.json')
    record['tokens_identical_to_first_run']=record['tokens']==original['repeats'][0]['tokens']
    return record

def run(s,mode):
    results={a:dict(repeats=[],prompt=decode.timing) for a in ORDERS[0]}
    tok=tokenizer()
    for i,order in enumerate(ORDERS):
        for arm in order:
            print(i,arm)
            rec=trial(s,arm,tok)
            release()
            results[arm]['repeats'].append(rec)
            save('interleaved.partial.json',results)
    for data in results.values():
        records=data['repeats']
        data['summary']={k:statistics.median(r[k] for r in records) for k in
            ['tok_s','measured_hz','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run','cpu_pressure_pct_including_prefill']}
        for k in ['peak_allocated_mib','used_mib','gpu_temp_c']: data['summary'][k]=max(r[k] for r in records)
    save('interleaved.json',dict(orders=ORDERS,runs=results))
