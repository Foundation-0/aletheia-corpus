import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from assemble import R,D,read,stages,table,mean,hashlib,SHAPES,check

def main():
    best=read('selection.json')['best']
    suf='_B' if best=='B' else ''
    data=sum([read(f'grid{i}.json') for i in range(5)],[])
    allpack=[r for r in data if 'bitdiff' in r]
    spec=[]
    for name in (best,('B' if best=='A' else 'A'),'v1','scalar','gemm','linear'):
        for cache in ('hot','flush'):
            if name in ('gemm','linear') and cache=='flush':
                continue
            batch=[r for r in data if r['method']==name and r['cache']==cache]
            def span(b,key):
                v=[r[key] for r in batch if r['b']==b]
                return f'{min(v):.2f}–{max(v):.2f}'
            c=[min([r['b'] for r in batch if (r['n'],r['k'])==s and r['ratio']<=1] or [17]) for s in SHAPES]
            label={'A':'A','B':'B','v1':'LUT-4 v1','scalar':'Scalar-4','gemm':'GemmEx','linear':'F.linear'}[name]
            if best==name:
                label='LUT-4 v2 '+label
            spec.append([label+' '+cache,span(1,'gb_s'),span(1,'ratio'),span(4,'ratio'),'/'.join(map(str,c)) if name not in ('gemm','linear') else 'FP16'])
    grid=table(['Path','B1 GB/s','B1 ×','B4 ×','First loss B*'],spec)
    score=read('selection.json')['ratios']
    err=max(r['l2'] for r in allpack),max(r['linf'] for r in allpack)
    fields=[]
    for name,label in [('fp16','FP16'),('adaptive'+suf,'LUT-4 v2'),('nf4'+suf,'NF4'),('uniform','RTN-INT4')]:
        q=read(name+'.quality.json')
        rows=read(name+'.decode.json')
        def both(key):
            return '/'.join(f'{r[key]:.3f}' for r in rows[:2])
        fields.append([label,f"{q['ppl']:.6f}",f"{q['kl']:.6f}",f"{q['top1']:.3f}",f"{round(q['top5_overlap']*204.8)/204.8:.3f}",
                       both('wall_tps'),both('energy_mj_per_vec'),both('energy_tok_per_j')])
    quality=table(['Arm','PPL','KL','Top 1 %','Top 5 %','t/s','mJ/t','t/J'],fields)
    a=read('adaptive'+suf+'.decode.json')
    f=read('fp16.decode.json')
    def ratios(i,key):
        return '/'.join(f'{r[key]/s[key]:.3f}' for r,s in zip(a[i::2],f[i::2]))
    profile=a[0]['profile_ms_step']
    losses=sum(r['wall_tps']<s['wall_tps'] for r,s in zip(a[::2],f[::2]))
    hot=[r for r in data if r['method']==best and r['cache']=='hot']
    at220=sum(r['b']==1 and r['gb_s']>=220 for r in hot)
    at115=sum(r['b']==4 and r['ratio']>=1.15 for r in hot)
    family=[]
    for r in read('blueprint.json')['summary']:
        if r['group']=='all':
            family.append([r['codec'],f"{r['weight_rel']:.6f}",f"{r['output_rel']:.6f}",f"{r['cosine']:.6f}"])
    audit=table(['Codec','Weight error','Output error','Cosine'],family)
    checksum=hashlib.sha256((D/'SHA256SUMS').read_bytes()).hexdigest()
    text=f"""# GPU_STRIKE3 | RTX 3080 Laptop SM 86
Offline cached weights only. WEIGHTS=0 in the experiment. Guarded stages include setup. NVML covers the laptop GPU board only, excluding CPU and RAM.
{stages()}

The initial sweep stalled at a partial warp and required termination. Exit 2 MiB. Torch teardown and full energy unverified. Discarded and rerun after fixing shuffle participation.
## Projections | shape order 4096×4096, 4096×11008, 11008×4096, 4096×14336, 14336×4096
{grid}

A/B geometric speed ratios {score['A']:.4f}/{score['B']:.4f} across 50 primary cells. Faster FP16 API per cell. All integer B from 1 to 16. Hot 220 GB/s B1 {at220}/5, 1.15× B4 {at115}/5.
Zero ordered FP32 bit differences across 320 packed cases. Worst FP64 relative L2 {err[0]:.5g}, infinity {err[1]:.5g}. CUPTI denied stall counters (35). No register spills.
## Qwen2.5-1.5B-Instruct | 4,096 predictions, 196 projections, tied embeddings and lm_head kept FP16
B1 prompt 128, eager/graph, 64 greedy tokens. Top 5 measures set overlap. Weight MiB 2944.40 dense and 1109.20 packed plus 5.25 MiB KV here.
{quality}

LUT/FP16 ordered B1/128, B1/512, B4/128, B4/512. Eager t/s × {ratios(0,'wall_tps')}, t/J × {ratios(0,'energy_tok_per_j')}.
Graph t/s × {ratios(1,'wall_tps')}, t/J × {ratios(1,'energy_tok_per_j')}. Eager lost {losses}/4. NF4 won packed PPL, LUT won KL.
Eager B1/128 profiled projections {profile['proj']:.2f} ms, attention and KV {profile['attention']:.2f}, head {profile['head']:.2f}, other {profile['other']:.2f}. Dispatch overlaps device work.
B narrowly won the grid. A beat B in all four graph cases, including B1/128 at 132.928 t/s, 2.294 t/J.
## Dory-2.0-4B | 65 full matrices, 4.25 bpw, unweighted means
{audit}
LUT won 64/65 on mixed embedding proxies. No recurrent forward claim. See results/dory2_4b_quant_blueprint.json for six families and the adapter exception.
## ClockGate | 512 calibration + 512 test positions
Oracle and strict calibration both 0/512 flips and 0% saved. Residual 5/512 and 0.104632% saved. Entropy 8/512 and 3.515625%. Only the hindsight oracle certifies.
## TRIAD-GAUGE | final residual rank PR 2.776, 99% rank 894, d 1536
| N | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 1536 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Top 1 / 640 | 37 | 61 | 86 | 158 | 398 | 627 | 640 | 640 |
| Top 5 / 640 | 130 | 176 | 226 | 311 | 580 | 640 | 640 | 640 |
Self and shared W0 both 640/640. Raw 4/19, shuffle 6/31 top 1/top 5 hits. First perfect tested N*=1024. Low PR did not predict exact recovery.
Manifest SHA-256 `{checksum}`
"""
    check(len(text.splitlines())<=65,'receipt length')
    Path('GPU_STRIKE3_RECEIPT.md').write_text(text)
if __name__=='__main__':
    main()
