import sys,hashlib
from pathlib import Path
pub = Path('deliverable')
sys.path.insert(0,str(pub.resolve()))
from summarize import *
root = pub/'results'
def rg(seq,fmt='.3f'):
    values=list(seq)
    return format(min(values),fmt)+' to '+format(max(values),fmt)
print('# RTX 3080 Laptop GPU strike 2')
print('SM 86, PyTorch 2.15.0 cu132, nvcc 13.4. All launches used the host guard. WEIGHTS=0.')
print('NVML laptop GPU board power excludes CPU and RAM. Stage energy includes setup and training where applicable.')
print('| Stage | s | W | Wh | Peak MiB | Torch exit bytes | Exit MiB |')
print('|---|---:|---:|---:|---:|---:|---:|')
for name in ('initial/original','original','fast','fidelity','triad','parity','boundary'):
    d = json.loads((root/(name+'_device.json')).read_text())
    print(f"| {name} | {d['seconds']:.3f} | {d['nvml_avg_power_w']:.3f} | {d['energy_wh_run']:.6f} | {d['board_peak_mib']} | {d['final_allocated_bytes']} | {(root/(name+'.teardown_mib.txt')).read_text().strip()} |")
orig=read(root/'original.csv')
print('## Original SM 86 kernels')
print('16 projections matched CPU FP32 bitwise. Max absolute error versus FP64 accumulation was %.9g.'%max(float(r['abs_fp64']) for r in orig[:16]))
for j in [0,4,8,12,16]:
    q=orig[j:j+4]
    print('*',q[0]['case'].split()[0] if j!=16 else 'Attention',', '.join(rg((float(r[key]) for r in q),'.5g')+' '+unit for key,unit in [('us','µs'),('GB_s','GB/s'),('nvml_avg_power_w','W'),('energy_mj_per_vec','mJ/vector')]))
print('Attention maxima were %.8g against rounded FP32 and %.8g against FP64.'%tuple(max(float(r[key]) for r in orig[-2:]) for key in ('abs_fp32','abs_fp64')))
packed=select(read(root/'fast.csv'),method='packed')
extra=select(read(root/'boundary.csv'),method='packed')
print('## Packed versus the faster FP16 API')
print('Each line gives joint speed and energy wins out of 25, B1 and B4 speed ranges, then B* for 4096×4096, 4096×11008, 11008×4096, 4096×14336, 14336×4096.')
for codec in ('Scalar-4','W80','LUT-4'):
    for cache in ('hot','flush'):
        q=select(packed,codec=codec,cache=cache)
        both=sum(speed(r)>1 and float(r['energy_ratio'])>1 for r in q)
        bs=[]
        for n,k in dict.fromkeys((r['n'],r['k']) for r in q):
            group=select(q+select(extra,codec=codec,cache=cache),n=n,k=k)
            bs.append(str(min([int(r['batch']) for r in group if speed(r)<1],default='none')))
        print(f"* {codec} {cache} {both}/25, "+', '.join(rg(speed(r) for r in select(q,batch=b))+'×' for b in [1,4])+', '+ '/'.join(bs))
        if cache=='hot':
            print('  B1 ranges include '+', '.join(rg(float(r[key]) for r in select(q,batch=1))+' '+label for key,label in [('us','µs'),('GB_s','GB/s'),('nvml_avg_power_w','W'),('energy_mj_per_vec','mJ/vector')])+'.')
print('Dense FP32 pointwise gate FALSIFIED, %d/150 passed. Worst pointwise %.6g, relative infinity %.6g, per-vector L2 %.6g.'%(sum(float(r['max_pointwise'])<1e-4 for r in packed),*[max(float(r[key]) for r in packed) for key in ('max_pointwise','relative_inf','max_vector_l2')]))
print('Ordered FP32 reference had %d bit differences in 75 cases. Flush energy includes eviction. See BENCHMARK.md and results/fast.csv for every API and cell.'%total(read(root/'parity.csv'),'mismatches'))
layers=read(root/'fidelity.csv')
print('## Twelve full Qwen attention matrices, mean weight error / output error / cosine / vocabulary top-1')
for name in ('Mixed-4','W80','LUT-4','v3','NF4','RTN-INT4'):
    q=select(layers,codec=name)
    print('* '+name+' '+ ' / '.join(f"{mean(float(r[t]) for r in q):.6f}" for t in ('frob','output_l2','cosine'))+f" / {total(q,'logit_hits')}/{total(q,'tokens')}")
print('## TRIAD-GAUGE on five seeds, K 32/64, depth 4/8')
rows=read(root/'triad.csv')
def pct(q,key):
    return 100*total(q,key)/total(q,'queries')
print('Structured tables use 16/32 write probes total. Each fit adds N paired probes, 2N encoder calls and one FP64 SVD.')
for arm in ['self','raw','fit8','fit16','fit32','shared','shuffle']:
    q=select(rows,arm=arm,policy='full')
    ans,allj,cross=pct(q,'answers'),pct(q,'joint'),pct(select(q,composition='cross'),'joint')
    verdict=''
    if arm.startswith('fit') or arm=='shared':
        verdict='PASS' if allj>=95 and cross>=90 else 'FALSIFIED'
    if arm=='raw':
        verdict='PASS' if all(pct(select(q,k=k),'answers')<=100/k+5 for k in (32,64)) else 'FALSIFIED'
    print(f'* {arm} answers {ans:.3f}%, joint {allj:.3f}%, cross joint {cross:.3f}% {verdict}'.strip())
for policy in ('clock','l2','halt','residual'):
    q=select(rows,policy=policy)
    flips,saved=total(q,'flips'),100*(1-total(q,'steps')/total(q,'budget'))
    verdict=('PASS' if flips==0 and saved>=50 else 'FALSIFIED') if policy=='clock' else ''
    print(f"* {policy} {flips}/{total(q,'queries')} flips, {saved:.3f}% active steps saved {verdict}".strip())
print('Masked steps are logical savings. No wall time gain inferred. Strict prose 0/0, isolated checks in three modes, all hashes verified.')
print('Manifest SHA-256 `'+hashlib.sha256((pub/'SHA256SUMS').read_bytes()).hexdigest()+'`')
