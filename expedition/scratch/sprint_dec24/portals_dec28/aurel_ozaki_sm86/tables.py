import csv, json,statistics as s
from pathlib import Path
D=Path('deliverable')
def rows(key):
    return [json.loads(l) for l in (D/(key+'.jsonl')).read_text().splitlines()]
def med(v,k):
    return s.median(x[k] for x in v)
def table(header,vs):
    print('| '+' | '.join(header.split())+' |')
    print('|'+'---|'*len(header.split()))
    for row in vs:
        print('| '+' | '.join(map(str,row))+' |')
    print()
def csvfile(name,data):
    with (D/(name+'.csv')).open('w') as f:
        w=csv.DictWriter(f,fieldnames=[k for k in data[0] if k!='samples'],extrasaction='ignore',lineterminator='\n')
        w.writeheader()
        w.writerows(data)
info,*g=rows('bench')
csvfile('bench',g)
names=['SGEMM','TF32','HalfFloat','HGEMM','Oz2','Oz3','Oz3Long']
print('## GEMM\n')
print('Each column reports median wall time in microseconds over four shapes and two input distributions at the given batch. The last columns give the largest relative L2 error and the largest distance in FP32 representable steps over all 40 cells per method.\n')
table('Method M1 M8 M16 M64 M256 L2_max ULP_max',
      [[a]+[f"{med([r for r in g if r['method']==a and r['m']==m],'us'):.2f}" for m in (1,8,16,64,256)]+[f"{max(r['l2'] for r in g if r['method']==a):.6g}",max(r['max_ulp'] for r in g if r['method']==a)] for a in names])
print('The next table gives the heavy input at N=1536, K=8960. Energy is for the whole timing interval. Rates count only useful work. All individual measurements are in bench.csv and the intervals are in bench.jsonl.\n')
table('M Method µs TFLOP/s W J GFLOP/J L2 ULP',
      [[r['m'],r['method']]+[f"{r[k]:.4f}" for k in ('us','tflops','nvml_avg_power_w','energy_j','gflop_j')]+[f"{r['l2']:.6g}",r['max_ulp']] for r in sorted(g,key=lambda r:(r['m'],names.index(r['method']))) if r['n']==1536 and r['kind']=='heavy'])
if (D/'real.jsonl').exists():
    real=rows('real')
    csvfile('real',real)
    print('Qwen layer 12 down projection uses the first 256 captured rows. Both inputs started in half precision. Both low planes contain only zeros. The table gives worst errors over the five batch sizes. See real.csv for the timing and energy of every cell.\n')
    table('Method L2_max ULP_max',[[a,f"{max(r['l2'] for r in real if r['method']==a):.6g}",max(r['max_ulp'] for r in real if r['method']==a)] for a in names])
if (D/'transfer.jsonl').exists():
    g=rows('transfer')
    print('## Four-bit transfer\n')
    print('Qwen scores use 4,096 predictions. Additions count FP16 values and int32 output indices. Decode figures are medians of three windows of fixed-position graph replay.\n')
    t=[]
    for r in g:
        if 'ppl' in r:
            arm=r['arm']
            v=[q for q in g if 'trial' in q and q['arm']==arm]
            t.append([arm,f"{r['ppl']:.7f}",f"{r['kl']:.8f}",r['extra']]+([f'{med(v,k):.4f}' for k in ['us','nvml_avg_power_w','energy_j','tok_j']] if v else ['n/a']*4))
    table('Arm PPL KL Added_B µs W J tok/J',t)
    print('Relative L2 on the layer 12 projection and two matched shapes. Top selects the 2% of output rows with largest single absolute weight, independently of the two selection scores.\n')
    table('Input Arm Weights Outputs Top',[[r['kind'],r['arm']]+[f"{r[k]:.7f}" for k in ['weight_l2','output_l2','top_l2']] for r in g if 'kind' in r])
if (D/'dory.jsonl').exists():
    g=rows('dory')
    print('Dory layer 1 down projection, 256 Gaussian vectors with real weights. Median of three windows. The isolated call includes Python and device launches.\n')
    table('M Method Added_B L2 µs W J GFLOP/J',[[m,a,v[0]['extra'],f"{v[0]['l2']:.7f}"]+[f"{med(v,k):.4f}" for k in ['us','nvml_avg_power_w','energy_j','gflop_j']] for m in (1,8) for a in ('turbo','tail','norm') for v in [[r for r in g if r['m']==m and r['arm']==a]]])
print('## Spatial ablation\n')
g=rows('wave')
table('Arm Bytes Seed11_% Seed22_% Seed33_% Mean_% BCE',[[a,v[0]['bytes']]+[f"{r['accuracy']*100:.4f}" for r in v]+[f"{100*s.mean(r['accuracy'] for r in v):.4f}",f"{s.mean(r['bce'] for r in v):.5f}"] for a in ('damped','dense','undamped','permuted') for v in [[r for r in g if r['arm']==a]]])
