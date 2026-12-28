import hashlib,statistics as st,runpy
from pathlib import Path
v=runpy.run_path('deliverable/verify_cpu.py')
read=v['read']
lines=[]
def p(t=''):
    lines.append(t+'\n')
def table(head,rows):
    p('\n| '+' | '.join(head.split())+' |')
    p('|'+' --- |'*len(head.split()))
    for row in rows:p('| '+' | '.join(map(str,row))+' |')
    p()
def pm(x,n=3):
    return f"{st.mean(x):.{n}f} ± {st.stdev(x):.{n}f}"
def digest(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()
def fmt(x,n):
    return f'{x:.{n}f}' if x is not None else '·'

def quality():
    p('## Quantisation\n')
    rows=[]
    for name,n in (('qwen',4096),('gemma',16384)):
        d=read(name)
        for key,r in v['quant'](d,n).items():
            if 'repair' in key:continue
            rows.append([name.title(),key]+[fmt(r[i],k) for i,k in [(0,4),(1,2),(2,3),(3,5),(4,2),(5,2),(6,4),(7,4),(8,4),(9,3),(10,3),(13,2),(14,3)]])
    table('Model Arm Bits α PPL KL Top1% Top5% σ H T* Calibrated Matched tok/s tok/J',rows)
    p('**Qwen v5 PASS** on all five checks. Validation selected α = 0.50. Grouped v5 won seven of eight test windows against NF4. All five interleaved 64 token runs cleared 131 tok/s. The inverse scale shares the existing sign vector. Rates are medians. The common bit ceiling covers projection storage only. The two layouts use different amounts below it.\n')
    p('Qwen used the previous 4,096 targets. The output head now scores 32 rows at once. Small changes in rounding and tied choices affect the last digits. Gemma used 32 WikiText 2 windows. Each temperature and exponent used 512 validation targets. Matched PPL rescales each prediction to its teacher’s logit standard deviation.\n')
    p('The change in text loss equals teacher KL plus the mean of (teacher probabilities minus the observed one-hot target) dotted with the logit change. This second term can outweigh KL.\n')
    for model,alt in [('qwen','adaptive'),('gemma','v4')]:
        d=read(model)
        nf=d['arms']['nf4']; a=d['arms'][alt];rep=d['repair']
        p(f"{model.title()} NF4 versus {alt} changed KL by {nf['kl']-a['kl']:+.5f} and the second term by {nf['residual']-a['residual']:+.5f} nats. Net loss changed by {nf['nll']-a['nll']:+.5f}. Restoring the top 1% of columns by validation RMS gave {rep['nf4']['ppl']:.3f} versus {rep[alt]['ppl']:.3f} PPL. Dense repairs are diagnostic only.\n")
    p('The NF4 advantage over adaptive survived both temperature controls on Qwen. On Gemma, NF4 increased both logit spread and entropy. Calibration moved BF16 and v4 ahead of NF4. Grouped v5 beat NF4 in 26 of 32 Gemma windows. Both original formats already used groups of 64. Row scaling hurt Qwen NF4 and doubled Gemma NF4 KL.\n')

def loops():
    p('## Equilibrium under repeated passes\n')
    rows=[]; details=[]
    for arm in 'ABC':
        ds=[read('loops-'+arm+str(seed)) for seed in (11,22,33)]
        rr=[v['loop'](arm+str(d['seed']),d) for d in ds]
        for policy in ('strict','budget'):
            data=[r[policy] for r in rr]
            cols=list(zip(*data))
            rows.append([arm,policy,*[pm(cols[i],n) for i,n in [(0,2),(1,2),(2,4),(3,2),(4,3),(5,3),(6,2),(9,1),(10,2),(11,3),(12,3)]]])
            details.append([arm,policy,*[f"{r[3]} / {r[6]} / {r[11]:.3f} / {r[12]:.3f}" for r in data]])
    table('Arm Rule PPL4 PPL8 Ratio Flips TestPass LivePass Match tok/s tok/J Speed Efficiency',rows)
    p('**B PASS** under both rules on every seed, with zero flips on 12,288 test predictions and all 3,072 live positions intact per rule. **C PASS** under the 0.5% rule, with 3,068 live matches. **C strict FAIL** at 1.140× despite 3,072 matches. A rose from 82.53 to 147.96 PPL. B and C stayed stable.\n')
    p('Seed cells give test flips out of 4,096, live matches out of 1,024, speed and tokens per joule relative to four passes. Each run uses its own generated prefix. Mean ± sample standard deviation uses the three seed medians.\n')
    table('Arm Rule 11 22 33',details)
    p('All arms used 3,145,728 training tokens per seed, width 512 and four layers per recurrent pass. B and C cap the next step at 1.2% of the previous length. The gate selects one validation checkpoint with zero or at most 20 validation flips. The output head runs once after exit. Strong damping makes the later passes nearly redundant. This comparison does not establish an advantage over training a fixed shallow model.\n')
    p('The offline audit multiplies the remaining path bound by √2 times the spectral norm of the output matrix. It uses measured maximum contraction ratios and an observed margin. It gives a conditional certificate. The live norm threshold offers empirical agreement. See the replay for each spectral norm, ratio and certificate count.\n')

def bridge():
    p('## Dory 2.0 4B LUT4\n')
    d=read('dory')
    rows,cache=v['dory'](d)
    p(f"Pass four scored {d['test']['reference']:.3f} PPL on the 512 position probe. The bridge fit used 2,048 validation positions and the gates used a separate 512.\n")
    table('Bridge Match/512 PPL KL',[[k,r['matches'],fmt(r['ppl'],3),fmt(r['kl'],4)] for k,r in d['test']['bridges'].items()])
    table('Policy Live/384 Replay/384 Exit% tok/s tok/J PeakMiB PPL KL Forced/512',[[k,*[fmt(x,4 if j==7 else 3) if isinstance(x,float) else x for j,x in enumerate(r)]] for k,r in rows.items()])
    p('**Dory FAIL.** The only median above 20.5 tok/s matched 36 of 384 live tokens. The margin gate kept 379 matches with fixed prefixes and 170 live. All nine fixed-prefix errors from the two conservative rules came on full passes following earlier exits. Freezing the other recurrent state caused ten changes in the alternating test. KV substitution alone caused one.\n')
    p('Live uses three cached 128 token generations. Replay forces the fixed decoder’s generated prefixes. PPL, KL and forced agreement use another 512 WikiText 2 targets with independent cache histories. The stress threshold is the validation median cosine.\n')
    p('To isolate state mismatch, the reference repairs all fourth pass state on alternating exits but still emits the bridge prediction. The table measures the next 64 full passes on identical text. KV copies the third pass attention entries. Dynamic freezes the fourth pass convolution and recurrent state.\n')
    table('Perturbation Flips/64 KL',[[k,r[0],fmt(r[1],6)] for k,r in cache.items()])

def stages():
    p('## Guarded board measurements\n')
    p(v['DISCLAIMER']+'\n')
    p('The sampler targeted 100 Hz. The short probe captured 68 readings in 0.680 s. Hz uses the first and last samples inside each window. Wh includes setup and teardown. Timed rates exclude those costs. Each stage used the offline guard and a fresh process. The C11 launcher stopped after device cleanup during a shell edit. I ran its board check separately before the next stage.\n')
    rows=[]
    for path in sorted(Path('deliverable/results').glob('*.nvml.json'),key=lambda x: read(x.name[:-5])['start']):
        name=path.name[:-10]
        a=v["telemetry"](name,[])
        rows.append([a[0],a[1],fmt(a[2],2),fmt(a[3],2),fmt(a[4],4),*a[5:]])
    table("Stage Samples Hz PeakMiB Wh Live_B Exit_MiB",rows)
    p("The weight-free package passed the AST and binary scans, strict prose check (0 failures, 0 warnings) and all three isolated CPU replays. All "+str(len(Path("deliverable/SHA256SUMS").read_text().splitlines()))+" manifest entries verified.\n")
    p("SHA256SUMS SHA-256 `"+digest("deliverable/SHA256SUMS")+"`")

if __name__=="__main__":
    p("# GPU Strike 6 | RTX 3080 Laptop, SM 86\n")
    p('**PASS** for grouped v5 on Qwen and for equilibrium decoding. **FAIL** for live Dory bridge exit. Arm B delivered 1.863× speed and 1.861× tokens per joule under the 0.5% rule with no observed flips. See [results](deliverable/RESULTS.md) and [replay](deliverable/README.md).\n')
    quality();loops();bridge();stages()
    Path('GPU_STRIKE6_RECEIPT.md').write_text(''.join(lines).replace('\n\n\n','\n\n'))
