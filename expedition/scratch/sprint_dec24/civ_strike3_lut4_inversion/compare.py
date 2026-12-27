"""Print compact tables for the report, including signed, paired factorial contrasts."""
import csv,math,statistics,itertools
import report

def printer():
    report.stats()
    data=list(csv.DictReader(open('factorial.csv')))
    bench=list(csv.DictReader(open('bench.csv')))
    drift=list(csv.DictReader(open('layers.csv')))
    dd={(a['model'],a['arm']):a for a in data}
    terms=[''.join(v) for v in itertools.product('HD','IL','RL')]
    for arm in terms+['HL3','DL3','HIM','HIG','DLG','DLM','DLX']:
        parts=[arm]
        for t in ['spark','gemma']:
            if (t,arm) not in dd: continue
            v=dd[t,arm]
            vals=[float(v[k]) for k in ['sqnr_dB','relative','gain','ppl','kl','top','wt']]
            a,b,c,d,e,f,g=vals
            parts.append(f'{a:.3f} / {100*b:.2f} / {100*c:+.3f} / {d:.2f} / {e:.4f} / {f:.1f} / {g:.2f}')
        print('|'+'|'.join(parts)+'|')
    for r in bench:
        s=r['model']
        x=[float(r[k]) for k in ('tok_s','peak_MiB','power_W','J_tok','ppl','chat','wt','kl','top')]
        t,m,w,j,p,c,u,k,a=x
        print(f"|{s} {r['codec']}|{t:.2f}|{m:.0f}|{w:.2f}|{j:.3f}|{p:.2f} / {c:.2f} / {u:.2f}|{k:.4f}|{a:.1f}|{r['passes']}|")
    effects=[]
    for tag in ['spark','gemma']:
        for arm in ['HIR','HIG','DL3','HL3','DLR','DLX']:
            if (tag,arm) not in dd: continue
            layers=[a for a in drift if a['model']==tag and a['arm']==arm]
            print(tag,arm,'gain product',math.prod(1+float(a['gain']) for a in layers),'last residual',layers[-1]['residual_norm_ratio'])
        if not all((tag,arm) in dd for arm in terms): continue
        for mask in range(1,8):
            def sign(arm):
                return math.prod(1 if arm[i]=='DLL'[i] else -1 for i in range(3) if (1<<i)&mask)
            row=dict(model=tag,effect='×'.join(['D-H','S63-IH','LS-RMS'][i] for i in range(3) if (1<<i)&mask))
            for k in ('sqnr_dB','relative','gain','ppl','kl','top','wt','wt_kl','chat'):
                trans=math.log if k in ('ppl','wt','chat') else float
                row['log_'+k if trans==math.log else k]=sum(sign(arm)*trans(float(dd[tag,arm][k])) for arm in terms)/4
            effects.append(row)
    if effects: report.dump('effects.csv',effects)
if __name__=='__main__': printer()
