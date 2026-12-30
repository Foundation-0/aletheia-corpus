"""Negative controls for the actual predicates. No file or manifest edits."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from collections import Counter
import json
import verify_audit as audit
from replay import Invalid,read,equal,need,identical
from metrics import (measure,train_win,decode_win,wiki_win,phase_win,graph_win,
                     first_suffix)

def exercise():
    killed={}
    survivors=[]
    def attack(kind,label,validator,*args):
        key=kind+'/'+label
        need(key not in killed and key not in survivors,'duplicate mutation')
        try:
            validator(*args)
        except Invalid as err:
            killed[key]=str(err)
        else:
            survivors.append(key)
    def flip(label,fn,control,mutated):
        original=fn(*control)
        attack('gate_decision',label,equal,fn(*mutated),original,'changed decision')

    for p in sorted(Path('raw').glob('*.run.json')):
        meta=read(p)
        if meta['state']!='ok':
            continue
        tag=meta['tag']
        post=list(map(int,Path(tag+'.post_mib').read_text().split()))
        audit.clean(meta,post)
        for field,bad in [('cleanup_bytes',1),('sealed',meta['started']),('guarded',False)]:
            attack('structural',tag+'/'+field,audit.clean,{**meta,field:bad},post)
        attack('structural',tag+'/residual',audit.clean,meta,post[:2]+[50])
        log=read(tag+'.power.json')
        trace=log['trace']
        times=[r[0] for r in trace]
        for k,m in log['meters'].items():
            decode=tag.startswith('raw/D')
            n=32*int(k.split('/')[1]) if decode else 8192*{'W':128,'P':512,'Q':256}[p.name[0]]
            measure(trace,times,m,n,decode)
            for field in ('joules','energy_tok_per_j'):
                attack('mathematical',tag+'/'+k+'/'+field,measure,trace,times,
                       {**m,field:m[field]*1.01},n,decode)
    for seed in audit.PLAN['seeds']:
        for cell in read(f'raw/Q{seed}.json')['cells']:
            checks=cell['causal']
            need(identical(checks),'causality control')
            for i,k in enumerate(['dense','augmented','routes','max_error']):
                probe=checks[i]
                if k=='max_error':
                    value=1e-8
                elif k=='routes':
                    value=[probe[k][0],(probe[k][1]+1)%256]
                else:
                    value=[probe[k][0],'0'*64]
                changed=checks.copy()
                changed[i]={**probe,k:value}
                flip(f"causality/{seed}/{cell['t']}/{cell['h']}/{k}",identical,(checks,),(changed,))
        for row in read(f'raw/D{seed}.json')['cells']:
            if not audit.serving(row):
                continue
            label=f"{seed}/{row['arm']}/{row['batch']}"
            attack('consistency',label+'/stream',audit.serving,{**row,'warm':'f'*64})
            attack('consistency',label+'/cache',audit.serving,{**row,'cache':row['cache']+1})
    # Boundary fixtures are independent of achieved performance. Only changed
    # decisions count here. No serialization, hashes or table comparison.
    a=dict(ms_step=32,peak_mib=340,energy_tok_per_j=3500)
    b=dict(ms_step=31,peak_mib=339,energy_tok_per_j=3501)
    need(train_win(a,b),'training control')
    for field,value in [('ms_step',32),('peak_mib',339.5),('energy_tok_per_j',3500)]:
        flip('train/'+field,train_win,(a,b),(a,{**b,field:value}))
    flip('train/paired_peak',train_win,(a,b),({**a,'peak_mib':339},b))
    for i in range(6):
        wins={k:k>=i for k in range(6)}
        equal(first_suffix(wins),i,'suffix control')
        for k in range(i,6):
            flip(f'suffix/{i}/{k}',first_suffix,(wins,),({**wins,k:False},))
    a=dict(ms_tok=3,peak_mib=90,energy_tok_per_j=50)
    b=dict(ms_tok=2,peak_mib=80,energy_tok_per_j=60)
    for key in a:
        flip('decode/'+key,decode_win,(a,b),(a,{**b,key:a[key]}))
    for h in (1,2,3):
        row={'hops':h,'C+G':90,'C+G_scrambled':5,'n':100,'causal':True}
        need(graph_win(row),'graph boundary')
        for field,val in [('C+G_scrambled',6),('causal',False)]+([('C+G',89)] if h<3 else []):
            flip(f'graph/{h}/{field}',graph_win,(row,),({**row,field:val},))
    row={'A':2.4,'C':2.,'C+G':2.005}
    need(wiki_win(row),'wiki boundary')
    for k,v in [('C+G',2.005001),('A',2.005)]:
        flip('wiki/'+k,wiki_win,(row,),({**row,k:v},))
    row={'C':200,'A':0,'R':100,'C+G':200}
    need(phase_win(row),'phase boundary')
    for k,v in [('C+G',199),('A',200),('R',200)]:
        flip('phase/'+k,phase_win,(row,),({**row,k:v},))
    counts=dict(Counter(k.split('/')[0] for k in killed))
    return dict(counts=counts,killed=len(killed),survivors=survivors,cases=killed)

if __name__=='__main__':
    report=exercise()
    Path('MUTATIONS.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(report['counts'],report['killed'],'kills',len(report['survivors']),'survivors')
    need(report['killed']>=250 and not report['survivors'],'mutations')
