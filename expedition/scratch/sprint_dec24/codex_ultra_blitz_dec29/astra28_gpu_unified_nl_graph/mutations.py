"""Deterministic single-fault injections at validator inputs, after file hashing."""
from pathlib import Path
import sys
import os
from copy import deepcopy

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
os.chdir(ROOT)

import evidence as ev
from evidence import Invalid,check,SEEDS,DEPLOY
import prose
import reduction as red
import replay


class Campaign:
    def __init__(self):
        self.cases=[]
        self.survivors=[]

    def reject(self,label,fn,*args):
        try:
            fn(*args)
        except Invalid as exc:
            self.cases.append([label,str(exc)])
        else:
            self.survivors.append(label)

    def flip(self,label,original,mutant):
        check(original,'positive control '+label)
        if mutant is False:
            self.cases.append([label,'decision flipped'])
        else:
            self.survivors.append(label)

    def meters(self,seed):
        for kind in 'WJD':
            tag=next(f for f in Path('raw').glob(f'{kind}{seed}.*.run.json') if ev.read(f)['state']=='ok')
            power=ev.read(ev.read(tag)['tag']+'.power.json')
            trace=power['trace']
            times=[p[0] for p in trace]
            for k,m in power['meters'].items():
                label=f'{kind}{seed}/{k}/'
                n=m['tokens']//len(m['intervals'])
                args=(trace,times,n,kind=='D')
                ev.meter(m,*args)
                keys=['tokens','joules','energy_tok_per_j']
                if kind!='D':
                    keys+=['seconds','energy_j_per_tok','energy_wh_run','samples','nvml_avg_power_w']
                for field in keys:
                    changed={**m,field:m[field]+1}
                    self.reject(label+field,ev.meter,changed,*args)
                changed=deepcopy(m)
                a,b=changed['intervals'][0]
                b[0]=a[0]
                self.reject(label+'zero interval',ev.meter,changed,*args)
                changed=deepcopy(m)
                changed['intervals'][0][0][1]+=1000
                self.reject(label+'endpoint mW',ev.meter,changed,*args)

    def models(self,seed):
        j=ev.read(f'raw/J{seed}.json')
        e=ev.read(f'raw/E{seed}.json')
        for arm in 'ACR':
            label=f'{seed}/{arm}/'
            data=e['arms'][arm]
            r=data['phase']
            replay.phase(r,arm=='C')
            self.reject(label+'exact',replay.phase,{**r,'exact':r['exact']+1},arm=='C')
            self.reject(label+'truncated phase',replay.phase,{**r,'generated':r['generated']-1},arm=='C')
            modes=['both'] if arm=='C' else []
            ev.provenance(data['source'],j,arm,modes)
            self.reject(label+'identity',ev.provenance,{**data['source'],'core':'0'*64},j,arm,modes)
            train=j['arms'][arm]
            self.reject(label+'params',ev.training,{**train,'params':2240257},640,2240256)
            self.reject(label+'loss',ev.training,{**train,'losses':[0]+train['losses'][1:]},640,2240256)
            self.reject(label+'budget',ev.training,{**train,'losses':train['losses'][:-1]},640,2240256)

    def questions(self,seed,pool):
        n=ev.read(f'raw/N{seed}.json')
        for cell in n['cells']:
            t,s=cell['t'],cell['suite']
            name=f'{seed}/{t}/{s}/'
            x,g=next(prose.generate(seed,t,cell['d'],s,pool,1))
            r=cell['rows'][0]
            args=x,g,r['rng']
            replay.query(r,*args)
            for key,val in [('target','wrong'),('offset',-1),('pin','0'*64),('rng',-1),('gold',[])]:
                self.reject(name+key,replay.query,{**r,key:val},*args)
            for k in ['both','first','shuffle']:
                q=deepcopy(r)
                q['copy'][k]='Invalid'
                self.reject(name+'copy/'+k,replay.query,q,*args)
            q=deepcopy(r)
            q['events']['both'][0][2]=[3]
            self.reject(name+'relation',replay.query,q,*args)
            q=deepcopy(r)
            q['events']['both'][0][0]=t
            self.reject(name+'time',replay.query,q,*args)
            q=deepcopy(r)
            q['events']['both'][0][1]=''
            self.reject(name+'pointer',replay.query,q,*args)
            c=cell['cuts'][0]
            args=x,g['gold'],0
            ok=replay.cut(c,*args)
            self.reject(name+'unchanged suffix',replay.cut,{**c,'diff':0},*args)
            for k in ['graph','dense']:
                a=deepcopy(c)
                a[k]['hashes'][1]='0'*64
                self.flip(name+k+' sha',ok,replay.cut(a,*args))
                a=deepcopy(c)
                a[k]['max_abs']=1e-12
                self.flip(name+k+' logits',ok,replay.cut(a,*args))

    def decisions(self):
        a=dict(ms_step=10,tok_s=10,peak_mib=10,energy_tok_per_j=10,oom='')
        b=dict(ms_step=9,tok_s=11,peak_mib=9,energy_tok_per_j=11,oom='')
        p=dict(max_abs_loss=0,final_identical=True)
        for k in ['ms_step','peak_mib','energy_tok_per_j']:
            self.flip('G1/tie/'+k,red.g1(a,b,p),red.g1(a,{**b,k:10},p))
        for k in ['tok_s','peak_mib','energy_tok_per_j']:
            self.flip('G4/tie/'+k,red.g4(a,b),red.g4(a,{**b,k:10}))
        self.flip('G4/OOM',red.g4(a,b),red.g4(a,{**b,'oom':'capture'}))
        for k,v in [('max_abs_loss',1e-9),('final_identical',False)]:
            self.flip('G1/parity/'+k,red.g1(a,b,p),red.g1(a,b,{**p,k:v}))
        cell={DEPLOY:653,'A':192,'C':192,'shuffle':76}
        for k,v in [(DEPLOY,652),('A',193),('C',193),('shuffle',77)]:
            self.flip('G2/'+k,red.g2(cell),red.g2({**cell,k:v}))
        w={DEPLOY:1.005,'A':1.006,'C':1.0}
        ph={DEPLOY:256,'A':230,'R':230}
        for k in ['A','R']:
            self.flip('G3/'+k,red.g3(w,ph),red.g3(w,{**ph,k:231}))
        self.flip('G3/NLL',red.g3(w,ph),red.g3({**w,'A':1.005},ph))
        self.flip('G3/drift',red.g3(w,ph),red.g3({**w,'C':.9999},ph))
        for i,case in enumerate([(652,115,653),(653,116,653),(653,115,652)]):
            self.flip(f'G5/{i}',red.g5(653,115,653),red.g5(*case))


def run():
    suite=Campaign()
    pool=prose.pool(ev.plan_and_text()[1])
    for seed in SEEDS:
        suite.meters(seed)
        suite.models(seed)
        suite.questions(seed,pool)
    suite.decisions()
    labels=[r[0] for r in suite.cases]+suite.survivors
    check(len(set(labels))==len(labels),'mutation ids')
    return dict(attempted=len(labels),killed=len(suite.cases),survivors=suite.survivors,
                kill_rate=len(suite.cases)/len(labels),cases=suite.cases)


if __name__=='__main__':
    result=run()
    print({k:v for k,v in result.items() if k!='cases'})
    check(result['attempted']>=250 and not result['survivors'],'surviving mutations')
    check(red.serialize(result)==Path('MUTATIONS.json').read_bytes(),'campaign receipt')
