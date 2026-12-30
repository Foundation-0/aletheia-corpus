"""Deterministic single-fault campaign. Only explicit audit rejections count as kills."""
from collections import Counter
from decimal import Decimal as D
from pathlib import Path
import hashlib
import os
import sys
import struct

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))

import auditlib as a
from auditlib import check,Invalid,packed,read
from design import SEEDS,TASKS,LONG,split,generate,names
import lengths
import prose
import long_audit
import service_audit as perf
from rebuild import encode,resource
from storage import recipes

class Campaign:
    def __init__(self):
        self.killed=Counter()
        self.survivors=[]
        self.digest=hashlib.sha256()

    def fault(self,label,fn,*args):
        idx=self.killed[label]
        try:
            fn(*args)
        except Invalid as exc:
            self.killed[label]+=1
            self.digest.update(f'{label}/{idx}/{exc}\n'.encode())
        else:
            self.survivors.append([label,idx])

    def report(self):
        n=sum(self.killed.values())
        return dict(attempted=n+len(self.survivors),killed=n,survivors=self.survivors,
                    families=dict(self.killed),ledger_sha256=self.digest.hexdigest())

def streams(c,seed):
    d=packed('D'+str(seed))
    for record in d['cells']:
        if 'bulk' not in record:
            continue
        data=bytes.fromhex(record['stream'])
        ref=bytes.fromhex(record['bulk'])
        perf.steps(data,ref,record['batch'],record['diffs'])
        for start in range(0,len(data),96):
            x=bytearray(data[start:start+96])
            y=ref[start:start+96]
            counts=[perf.differences(x[j:j+32],y[j:j+32]) for j in (0,32,64)]
            for j,old in enumerate(bytes(x)):
                x[j]=old^1 if old==y[j] else y[j]
                c.fault(('greedy','copy','action')[j//32],perf.steps,x,y,1,counts)
                x[j]=old
    for group in d['probes'].values():
        p=group['fused']
        x=perf.probe(p)
        y=bytes.fromhex(p['bulk'])
        for start in range(0,len(x),160):
            live=bytearray(x[start:start+160])
            ref=y[start:start+160]
            count=perf.differences(live,ref)
            for j,old in enumerate(bytes(live)):
                live[j]=old^1 if old==ref[j] else ref[j]
                c.fault('probe_byte' if start<2560 else 'probe_action',a.probe_count,live,ref,count)
                live[j]=old

def power(c,label,serving):
    data=read('raw/'+label+'.power.json')
    trace=data['trace']
    times=[x[0] for x in trace]
    for name,m in data['meters'].items():
        n=32*int(name.split('/')[1]) if serving else 8192*128
        args=(trace,times,n,serving)
        a.meter(m,*args)
        for key in ('tokens','seconds','samples','joules','nvml_avg_power_w','energy_tok_per_j','energy_wh_run'):
            c.fault('meter_'+key,a.meter,{**m,key:m[key]+1},*args)
        for u,v in m['intervals']:
            u[0],v[0]=v[0],u[0]
            c.fault('reversed_interval',a.meter,m,*args)
            u[0],v[0]=v[0],u[0]

def altered_cut(record):
    check(a.exact_cut(record),'causality')

def retrieval(c,seed,plan,pool,vocab):
    base=packed('N'+str(seed))['cells']
    for i,cell in enumerate(base):
        t,d=a.LENGTHS[i//5]
        for z,key in ((cell,'nl5'),(cell,'cal')):
            for record in z['cuts'][key]:
                altered_cut(record)
                for field in ('dense','graph'):
                    h=record[field]['hashes']
                    original=h[1]
                    h[1]=('f' if h[1][0]!='f' else 'e')+h[1][1:]
                    c.fault('cut_'+field,altered_cut,record)
                    h[1]=original
        for j,(raw,meta) in enumerate(lengths.generate(seed,t,d,cell['suite'],pool)):
            a.bind_target(meta['gold'],t,meta['target'])
            c.fault('archived_target',a.bind_target,meta['gold'],t,meta['target'][::-1]+'X')
            for z,key in ((cell,'nl5'),(cell,'cal')):
                row=z['rows'][j]
                trace=row['trace'][key]
                ev=row['ev'][key]
                a.validate_detector(raw,trace,ev)
                if ev:
                    # A single changed endpoint with otherwise unchanged role evidence.
                    changed=[*ev[:-1],[ev[-1][0],ev[-1][1]+'X',*ev[-1][2:]]]
                    c.fault('event_endpoint',a.validate_detector,raw,trace,changed)
    for t in LONG:
        for task in TASKS:
            for raw,meta in generate(seed+580000,t,task,pool,vocab):
                a.bind_target(meta['gold'],t,meta['target'])
                c.fault('long_target',a.bind_target,meta['gold'],t,meta['target']+'X')
                c.fault('long_byte',a.match,raw[:-1]+b'!',meta['pin'],'long pin')

def run():
    plan=read('PREREGISTRATION.json')
    c=Campaign()
    pool=prose.pool(split(plan,'test'))
    vocab=names(plan)
    for seed in SEEDS:
        streams(c,seed)
        power(c,'serving_'+str(seed),True)
        retrieval(c,seed,plan,pool,vocab)
        for name in recipes():
            b=Path(f'weights/{name}-{seed}.npz').read_bytes()
            c.fault('weight_byte',a.match,b[:-1]+bytes([b[-1]^1]),read(f'raw/fit-{name}-{seed}.json')['file'],'array pin')
        validation=Path(f'raw/V{seed}.gz').read_bytes()
        c.fault('validation',a.match,validation[1:],read('LOCK.json')['decision']['validation'][f'raw/V{seed}.gz'],'val pin')
        for t in LONG:
            for cell in packed(f'S{seed}-{t}')['cells']:
                for row in cell['rows']:
                    for checks in row['checks'].values():
                        long_audit.decisions(checks,t)
                        first=checks['nonzero'][0]
                        old=first.copy()
                        first[1]^=1
                        c.fault('stream_copy',long_audit.decisions,checks,t)
                        first[1]^=1
                        first[2]=2 if first[2]==1 else 1
                        c.fault('stream_action',long_audit.decisions,checks,t)
                        first[:]=old
    for f in sorted(Path('raw').glob('*.run.json')):
        r=read(f)
        base=str(f)[:-9]
        mem=int(Path(base+'.mem_kib').read_text())
        pre,free=map(int,Path(base+'.pre_mib').read_text().split(','))
        end,rc,post=map(int,Path(base+'.post_mib').read_text().split())
        args=[mem,pre,free,end,rc,post]
        resource(r,*args)
        for k,v in [('cleanup_bytes',1),('board_peak',7200*2**20),('state','error')]:
            c.fault(k,resource,{**r,k:v},*args)
        c.fault('post_mib',resource,r,*args[:-1],6)
    for name in ('PREREGISTRATION','LOCK'):
        b=Path(name+'.json').read_bytes()
        c.fault('seal',a.match,b+b' ',Path(name+'.sha256').read_text().split()[0],'pin')
    for k in ('train','validation','test'):
        raw=split(plan,k)
        c.fault('split_swap',a.match,raw,plan['expected_corpus']['corpus']['train' if k!='train' else 'test'],'split')
    report=c.report()
    check(not report['survivors'] and report['killed']>=2000,'mutation survival')
    return report

def main():
    result=encode(run())
    path=Path('MUTATIONS.json')
    if sys.argv[1:]==['--collect']:
        path.write_bytes(result)
    else:
        check(not sys.argv[1:] and path.read_bytes()==result,'mutation receipt')
    sys.stdout.buffer.write(result)

if __name__=='__main__':
    main()
