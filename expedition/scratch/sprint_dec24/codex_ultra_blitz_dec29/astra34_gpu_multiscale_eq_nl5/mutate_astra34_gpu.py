"""One fault per case. Mutate in memory, require a rejection from the relevant validator."""
from copy import deepcopy
from collections import Counter
from decimal import Decimal as D
import os
from pathlib import Path
import sys
import gzip

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))
import evidence as ev
from evidence import check,Invalid,DEPLOY
import reduction as red
import replay
import forensics
import prose
import lengths


def equal(actual,expected,label):
    check(actual==expected,label)


def control_cuts(c,x,gold,i):
    check(replay.cut(c,x,gold,i)['exact']==1,'causal parity')


def flip_digest(h):
    return ('0' if h[0]!='0' else '1')+h[1:]


class Campaign:
    def __init__(self):
        self.results=[]
        self.survivors=[]

    def reject(self,label,fn,*args):
        try:
            fn(*args)
        except Invalid as exc:
            self.results.append([label,str(exc)])
        else:
            self.survivors.append(label)

    def provenance(self):
        plan=Path('PREREGISTRATION.json').read_bytes()
        receipt=Path('PREREGISTRATION.sha256').read_bytes()
        ev.seal(plan,receipt)
        for i in range(1,65,4):
            modified=bytearray(plan)
            modified[i]^=1
            self.reject('preregistration/plan/'+str(i),ev.seal,modified,receipt)
            self.reject('preregistration/repinned/'+str(i),ev.seal,modified,
                        (ev.sha(modified)+'  PREREGISTRATION.json\n').encode())
        self.reject('preregistration/receipt',ev.seal,plan,receipt[:-1])
        for f,token in [('router.py','margins==hi'),('router.py','(-2,-1,0,1,2)'),
                        ('router.py','p=0.10'),('router.py','F.linear(u,a)'),('router.py','F.linear(v,b)'),
                        ('joint.py','math.cos'),('joint.py','step/1023'),('joint.py','n<=25000'),
                        ('router.py','(7,0)'),('router.py','abs(j)>rad'),
                        ('router.py','F.normalize'),('router.py','bias=False'),('router.py','self.W_mem(v)'),
                        ('inference.py','counts[cid]-24'),('online.py','head.W_mem(pooled)'),
                        ('online.py','starts&boundary(x)'),('online.py','tags==1'),('online.py','tags==2'),
                        ('online.py','boundary(prev)'),('online.py','action==2'),
                        ('inference.py','relations[::-1]'),('inference.py','memory.WINDOW'),
                        ('memory.py','self.first'),('memory.py','CAP=32'),('joint.py','requires_grad_(False)'),
                        ('joint.py','r.W_mem.in_features'),('training.py','use_reentrant=True'),
                        ('models.py','scaled_dot_product_attention'),('prose.py','offset_of(s,b)'),
                        ('retrieval.py',"first=k=='first'"),('guard.sh','--require-gpu-idle'),
                        ('router.py','h.unsqueeze(-2)'),('router.py','self.refine(y)'),
                        ('router.py','self.local(x)'),('router.py','nn.Linear(200,40)'),
                        ('precision.py','x.split(64)'),('precision.py','(128,1)'),
                        ('decode.py','allow_bf16_reduced_precision_reduction=False'),('decode.py',"tile_64(net,['qkv'])"),
                        ('decode.py','deltas.append'),('kernel_scan.py','tl.fma'),('run_benchmark.py','cleanup_bytes')]:
            src=Path(f).read_bytes()
            check(token.encode() in src,'source control '+f+' '+token)
            self.reject('source/'+f+'/'+token,ev.match,src.replace(token.encode(),b'0',1),ev.pin(f),'source')
        for f in sorted(Path('weights').glob('*.npz'))+[forensics.ARCHIVE/f'weights/{a}{s}.npz' for a in 'AC' for s in ev.SEEDS]:
            original=f.read_bytes()
            self.reject('weight/'+f.name,ev.match,original[:-1],ev.sha(original),'weight')

    def documents(self):
        for name in sorted(Path('.').glob('*.csv')):
            data=name.read_bytes()
            lines=data.splitlines(keepends=True)
            check(lines and (len(lines)>1 or name.stem=='SERVING_DIFFERENCES'),'positive csv')
            for i in sorted({min(1,len(lines)-1),len(lines)-1}):
                bad=lines.copy()
                bad[i]=bad[i].replace(b',',b',999',1)
                check(bad!=lines,'csv mutation')
                self.reject(f'csv/{name}/{i}',equal,b''.join(bad),data,'derived table')
            self.reject(f'csv/{name}/omit',equal,b''.join(lines[:-1]),data,'derived table')
        verdict=ev.read('DECISIONS.json')
        tables=red.csv_decisions()
        equal(red.decide(tables),verdict,'positive CSV decisions')
        for name,match,field,val in [
            ('BATCH_STABILITY',dict(seed=24017),'divergent_rows',1),
            ('NL_POOLED',dict(T=2048,suite='two',arm=DEPLOY),'correct',691),
            ('NL_POOLED',dict(T=4096,suite='one',arm='nl4'),'correct',0),
            ('NL_POOLED',dict(T=4096,suite='three',arm='matched'),'correct',0),
            ('NL_POOLED',dict(T=4096,suite='two',arm='A'),'correct',1),
            ('NL_POOLED',dict(T=8192,suite='two',arm='C'),'correct',1),
            ('PARITY',dict(seed=24017),'max_abs_loss',D('1e-40')),
            ('TRAIN',dict(seed=24017,arm='C-selckpt'),'ns',10**13),
            ('PHASE',dict(seed=24089),DEPLOY,255),
            ('PHASE',dict(seed=24043),'A',1),
            ('WIKITEXT',dict(seed=24017),'false_overrides',1),
            ('ONLINE',dict(seed=24017),'mismatches',1),
            ('DECODE',dict(seed=24089,batch=1,arm=DEPLOY),'copy_mismatch',1),
            ('DECODE',dict(seed=24089,batch=32,arm=DEPLOY),'action_mismatch',1),
            ('DECODE',dict(seed=24089,batch=8,arm=DEPLOY),'greedy_mismatch',1),
            ('WIKITEXT',dict(seed=24043),DEPLOY,D('3.5')),
            ('DECODE',dict(seed=24017,batch=8,arm=DEPLOY),'peak_bytes',2**31),
            ('CAUSAL',dict(seed=24017),'exact',0),
            ('NL_POOLED',dict(T=4096,suite='two',arm='isolated'),'correct',768),
            ('NL_POOLED',dict(T=4096,suite='three',arm='window'),'correct',768),
            ('NL_POOLED',dict(T=8192,suite='three',arm='combined'),'correct',0),
            ('NL_POOLED',dict(T=8192,suite='passive',arm='bare'),'correct',768),
            ('NL_POOLED',dict(T=4096,suite='passive',arm=DEPLOY),'correct',691),
            ('NL_POOLED',dict(T=8192,suite='overwrite',arm='first'),'stale',652),
            ('NL_POOLED',dict(T=8192,suite='overwrite',arm='first'),'correct',116),
            ('NL_POOLED',dict(T=8192,suite='one',arm='shuffle'),'correct',77)]:
            bad=deepcopy(tables)
            chosen=next(r for r in bad[name] if all(r[k]==v for k,v in match.items()))
            if chosen[field]==val:
                val+=-1 if val else 1
            chosen[field]=val
            self.reject('recompute/'+name+'/'+'-'.join(map(str,match.values()))+'/'+field+'/'+str(val),equal,
                        red.decide(bad),verdict,'recomputed decisions')
        for section in ['gates','retrieval','serving_wins','ablations']:
            for key,value in verdict[section].items():
                altered=deepcopy(verdict)
                altered[section][key]=not value if type(value) is bool else value+1
                self.reject('verdict/'+section+'/'+key,equal,red.serialize(altered),
                            red.serialize(verdict),'decision')

    def decisions(self):
        # Threshold boundary positives, followed by one-value negatives.
        tests=[(red.quality,(692,116,116,76),[691,117,117,77]),
               (red.temporal,(115,653),[116,652]),
               (red.superior,(700,699),[699,700]),
               (red.feature_margin,(7100,7099),[7099,7100]),
               (red.context,(692,615),[691,616])]
        for fn,values,neg in tests:
            check(fn(*values),'positive gate')
            for i,v in enumerate(neg):
                changed=list(values)
                changed[i]=v
                self.reject('boundary/'+fn.__name__+'/'+str(i),check,fn(*changed),'gate failed')
        for overall,multi in [(0,-1),(-1,1)]:
            check(red.vs_window(overall,multi),'window positive')
        for overall,multi in [(-1,0),(-1,-1)]:
            self.reject(f'boundary/window/{multi}',check,red.vs_window(overall,multi),'window failed')
        w={'A':D('1.006'),'C':1,DEPLOY:D('1.005'),'false_overrides':0}
        check(red.unified(w,{DEPLOY:256,'A':0}),'positive G3')
        for i,(k,v,n) in enumerate([('A',D('1.005'),256),('C',D('0.999'),256),('C',1,255)]):
            self.reject('boundary/unified/'+str(i),check,red.unified({**w,k:v},{DEPLOY:n,'A':0}),'G3')
        for s in ev.SEEDS:
            for kind in ['W','J','N','E','D']:
                tag=next(f for f in sorted(Path('raw').glob(f'{kind}{s}.*.run.json')) if ev.read(f)['state']=='ok')
                power=ev.read(ev.read(tag)['tag']+'.power.json')
                trace=power['trace']
                times=[r[0] for r in trace]
                for k,m in power['meters'].items():
                    count=m['tokens']//len(m['intervals'])
                    args=(trace,times,count,kind=='D' and k!='online')
                    ev.meter(m,*args)
                    for field in ['tokens','joules','energy_tok_per_j','nvml_avg_power_w','samples']:
                        self.reject(f'meter/{kind}{s}/{k}/{field}',ev.meter,{**m,field:m[field]+1},*args)
                    changed=deepcopy(m)
                    changed['intervals'][0][0][0]=changed['intervals'][0][1][0]
                    self.reject(f'meter/{kind}{s}/{k}/time',ev.meter,changed,*args)
        for field in ('ns','peak_bytes','twice_mw_ns'):
            a=dict(ns=2,peak_bytes=2,twice_mw_ns=2,tokens=100)
            g=dict(ns=1,peak_bytes=1,twice_mw_ns=1,tokens=100)
            check(red.win(g,a),'strict positive')
            self.reject('boundary/tie/'+field,check,red.win({**g,field:2},a),'strict comparator')

    def checkpoints(self):
        plan=ev.read('PREREGISTRATION.json')
        for seed in ev.SEEDS:
            w=ev.read(f'raw/W{seed}.json')['arms']
            j=ev.read(f'raw/J{seed}.json')
            base=w['C']
            selective=w['C-selckpt']
            def paired_loss(record):
                check(ev.loss_delta(base,record)==0,'loss drift')
            paired_loss(selective)
            for i in range(128):
                losses=selective['losses'].copy()
                losses[i]+=D('1e-18')
                self.reject(f'loss/{seed}/{i}',paired_loss,{**selective,'losses':losses})
            for k,info in j['heads'].items():
                count=plan['router']['counts'][k]
                ev.training(info,1024,count)
                for field,value in [('params',count+1),('losses',info['losses'][:1023]),('peak',6656*ev.MIB)]:
                    self.reject(f'fit/{seed}/{k}/{field}',ev.training,{**info,field:value},1024,count)
            n=ev.read(f'raw/E{seed}.json')['arms']
            for arm in 'AC':
                rec=n[arm]
                phase=rec['phase']
                replay.phase(phase,arm=='C')
                for key,val in [('generated',4096),('exact',phase['exact']+1),('aug',257)]:
                    self.reject(f'phase/{seed}/{arm}/{key}',replay.phase,{**phase,key:val},arm=='C')
                src=rec['source']
                modes=['nl5'] if arm=='C' else []
                ev.provenance(src,plan,j,arm,modes)
                self.reject(f'core/{seed}/{arm}',ev.provenance,{**src,'core':flip_digest(src['core'])},plan,j,arm,modes)
                if modes:
                    for other in ev.MODES[1:]:
                        forged={'nl5':j['heads'][other]['final']}
                        self.reject(f'head/{seed}/{other}',ev.provenance,{**src,'heads':forged},plan,j,arm,modes)

    def language(self):
        # Work below the file hash layer, from positive detector and stream records.
        pool=prose.pool(gzip.decompress(Path('test.utf8.gz').read_bytes()))
        for seed in ev.SEEDS:
            self.language_seed(pool,seed)

    def language_seed(self,pool,seed):
        n=ev.read(f'raw/N{seed}.json')
        for cell in n['cells']:
            t,s=cell['t'],cell['suite']
            prefix=f'{seed}/{t}/{s}/'
            examples=list(lengths.generate(seed,t,cell['d'],s,pool))
            for i,c in enumerate(cell['cuts']):
                x,gold=examples[i]
                args=(x,gold['gold'],i)
                control_cuts(c,*args)
                for k in ('dense','graph'):
                    bad=deepcopy(c)
                    bad[k]['hashes'][1]=flip_digest(c[k]['hashes'][1])
                    self.reject('cut_hash/'+prefix+k+str(i),control_cuts,bad,*args)
                    bad=deepcopy(c)
                    bad[k]['max_abs']=D('1e-34')
                    self.reject('cut_delta/'+prefix+k+str(i),control_cuts,bad,*args)
                self.reject('cut_position/'+prefix+str(i),control_cuts,{**c,'cut':c['cut']-1},*args)
            for i,(x,gold) in enumerate(examples):
                row=cell['rows'][i]
                label=prefix+str(i)
                if i%2:
                    a,u=examples[i-1]
                    replay.paired_edit(a,x,u)
                    self.reject('word_edit/'+label,replay.paired_edit,a,x[:-1]+b'.',u)
                # Every held-out prediction gets an independent corruption of the target.
                self.reject('answer/'+label,replay.validate_gold,{**row,'target':row['target']+'X'},gold)
                if i>=32:
                    continue
                if i<12:
                    for mode in ev.MODES:
                        trace=row['detector'][mode]
                        expected=row['events'][mode]
                        replay.validate_detector(x,trace,expected)
                        if not expected:
                            continue
                        altered=deepcopy(trace)
                        decision=next(d for d in altered if d[0]==expected[0][0])
                        decision[1]=3-decision[1]
                        self.reject('event/'+mode+'/'+label,replay.validate_detector,x,altered,expected)
                    for mode in [*ev.MODES,'shuffle','first']:
                        replay.validate_copy(row,mode,t,row['rng'])
                        copy={**row['copy'],mode:'Wrong'}
                        self.reject('replay/'+mode+'/'+label,replay.validate_copy,
                                    {**row,'copy':copy},mode,t,row['rng'])
                if i<8:
                    # Invalid pointers must be rejected even when arity would suppress the event.
                    for j,action,ptr in row['detector']['nl5']:
                        if not ptr:
                            continue
                        for tag,field,val in [('width',1,0),('class',2,6),('begin',0,j)]:
                            broken=deepcopy(ptr)
                            broken[0][field]=val
                            self.reject('pointer/'+tag+'/'+label,replay.events,x,[[j,action,broken]])
                        break
                if s=='passive':
                    evs=row['events']['nl5']
                    trace=row['detector']['nl5']
                    observed={e[0]:e for e in evs if e[-1]}
                    # Preserve even value-equivalent mutations, e.g. two different
                    # occurrences of "I". Ordered pointers remain distinct in the tape.
                    for j,(end,act,ptrs) in enumerate(trace):
                        if act!=1 or end not in observed or [r for _,_,r in ptrs if r<=2]!=[2,1]:
                            continue
                        altered=deepcopy(trace)
                        for ptr in altered[j][2]:
                            if ptr[2] in (1,2):
                                ptr[2]=3-ptr[2]
                        case=label+'/'+str(end)
                        if observed[end][1]==observed[end][3]:
                            replay.validate_detector(x,altered,evs)
                            self.reject('equal_value_pointer/'+case,ev.match,red.serialize(altered),
                                        ev.sha(red.serialize(trace)),'ordered detector tape')
                        else:
                            self.reject('passive_roles/'+case,replay.validate_detector,x,altered,evs)
                if s=='overwrite' and row['copy']['first']!=row['copy']['nl5']:
                    for mode,other in [('first','nl5'),('nl5','first')]:
                        copy={**row['copy'],mode:row['copy'][other]}
                        self.reject('overwrite/'+mode+'/'+label,replay.validate_copy,
                                    {**row,'copy':copy},mode,t,row['rng'])


    def parity_faults(self):
        # Invert agreement at every position individually, retaining claimed counts.
        def corrupt(label,x,y):
            n=replay.difference_count(x,y)
            replay.parity(x,y,n)
            bad=bytearray(y)
            for j,b in enumerate(y):
                bad[j]=x[j] if x[j]!=b else b^1
                self.reject(f'{label}/{j}',replay.parity,x,bad,n)
                bad[j]=b
        for seed in ev.SEEDS:
            d=ev.read(f'raw/D{seed}.json')
            for cell in d['cells']:
                if cell['arm']!=DEPLOY or cell.get('oom'):
                    continue
                x,y=(bytes.fromhex(cell[k]) for k in ('stream','bulk'))
                for i in range(cell['batch']):
                    for field,k in enumerate(['greedy','copy','action']):
                        j=i*96+field*32
                        corrupt(f'{k}/{seed}/{cell["batch"]}/{i}',x[j:j+32],y[j:j+32])
            x,y=(bytes.fromhex(d['checks'][k]) for k in ('actual','bulk'))
            for i in range(0,len(x),160):
                corrupt(f'probe/{seed}/{i//160}',x[i:i+160],y[i:i+160])

    def diagnostic_faults(self):
        with Path('reference/ASTRA32_DIFFERENCES.csv').open(newline='') as f:
            witness=list(forensics.csv.DictReader(f))
        for mode in forensics.MODES:
            diag=ev.read(f'diag/{mode}.json')
            for r in diag['runs']:
                seed=r['seed']
                src=ev.read(forensics.ARCHIVE/f'raw/D{seed}.json')
                historical={c['batch']:c for c in src['cells'] if c['arm']=='C+G-NL4'}
                pins=[p for p in witness if int(p['seed'])==seed]
                for c in r['cells']:
                    b=c['batch']
                    label=f'diagnostic/{mode}/{seed}/{b}/'
                    args=(historical[b],mode=='baseline')
                    forensics.byte_checks(c,*args)
                    for field,value in [('copies',c['copies']+1),('max_abs',-1),('diffs',c['diffs']+[[0,0,1,2]]),
                                        ('prefix',flip_digest(c['prefix']))]:
                        self.reject(label+field,forensics.byte_checks,{**c,field:value},*args)
                    if b==128:
                        forensics.pin_checks(c,pins)
                        for i,item in enumerate(c['pinned']):
                            for j in [0,1,2,3,4]:
                                bad=deepcopy(c['pinned'])
                                bad[i][j]=item[j]+1
                                self.reject(label+f'pin/{i}/{j}',forensics.pin_checks,{**c,'pinned':bad},pins)

def run():
    c=Campaign()
    c.provenance()
    c.documents()
    c.decisions()
    c.checkpoints()
    c.language()
    c.diagnostic_faults()
    c.parity_faults()
    labels=[item[0] for item in c.results]+c.survivors
    check(len(labels)==len(set(labels)),'unique mutation labels')
    groups=Counter(label.split('/')[0] for label in labels)
    check(all(groups[k]>0 for k in ['preregistration','source','weight','verdict','csv','boundary',
          'loss','phase','core','head','fit','pointer','passive_roles','cut_hash','cut_delta','event','overwrite','meter','replay']),'coverage')
    check(all(groups[k]==22368 for k in ['greedy','action','copy']) and groups['probe']==15360 and
          groups['equal_value_pointer']>=2 and groups['answer']==11520 and groups['cut_position']==360 and groups['loss']==384,'exhaustive positions')
    return dict(attempted=len(labels),killed=len(c.results),survivors=c.survivors,
                groups=dict(groups),cases=c.results)


def receipt(m):
    check(m['attempted']==m['killed']>=2000 and not m['survivors'],'mutation failures')
    return red.serialize(dict(attempted=m['attempted'],killed=m['killed'],survivors=0,
                              campaign=ev.sha(red.serialize(m))))


if __name__=='__main__':
    result=run()
    check(sys.argv[1:] in ([],['--collect']),'arguments')
    if sys.argv[1:]:
        Path('MUTATIONS.json').write_bytes(red.serialize(result))
    equal(Path('MUTATIONS.json').read_bytes(),red.serialize(result),'mutation receipt')
    sys.stdout.buffer.write(receipt(result))
