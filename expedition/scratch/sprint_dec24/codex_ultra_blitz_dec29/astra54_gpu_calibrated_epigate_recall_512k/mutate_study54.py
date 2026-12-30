"""Inject single faults into isolated copies at the verifier's semantic check boundaries."""
from pathlib import Path
import sys,copy
sys.path.insert(0,str(Path(__file__).resolve().parent))
from release54 import *
def suite():
    killed=[];survivors=[]
    def inject(name,func,*args):
        try:func(*args)
        except ValueError:killed.append(name)
        else:survivors.append(name)
    rows=list(validation(SEEDS[0]));verify_bank(rows)
    for i,cue in enumerate(sorted(held()[0]['cues'])):
        for j,word in enumerate([cue,cue.upper()]):
            k=(i*2+j)%len(rows)
            bad=rows.copy();bad[k]=bad[k][:-1]+(bad[k][-1]+' ('+word+').',)
            inject(f'leakage/exact-{i}-{j}',verify_bank,bad)
        if len(cue)>=3:
            bad=rows.copy();bad[i]=bad[i][:-1]+(bad[i][-1]+' '+cue+'ing',)
            inject('leakage/stem-'+str(i),verify_bank,bad)
    for i in range(0,384,8):
        bad=rows.copy();bad[i]=bad[i+1]
        inject('leakage/balance-'+str(i),verify_bank,bad)
    pr,lock,op=[obj(f+'.json') for f in ['PREREGISTRATION','LOCK','TEST_OPEN']]
    verify_chain(pr,lock,op)
    for i in range(0,64,4):
        def flip(s):return s[:i]+('1' if s[i]=='0' else '0')+s[i+1:]
        inject(f'seal/lock-{i}',verify_chain,pr,lock,dict(op,lock=flip(op['lock'])))
        inject(f'seal/plan-{i}',verify_chain,pr,dict(lock,preregistration=flip(lock['preregistration'])),op)
        inject(f'seal/cues-{i}',verify_chain,dict(pr,quarantine=dict(pr['quarantine'],cue_sha=flip(held_digest()))),lock,op)
    inject('seal/early',verify_chain,pr,lock,dict(op,opened_ns=lock['locked_ns']))
    inject('seal/late',verify_chain,dict(pr,registered_ns=lock['locked_ns']+1),lock,op)
    for n in LENGTHS:
        inject(f'seal/ladder-{n}',verify_chain,dict(pr,lengths=[k for k in LENGTHS if k!=n]),lock,op)
    expected,_=selection();validate_choice(lock,expected)
    for key,arms in lock['choices'].items():
        for arm,c in arms.items():
            for k in ['T','a','d']+(['weak','strong'] if arm==VETO else []):
                bad=copy.deepcopy(lock);bad['choices'][key][arm]['w'][k]+=.125
                inject('calibration/'+key+'-'+arm+'-'+k,validate_choice,bad,expected)
            for k in ['composite','auc','triplets','false_A']:
                bad=copy.deepcopy(lock);bad['choices'][key][arm][k]+=1
                inject('calibration/'+key+'-'+arm+'-'+k,validate_choice,bad,expected)
    for a in ARMS:
        if a!=lock['arm']:inject('calibration/winner-'+a,validate_choice,dict(lock,arm=a),expected)
    for step in [-32,-1,1,32]:inject('calibration/margin'+str(step),validate_choice,dict(lock,threshold=lock['threshold']+step),expected)
    for label in LABELS:
        tag='raw/'+label
        run,fr=[obj(tag+'.'+k+'.json') for k in ['run','freeze']]
        after=list(map(int,Path(tag+'.post_mib').read_text().split()))
        verify_freeze(label,run,fr,pr['models'],after)
        for k,v in [('before','f'*64),('after','e'*64),('trainable',1),('parameters',fr['parameters']-1)]:
            inject(f'frozen/{label}-{k}',verify_freeze,label,run,fr|{k:v},pr['models'],after)
        for k,v in [('offline','0'),('guard','0'),('cleanup_ok',False),('cleanup_bytes',4096),('opening_sha256','0'*64),('closing_sha256','1'*64)]:
            inject(f'frozen/{label}-{k}',verify_freeze,label,run|{k:v},fr,pr['models'],after)
        for j,post in enumerate([[after[0],143,2],[after[0],0,50]]):
            inject(f'frozen/{label}-post{j}',verify_freeze,label,run,fr,pr['models'],post)
    for mode,i,j,gpu,ref in expected_pressure():
        if j not in [0,32,35,37,511]:continue
        equal_action(gpu,ref)
        col=(j+i)%2
        bad=list(gpu);bad[col]^=1
        inject(f'ledger/{mode}-{i}-{j}-{col}',equal_action,bad,ref)
    for label in SERVE:
        tag='raw/'+label
        power=obj(tag+'.power.json');trace=power['trace']
        for name,span in power['meters'].items():
            integral(trace,span)
            for k in ['seconds','joules','energy_tok_per_j','energy_wh_run','energy_j_per_tok','nvml_avg_power_w','samples','tokens']:
                inject(f'telemetry/{label}-{name}-{k}',integral,trace,span|{k:span[k]+1})
            for side in range(2):
                bad=copy.deepcopy(span);bad['intervals'][0][side][1]+=1000
                inject(f'telemetry/{label}-{name}-power{side}',integral,trace,bad)
            a,b=span['intervals'][0];t=(a[0]+b[0])//2
            j=bisect_left([x[0] for x in trace],t)
            bad=list(trace);bad[j]=[trace[j][0],0,trace[j][2]]
            inject(f'telemetry/{label}-{name}-dropout',integral,bad,span)
    for name in ['VALIDATION','POINTER_GRID','EXTRACTOR','POOLED','EDITS','E2E','LIVE','OVERHEAD','SERVING','CUTS','WORKERS','STREAM_PARITY','PRIOR','SPARSE','PARITY','PRESSURE']:
        f=name+'.csv';original=readcsv(f)
        verify_table(name,Path(f).read_bytes(),original)
        for j,k in enumerate(original[0]):
            idx=(j*13)%len(original)
            bad=original.copy();bad[idx]=original[idx].copy()
            old=bad[idx][k]
            try:bad[idx][k]=str(float(old)+1)
            except ValueError:bad[idx][k]=old+'x'
            inject('table/'+name+'-'+k,verify_table,name,csv_bytes(bad),original)
        inject('table/'+name+'-duplicate',verify_table,name,csv_bytes(original+original[:1]),original)
    result=dict(killed=killed,count=len(killed),survivors=survivors,counts=dict(Counter(s.split('/')[0] for s in killed)))
    verify_mutations(result)
    return result
def main():
    check_environment()
    if sys.argv[1:]==['--record']:
        r=suite();dump('MUTATIONS.json',r)
    else:
        check(len(sys.argv)==1,'arguments')
        validate_release();r=suite()
        check(r==obj('MUTATIONS.json'),'mutation replay')
    print('ASTRA54 mutations',r['count'],'killed,',len(r['survivors']),'survived')
if __name__=='__main__':main()
