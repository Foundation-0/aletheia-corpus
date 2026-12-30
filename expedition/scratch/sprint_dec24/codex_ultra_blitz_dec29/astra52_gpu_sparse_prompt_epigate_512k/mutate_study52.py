#!/usr/bin/env python3
"""Corrupt independent in-memory copies. Invoke actual release validators, with no GPU or manifest shortcut."""
from pathlib import Path
import sys,os
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation52 import *
from evidence52 import validate_meter
from register52 import OPTIONS,DIRECTION
def run():
    killed=[];alive=[];crashed=[]
    def attack(name,fn,*args):
        check(name not in killed+alive+crashed,'duplicate mutation')
        try:fn(*args)
        except ValueError:killed.append(name)
        except Exception as e:crashed.append(name+' '+repr(e))
        else:alive.append(name)
    reg=signed('PREREGISTRATION');lock=signed('LOCK');opened=signed('TEST_OPEN')
    chronology(reg,lock,opened)
    for i,key in enumerate(['registered_ns','locked_ns','opened_ns']):
        objs=copy.deepcopy([reg,lock,opened])
        objs[i][key]=opened['opened_ns'] if not i else reg['registered_ns']
        attack('chronology/'+key,chronology,*objs)
    attack('seal/parent',chronology,reg,dict(lock,preregistration='0'*64),opened)
    attack('seal/open',chronology,reg,lock,dict(opened,lock='f'*64))
    fit,validation,direction=selection()
    check_choice(lock,fit)
    for k in ['winner','prompt','direction']:
        attack('lock/'+k,check_choice,dict(lock,**{k:'other'}),fit)
    for m in MODELS:
        attack('weight/'+m,check_choice,dict(lock,weights={**lock['weights'],m:-1}),fit)
        for seed in SEEDS:
            key=m+str(seed)
            for arm in ARMS+CONTROLS+['P1','P2','P3']:
                for col in ['T','a','d']:
                    alt=copy.deepcopy(lock)
                    alt['choices'][key][arm][col]+=.25
                    attack('calibration/'+key+'/'+arm+'/'+col,check_choice,alt,fit)
    for file in lock['artifacts']:
        if file.endswith('.pt'):continue
        alt=copy.deepcopy(lock);alt['artifacts'][file]='0'*64
        attack('artifact/'+file,check_choice,alt,fit)
    for left,right in itertools.combinations(['train','validation','ood'],2):
        dev,held=sets(left),sets(right);domains(dev,held)
        for field in dev:
            axis={'cues':'text','text':'cues'}.get(field,field)
            alt=dict(dev);alt[field]=dev[field]|{min(held[axis])}
            attack('leak/'+left+'/'+right+'/'+field,domains,alt,held)
    for j,old in enumerate(OPTIONS):
        try:
            for word in sorted(sets('ood')['cues']|{'double','no longer','used to','lacks'}):
                OPTIONS[j]=old+' '+word.upper()+'.'
                attack('prompt/'+str(j)+'/'+word,prompt_audit)
            plain=next(f for k,c,f in forms('ood') if k=='plain' and set(words(f)).isdisjoint(sets('ood')['cues']|{'to'}))
            OPTIONS[j]=old+' '+plain
            attack('frame/'+str(j),prompt_audit)
        finally:OPTIONS[j]=old
    # Use the same production checks on each attempt's identity, chronology and board data.
    for label in ['fit_instruct','test_base','serve_winner']:
        args=bundle(label);validate_worker(*args)
        for j,edits in [(1,dict(state='error',cleanup_bytes=1,device='cpu',guard='0',offline='0',peak_bytes=0,start=args[2]['end'])),
                        (2,dict(before='f'*64,after='f'*64,worker='unknown',model='substitution',trainable=1,parameters=0,end=args[1]['start']))]:
            for k,v in edits.items():
                a=copy.deepcopy(args);a[j][k]=v
                attack('worker/'+label+f'/{j}/'+k,validate_worker,*a)
        for j,k,v in [(3,0,6),(3,1,0),(4,1,1),(4,2,6),(4,0,0)]:
            a=copy.deepcopy(args);a[j][k]=v
            attack('resource/'+label+f'/{j}/{k}',validate_worker,*a)
        a=list(args);a[5]=9*1048576-1
        attack('host/'+label,validate_worker,*a)
    power=obj('raw/serve_winner.power.json')
    for name,x in power['meters'].items():
        n=int(name.split('_')[-1])
        validate_meter(power,x,n)
        for k in ['tokens','seconds','samples','joules','nvml_avg_power_w','energy_tok_per_j','energy_j_per_tok','energy_wh_run']:
            attack('meter/'+name+'/'+k,validate_meter,power,dict(x,**{k:x[k]+1}),n)
        other=copy.deepcopy(x);other['intervals'][0][0][0]=other['intervals'][0][1][0]
        attack('negative-span/'+name,validate_meter,power,other,n)
    for seed in SEEDS:
        base=root('instruct',seed)
        _,ev,_=read_bank('instruct',seed);ss=textbank('instruct',seed)
        for i,(j,op,z,pr,d) in enumerate(obj(base+'.sparse.json')[:10]):
            record=ev[ss[j]]
            verify_event(op,z,pr,d,lock,'instruct',seed,record)
            for k in [0,1,2,4]:
                other=list(record);other[k]+=1
                attack(f'sparse/{seed}/{i}/operand{k}',verify_event,op,z,pr,d,lock,'instruct',seed,other)
            attack(f'sparse/{seed}/{i}/normalizer',check_scores,[p+1 for p in pr])
            attack(f'sparse/{seed}/{i}/no-direction',verify_event,op,z,pr,None,lock,'instruct',seed,record)
    tables=dict(VALIDATION=validation,DIRECTION_VALIDATION=direction,SPLITS=split_audit(),CHAIN=chain_table(),PROMPT_AUDIT=prompt_audit())
    tables.update(performance())
    tables.update(causal_tests('instruct'))
    tables['LIVE']=replay_live('instruct')
    for k,rows in tables.items():
        orig=Path(k+'.csv').read_bytes()
        validate_csv(orig,rows,k)
        for col,val in rows[0].items():
            alt=[dict(rows[0])]+rows[1:]
            alt[0][col]=val+1 if isinstance(val,(float,int)) else str(val)+'0'
            attack('field/'+k+'/'+col,validate_csv,canonical(alt),rows,k)
        for mode,bad in [('omit',rows[:-1]),('duplicate',rows+[rows[0]]),('swap',rows[::-1])]:
            attack('schema/'+k+'/'+mode,validate_csv,canonical(bad),rows,k)
    good=[pack('Alice'),1,pack('Bob'),0,1]
    validated(good)
    for j,value in [(0,0),(1,0),(1,4),(1,256),(2,0x4100000000000000),(3,0x7f800000),(3,-1),(4,3)]:
        forged=good.copy();forged[j]=value
        attack(f'event/{j}/{value}',validated,forged)
    files=['LOCK.json','PREREGISTRATION.json','TEST_OPEN.json']
    pins=[digest(f)+'  '+f for f in files]
    manifest(pins,files)
    for name,lines in {'omit':pins[:-1],'extra':pins+[pins[0]],'order':pins[::-1],'forged':['0'*64+pins[0][64:]]+pins[1:],
       'format':[pins[0][1:]],'escape':[pins[0][:66]+'../LOCK.json']+pins[1:],'replace':[pins[1]]+pins[1:]}.items():
        attack('manifest/'+name,manifest,lines,files)
    record=dict(killed=killed,survivors=alive,crashes=crashed,count=len(killed))
    check(not alive and not crashed and len(killed)>=250,str((alive,crashed)))
    return record
if __name__=='__main__':
    d=run()
    if sys.argv[1:]==['--record']:dump('MUTATIONS.json',d)
    else:equivalent(d,obj('MUTATIONS.json'),'mutation inventory')
    print(expected_output(SCRIPTS[1]),end='')
