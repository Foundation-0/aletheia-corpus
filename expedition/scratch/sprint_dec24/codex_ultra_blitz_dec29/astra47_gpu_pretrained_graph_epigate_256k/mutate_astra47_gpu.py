#!/usr/bin/env python3
"""In-memory negative controls. Semantic cases intentionally bypass the file checksum layer."""
import sys,os
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation47 import *
def run():
    killed=[];alive=[]
    def attack(name,validator,*args):
        check(name not in killed+alive,'duplicate mutation')
        try:validator(*args)
        except ValueError:killed.append(name)
        else:alive.append(name)
    reg=signed('PREREGISTRATION');lock=signed('LOCK');opened=signed('TEST_OPEN')
    chronology(reg,lock,opened)
    for i,key in enumerate(['registered_ns','locked_ns','opened_ns']):
        objs=copy.deepcopy([reg,lock,opened]);objs[i][key]=opened['opened_ns'] if not i else reg['registered_ns']
        attack('chronology/'+key,chronology,*objs)
    attack('seal/parent',chronology,reg,dict(lock,preregistration='0'*64),opened)
    attack('seal/open',chronology,reg,lock,dict(opened,lock='f'*64))
    fitted,layers=selection(list(DEPTH))
    truth=dict(fitted,locked_ns=lock['locked_ns'])
    equivalent(lock,truth,'control lock')
    for m,pick in lock['choices'].items():
        for col in ['a','d','head','variant','layer','score']:
            alt=copy.deepcopy(lock);z=alt['choices'][m]
            z[col]=z[col]+1 if col!='head' else ('mean_linear' if z[col]!='mean_linear' else 'terminal_mlp')
            attack('selection/'+m+'/'+col,equivalent,alt,truth,'selection')
        for baseline in CONTROLS:
            alt=copy.deepcopy(lock);alt['choices'][m]['controls'][baseline]['a']+=.5
            attack('threshold/'+m+'/'+baseline,equivalent,alt,truth,'control threshold')
    for key,value in lock['pointer'].items():
        alt=copy.deepcopy(lock);alt['pointer'][key]=str(value)+'1'
        attack('extractor/'+key,equivalent,alt,truth,'extractor')
    held=sets('ood')
    for part in ['train','validation']:
        dev=sets(part);domains(dev,held)
        for field in dev:
            axis={'cues':'text','text':'cues'}.get(field,field)
            alt=dict(dev);alt[field]=dev[field]|{min(held[axis])}
            attack('leak/'+part+'/'+field,domains,alt,held)
    for label in ['fit_smol','test_qwen']:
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
    # Distinct schema and field attacks on independently recomputed records.
    tables=dict(VALIDATION=layers,SPLITS=split_audit())
    tables.update(evidence47.performance());tables.update(ref47.replay());tables.update(evidence47.workers())
    for k,rows in tables.items():
        orig=Path(k+'.csv').read_bytes()
        validate_csv(orig,rows,k)
        for col,val in rows[0].items():
            alt=[dict(rows[0])]+rows[1:]
            alt[0][col]=val+1 if isinstance(val,(float,int)) else str(val)+'0'
            attack('field/'+k+'/'+col,validate_csv,canonical(alt),rows,k)
        for mode,bad in [('omit',rows[:-1]),('duplicate',rows+[rows[0]]),('swap',rows[::-1])]:
            attack('schema/'+k+'/'+mode,validate_csv,canonical(bad),rows,k)
    files=['LOCK.json','PREREGISTRATION.json','TEST_OPEN.json']
    pins=[digest(f)+'  '+f for f in files]
    manifest(pins,files)
    for name,lines in {'omit':pins[:-1],'extra':pins+[pins[0]],'order':pins[::-1],'forged':['0'*64+pins[0][64:]]+pins[1:],
       'format':[pins[0][1:]]+pins[1:],'escape':[pins[0][:66]+'../LOCK.json']+pins[1:],'replace':[pins[1]]+pins[1:]}.items():
        attack('manifest/'+name,manifest,lines,files)
    check(not alive and len(killed)>=150,'survivors '+str(alive))
    return dict(killed=killed,survivors=alive,count=len(killed))
if __name__=='__main__':
    d=run()
    if sys.argv[1:]==['--record']:dump('MUTATIONS.json',d)
    else:equivalent(d,obj('MUTATIONS.json'),'mutation inventory')
    print('ASTRA-47 mutations | %d killed | 0 survivors | 100%%'%d['count'])
