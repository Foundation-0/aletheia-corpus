"""Cloud replay checks. No torch, model download or accelerator initialization."""
import ast
import hashlib
import json
import math
from pathlib import Path
import random
from statistics import median
from cloud_record import FILES, MANIFEST, XET, WEIGHT_SHA, PRIOR, report, sha, summarize
from gates import ALL, ARMS, quality
from partition_and_nulls import (PROTECTED, SpecError, make_swapped_window_pairs, paired_arm_order,
                                 partition_channels, require, verify_geometry)
from sensors import Controller, PERIOD

ROOT=Path(__file__).resolve().parent
BATCH={'1','2','8','32'}


def envelope(d):
    require(d['schema']=='LPI328B.cloud.1' and d['track_a_p']==d['track_c_p']==['1','1'],'protocol')
    require(d['host_kib']>=12*2**20 and d['watch']&8 and d['rc']==0 and not d['faults'],'monitor')
    require(0<=d['post_mib']<50 and 0<d['post_c']<78 and 0<d['elapsed_s']<=1800,'exit')
    require(d['files']=={p:sha(ROOT/p) for p in FILES} and d['files']['manifest_b.json']==MANIFEST,'inputs')
    require(d['samples'][-1]['vram_mib']==d['post_mib'] and d['samples'][-1]['gpu_c']==d['post_c'],'postflight')


def telemetry(rows):
    first=rows[0]
    require(first['gpu_c']<=60 and first['vram_mib']<50 and first['util']==0,'idle')
    ctrl=Controller()
    last=None
    generation=0
    live={}
    paused=False
    for i,s in enumerate(rows,1):
        require(s['events']==0 and not s['throttle']&0xc8 and 0<s['gpu_c']
                and 0<=s['vram_mib']<=7680 and 0<=s['util']<=100,'NVML')
        require(s['ns']<=s['power_ns'] and s['power_w']>=0 and s['sm_mhz']>0 and s['mem_mhz']>0,'sensor')
        if last is not None:
            require(0<s['ns']-last['ns']<3*PERIOD,'timestamp')
        paused=s['gpu_c']>=78 or (paused and s['gpu_c']>75)
        require(s['paused'] is paused and (s['action'],s['state'])==ctrl.update(s),'controller')
        if last is None or last['action']!=s['action'] or last['paused']!=paused:
            generation+=1
        live[(generation<<32)|i]=paused
        last=s
    hz=1e9*(len(rows)-1)/(last['ns']-first['ns'])
    require(19.9<hz<20.1,'sample rate')
    return live,hz


def settings(r):
    require(r['seed']==328 and r['geometry']==verify_geometry() and r['protected']==list(PROTECTED),'model')
    require(r['weight_sha256']==WEIGHT_SHA and r['weight_blob']==XET==json.loads((ROOT/'manifest_b.json').read_bytes())['model']['weight_blob'],'weights')
    require(r['clip']==[1.,.975,.95,.925,.9,.875,.85,.825,.8] and r['lr']==.003 and r['steps']==128,'fit')
    require('L40S' in r['device'] and r['torch'].startswith('2.6.0') and r['cuda']=='12.4','image')
    require(0<r['peak']<=7680*2**20 and r['allocated_exit']==0 and 'error' not in r,'CUDA')
    order=list(range(256))
    random.Random(328).shuffle(order)
    require(r['order']==order and r['swap']==make_swapped_window_pairs(256,328),'shuffle')
    require(len(r['layers'])==28,'depth')


def check_layer(l,m,base):
    require(m['l']==l and len(m['full'])==7 and len(m['refit'])==(0 if l in PROTECTED else 3),'width')
    require(len(m['errors'])==4 and all(len(v)==5 and 0<=min(v)<=max(v)<.001 for v in m['errors']),'project')
    if l in PROTECTED:
        require(not m['fit'] and 'kept' not in m,'protected')
    else:
        require(len(m['scores'])==8960 and m['kept']==partition_channels(m['scores'])['kept'],'partition')
        require(0<=m['ema_max']<1e-5 and 0<=m['swi_rel']<.001,'features')
        require(set(m['fit'])==set(ARMS) and len({v['init_q'] for v in m['fit'].values()})==1,'initialization')
        for arm in ARMS:
            losses=m['fit'][arm]['losses']
            require(len(losses)==128 and all(math.isfinite(x) and x>=0 for x in losses),'loss')
    data=(base/'ckpt'/f'layer_{l:02d}.safetensors').read_bytes()
    require(hashlib.sha256(data).hexdigest()==m['checkpoint'],'checkpoint')
    off=8+int.from_bytes(data[:8],'little')
    header=json.loads(data[8:off])
    require(json.loads(header['__metadata__']['layer'])=={k:v for k,v in m.items() if k!='checkpoint'},'layer')
    for arm,row in m['fit'].items():
        for k,shape,h in zip(('gain','p','q'),([6400],[256,32],[32,256]),row['hashes'],strict=True):
            v=header[arm+'.'+k]
            a,b=v['data_offsets']
            require(v['dtype']=='F32' and v['shape']==shape and hashlib.sha256(data[off+a:off+b]).hexdigest()==h,'fit hash')


def timing(b,t,live):
    require(len(t['pairs'])==2,'paired blocks')
    for names,group in zip((('baseline','B'),('fixed','read')),t['pairs']):
        require(len(group['rows'])==64 and group['attempts']==64+len(group['discarded']),'count')
        for start,end in group['discarded']:
            require(start in live and end in live and start>>32<end>>32,'discard')
        for i,row in enumerate(group['rows']):
            start,end=row['start'],row['end']
            require(start in live and end in live and start<=end and start>>32==end>>32 and not live[start],'regime')
            require(tuple(row['pair'])==paired_arm_order(i,names),'parity')
            require(all(0<=tax<wall for wall,tax in row['pair'].values()),'wall')
    a,c=([row['pair'] for row in g['rows']] for g in t['pairs'])
    speed=median(v['baseline'][0]/v['B'][0] for v in a)
    overhead=median(v['read'][0]/v['fixed'][0]-1 for v in c)
    tax=median(v['read'][1]/v['read'][0] for v in c)
    passed=speed>=(.95 if int(b)<=2 else 1.10) and overhead<=.015 and tax<=.001
    require((speed,overhead,tax,passed)==(t['speed'],t['overhead'],t['tax'],t['passed']),'timing')
    return passed


def decisions(r,live):
    require(set(r['nll'])==set(ALL) and quality(r['nll'],PRIOR)==r['quality'],'quality')
    stage='KILL_QUALITY'
    if r['quality']['passed']:
        require(set(r['fidelity'])==BATCH and set(r['kl'])==BATCH,'fidelity')
        ok=True
        for b,row in r['fidelity'].items():
            require(set(row)=={'free','frozen'},'shadows')
            for k,v in row.items():
                require(all(len(v[key])==512 and all(math.isfinite(x) for x in v[key])
                            for key in ('kl','l26','ablated')),'positions')
                kl=sum(v['kl'])/512
                require(kl==r['kl'][b][k] and kl>=-1e-12,'KL')
                ok &= kl<=.001 and max(v['l26'])<=.02 and max(v['ablated'])>=2*max(v['l26'])
        stage='KILL_FIDELITY'
        if ok:
            require(set(r['timing'])==BATCH,'timing batches')
            passed=[timing(b,t,live) for b,t in r['timing'].items()]
            stage='GPU_PASS' if all(passed) else 'KILL_TIMING'
    else:
        require(r['fidelity'] is None and r.get('kl') is None,'premature KL')
    if stage in ('KILL_QUALITY','KILL_FIDELITY'):
        require(r['timing'] is None,'premature timing')
    require(r['stage']==stage,'verdict')


def planted(d,live):
    caught=[]
    def reject(label,fn,*args):
        try:
            fn(*args)
        except SpecError:
            caught.append(label)
        else:
            raise SpecError('missed fault '+label)
    for k,v in dict(schema='bad',track_a_p=[],track_c_p=[],files={},watch=0,host_kib=1,rc=1,
                    faults=['Xid'],post_mib=50,post_c=78,elapsed_s=1801).items():
        reject(k,envelope,{**d,k:v})
    rows=d['samples']
    for k,v in dict(gpu_c=61,util=1,vram_mib=50,events=1,throttle=8,paused=True,
                    action=0,state={},power_ns=0,power_w=-1,sm_mhz=0,mem_mhz=0).items():
        reject('start_'+k,telemetry,[{**rows[0],k:v}]+rows[1:])
    for k,v in dict(ns=rows[0]['ns'],throttle=128,vram_mib=7681,events=1,gpu_c=0,util=101).items():
        reject('mid_'+k,telemetry,[rows[0],{**rows[1],k:v}]+rows[2:])
    r=d['run']
    for k,v in dict(seed=329,geometry={},protected=[],weight_sha256='',weight_blob='',clip=[],lr=.03,steps=127,
                    device='cpu',torch='other',cuda='',peak=0,allocated_exit=1,error='oom',
                    order=[],swap=[],layers=[]).items():
        reject(k,settings,{**r,k:v})
    for k in ('counts','raw','adjusted','checks','passed','ratio','gains','ppl'):
        reject(k,decisions,{**r,'quality':{**r['quality'],k:None}},live)
    for k,v in dict(stage='bad',nll={}).items():
        reject(k,decisions,{**r,k:v},live)
    if not r['quality']['passed']:
        for k in ('fidelity','timing','kl'):
            reject(k,decisions,{**r,k:{}},live)
    require(len(caught)>=34,'faults')
    return caught


def verify(path):
    digest=sha(path)
    require(path.with_suffix('.sha256').read_text()==f'{digest}  {path.name}\n','seal')
    for p in ROOT.glob('*.py'):
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_bytes()))),'assert')
    d=json.loads(path.read_bytes())
    base=path.parent
    envelope(d)
    live,hz=telemetry(d['samples'])
    r=d['run']
    settings(r)
    for l,m in enumerate(r['layers']):
        check_layer(l,m,base)
    decisions(r,live)
    result=summarize(d)
    require(json.loads((base/'results.json').read_bytes())==result,'results')
    require((base/'CRYSTALLINE_STAGE1_REPORT.md').read_text()==report(result),'report')
    require(digest in (base/'run.log').read_text(),'run log')
    caught=planted(d,live)
    print('SHA256',digest)
    print(f"SEIG-5 {len(live)} samples {hz:.5f} Hz, 28 checkpoints, 0 bare asserts")
    print(f'FAULTS {len(caught)}/{len(caught)}',' '.join(caught))
    print('PASS CLOUD REPLAY',result['verdict'],result['stage'])
