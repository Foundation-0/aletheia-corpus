"""Stdlib-only verification of the hard-stop record. Never initializes CUDA."""
import ast
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from gates import prior, quality, ALL
from partition_and_nulls import SpecError, require, paired_arm_order, verify_geometry
from sensors import Controller, interlock, PERIOD, HW_FAULT

TRACE=Path('replay_crystalline_s1.json')
SHA='b47d30b6097128448dd51d304f17b6fb430189caf9c7a91f64c25545c598211c'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sources(d):
    require(sha(TRACE)==SHA and TRACE.with_suffix('.sha256').read_text()==f'{SHA}  {TRACE.name}\n','trace')
    require(sha('run.log')=='7507edaa084b98ced90192bb5605ec8f07485482b0b7849fbf65e6dd1ba1e413','log')
    require(sha('cooldown.csv')=='153d0b58c17d39de61d17c54f6fb61fa6548f59eb083c3618ee1baecff4fda04','cooldown')
    require(d['freeze']==Path('freeze.sha256').read_text(),'freeze')
    for line in d['freeze'].splitlines():
        digest,name=line.split('  ',1)
        require(sha(name)==digest,'changed source '+name)
    require(sha('manifest_b.json')=='afad53febf8ec0b6d1fc817f1fc36052d1bf88e25444041368e2c7e0bc191fd4','manifest')
    for p in ROOT.glob('*.py'):
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_bytes()))),'assert '+str(p))
    require(d['track_a']==prior()==[[106,102,48],[79,88,89]],'prior')
    require(verify_geometry()['deleted_params']==294912000,'geometry')


def envelope(d):
    require(set(d)==set('schema track_a host_kib freeze samples faults rc offline cloud_usd watch post_mib post_c elapsed_s'.split()),
            'missing or invented field')
    require(d['schema']=='LPI328B.1' and d['offline'] is True and d['cloud_usd']==0,'offline')
    require(d['host_kib']>=12*2**20 and d['watch']&8,'guard')
    require(d['rc'] is None and len(d['faults'])==1 and 0<=d['post_mib']<50,'hard stop')
    require(0<d['elapsed_s']<=2700 and 0<d['post_c']<78,'exit')
    require(len(d['samples'])==433,'sample count')


def telemetry(rows):
    require(rows[0]['gpu_c']<=60 and rows[0]['vram_mib']<50 and rows[0]['util']==0,'preflight')
    ctrl=Controller()
    last=None
    paused=False
    for row in rows:
        if last is not None:
            require(0<row['ns']-last<3*PERIOD,'timestamp')
        require(row['events']==0 and not row['throttle']&0xc8,'NVML')
        require(0<row['gpu_c'] and 0<=row['vram_mib']<=7680 and 0<=row['util']<=100,'range')
        require(row['ns']<=row['power_ns']<=row['rapl_ns'],'sensor order')
        last=row['ns']
        paused=row['gpu_c']>=78 or (paused and row['gpu_c']>75)
        require(row['paused'] is paused,'thermal pause')
        require((row['action'],row['state'])==ctrl.update(row),'SEIG-5')
    hz=1e9*(len(rows)-1)/(last-rows[0]['ns'])
    require(19.9<hz<20.1,'sample rate')
    return hz


def terminal(s,rows,elapsed):
    require(set(s)==set('ns gpu_c throttle vram_mib util events'.split()),'terminal fields')
    require(0<s['ns']-rows[-1]['ns']<3*PERIOD and (s['ns']-rows[0]['ns'])/1e9<elapsed,'terminal timestamp')
    require(0<s['gpu_c']<78 and 0<=s['vram_mib']<=7680 and 0<=s['util']<=100,'terminal range')
    require(HW_FAULT==0xc8 and s['events']==0 and s['throttle']&HW_FAULT==0x48,'terminal reason')
    try:
        interlock(s)
    except RuntimeError as exc:
        require(str(exc)=='GPU interlock '+str(s),'interlock exception')
    else:
        raise SpecError('missed stop')


def evidence(d):
    log=Path('run.log').read_text()
    msg=ast.literal_eval(d['faults'][0].removeprefix('RuntimeError(').removesuffix(')'))
    require(msg.startswith('GPU interlock ') and log.endswith('RuntimeError: '+msg+'\n'),'exception')
    s=ast.literal_eval(msg.removeprefix('GPU interlock '))
    terminal(s,d['samples'],d['elapsed_s'])
    require(f"exit {d['post_mib']}, {d['post_c']} None {d['elapsed_s']}" in log,'exit evidence')
    completed=re.findall(r'^layer (\d+) V5 matches (\d+) s ',log,flags=re.M)
    require(completed==[('0','7'),('1','7')] and 'scoring' not in log and 'quality' not in log,'phase')
    _,device,c,mib,util,bits=Path('cooldown.csv').read_text().strip().split(', ')
    require('3080' in device and device in log and int(c)<=60 and int(mib)<50 and int(util)==0
            and not int(bits,16)&0xc8,'cooldown')
    return s


def planted(d,trip):
    # Inject into decoded data, so checks must detect semantics independent of the outer SHA.
    rows=d['samples']
    detected=[]
    def reject(label,fn,*args):
        try:
            fn(*args)
        except SpecError:
            detected.append(label)
        else:
            raise SpecError('missed fault '+label)
    for k,v in dict(schema='other',offline=False,cloud_usd=40,host_kib=12*2**20-1,
                    watch=0,rc=0,faults=[],post_mib=50,post_c=0,elapsed_s=2701,
                    samples=rows[:-1],run={'allocated_exit':0},quality={},timing={}).items():
        reject(k,envelope,{**d,k:v})
    for k,v in dict(gpu_c=61,util=1,vram_mib=50,events=1,throttle=8,paused=True,
                    action=25,state={},power_ns=0).items():
        reject('initial_'+k,telemetry,[{**rows[0],k:v}]+rows[1:])
    for k,v in dict(ns=rows[0]['ns'],throttle=128,vram_mib=7681,events=1,gpu_c=78).items():
        reject('mid_'+k,telemetry,[rows[0],{**rows[1],k:v}]+rows[2:])
    for k,v in dict(ns=rows[-1]['ns'],gpu_c=0,vram_mib=7681,events=1,throttle=4,util=101).items():
        reject('trip_'+k,terminal,{**trip,k:v},rows,d['elapsed_s'])
    require(len(detected)>=20,'fault count')
    return detected


def synthetic_checks():
    for j in range(64):
        expected=('B','fixed') if j.bit_count()%2 else ('fixed','B')
        require(paired_arm_order(j,('fixed','B'))==expected,'parity')
    # Synthetic boundary cases exercise the locked statistics without test data.
    for wins in (336,337):
        rows={k:[2.]*604 for k in ALL}
        rows['null_memoryless']=[2.1]*wins+[1.99]*(600-wins)+[2.]*4
        q=quality(rows,prior())
        expected=Fraction(6*sum(math.comb(600,j) for j in range(601-wins)),2**600)
        require(Fraction(q['adjusted'][2])==expected and q['checks']['holm_memoryless']==(wins==337),'Holm')
        require(q['counts'][1]==[0,0,600] and not q['passed'],'all ties')


def main():
    require(os.getenv('CUDA_VISIBLE_DEVICES')=='' and os.getenv('HF_HUB_OFFLINE')=='1','offline CPU')
    if len(sys.argv)==2:
        from verify_cloud import verify
        synthetic_checks()
        return verify(Path(sys.argv[1]))
    require(len(sys.argv)==1,"expected one replay path")
    d=json.loads(TRACE.read_bytes())
    sources(d)
    envelope(d)
    rows=d['samples']
    hz=telemetry(rows)
    trip=evidence(d)
    synthetic_checks()
    detected=planted(d,trip)
    print('SHA256',SHA)
    print(f"SEIG-5 {len(rows)} + terminal, {hz:.5f} Hz, peak sampled {max(r['vram_mib'] for r in rows+[trip]):.4f} MiB")
    print(f"Hard stop {trip['throttle']:#04x} & 0xc8 = {trip['throttle']&0xc8:#04x} at {trip['gpu_c']} C, post {d['post_mib']} MiB")
    print('Exit allocation unavailable. No quality, fidelity, timing or cloud spend.')
    print('Assert=0 synthetic Holm and parity OK')
    print(f'FAULTS {len(detected)}/{len(detected)}',' '.join(detected))
    print('PASS ABORT REPLAY | LPI-328B STAGE1 HARDWARE_STOP')


if __name__=='__main__':
    main()
