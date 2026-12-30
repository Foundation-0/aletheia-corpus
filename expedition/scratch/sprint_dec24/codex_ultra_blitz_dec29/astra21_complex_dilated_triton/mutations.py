"""In-memory negative controls. Untouched positive controls run first.

Exercise semantic predicates directly, bypassing outer file seals for
numerical outputs, decisions, and tables. Source and design edits are
separately rejected by their registered hashes. No GPU code is imported.
"""
from collections import Counter
import copy
import csv
import json
import math
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_astra21_audit as audit


def exercise():
    _,tables,truth=audit.evaluate()
    rejected={}
    survivors=[]
    def attack(family,ident,validator,*args):
        name=f'{family}/{ident}'
        if name in rejected or name in survivors:
            raise RuntimeError('duplicate attack')
        try:
            validator(*args)
        except audit.Invalid as exc:
            rejected[name]=str(exc)
        else:
            survivors.append(name)

    # Change actual kernel text in memory. The trusted run metadata binds it.
    path='triton_complex_dilated_scan.py'
    source=audit.raw(path).decode()
    sha=audit.read('NUM.2.run.json')['source'][path]
    edits=[('wi = -wi','wi = wi'),('idx + d if REV','idx - d if REV'),
           ('zr*xr + zi*xi','zr*xr - zi*xi'),('zi*xr - zr*xi','zi*xr + zr*xi'),
           ('-ci,ai','ci,ai'),('wr*a - wi*b','wr*a + wi*b'),
           ('wi*a + wr*b','wi*a - wr*b'),('POS % d','(POS + 1) % d'),
           ('POS % d','(POS - 1) % d'),('k + CAP','k + CAP + 1')]
    for j,(before,after) in enumerate(edits):
        edited=source.replace(before,after,1)
        if source==edited:
            raise RuntimeError(before)
        compile(edited,path,'exec')
        attack('source',j,audit.pin,edited.encode(),sha)

    # Simulate numerical bugs without recompiling or editing the evidence.
    with np.load(audit.HERE/'scan_arrays.npz') as arrays:
        for i,row in enumerate(audit.read('CPU_REPLAY.json')):
            if 'dense_rel' not in row:
                continue
            t,d=row['t'],row['delays'][0]
            tag=f'{t}.{d}'
            out=arrays['out'+str(i)]
            ring=arrays['ring'+str(i)]
            ref,fifo=audit.cpu_system(t,(d,d),False)
            tail=(ref,fifo,arrays['dense'+str(i)])
            audit.compare_case(row,out,ring,*tail)
            bad=out.copy()
            bad[0,:,:,1]*=-1
            attack('imaginary_sign',tag,audit.compare_case,row,bad,ring,*tail)
            # Omit conjugation of the previous state in the weight VJP.
            bad=out.copy()
            dv=ref[1,:,:,0]+1j*ref[1,:,:,1]
            z=ref[0,:,:,0]+1j*ref[0,:,:,1]
            wrong=dv[:,d:]*z[:,:-d]
            bad[2,:,d:,0]=wrong.real
            bad[2,:,d:,1]=wrong.imag
            attack('missing_conjugate',tag,audit.compare_case,row,bad,ring,*tail)
            # A ring with an extra slot now implements delay d+1.
            random=np.random.default_rng(210000+100*t+d)
            v=random.uniform(-.2,.2,(4,t,2)).astype('f')
            radius=random.uniform(.05,.999,(4,t))
            angle=random.uniform(-np.pi,np.pi,(4,t))
            angle[-1]=np.pi/16
            radius[-1]=.999
            coeff=(radius*np.exp(1j*angle)).astype('complex64')
            shifted=v[...,0]+1j*v[...,1]
            for k in range(d+1,t):
                shifted[:,k]+=coeff[:,k]*shifted[:,k-d-1]
            attack('ring_off_by_one',tag,audit.compare_case,row,out,
                   np.stack([shifted.real,shifted.imag],-1),*tail)

    for file,expected in zip(['E_WIKI.csv','DECODE.csv','E_OSC.csv'],tables):
        with (audit.HERE/file).open(newline='') as f:
            observations=list(csv.DictReader(f))
        for j,(actual,wanted) in enumerate(zip(observations,expected)):
            audit.check_row(actual,wanted)
            cols=[k for k in actual if k not in ['key','arm','initial','embedding','batches','final']]
            col=cols[j%len(cols)]
            mutated=actual.copy()
            original=actual[col]
            mutated[col]=str(int(original)+1) if original.isdigit() else str(math.nextafter(float(original),math.inf))
            attack('csv',f'{file}.{j}.{col}',audit.check_row,mutated,wanted)

    def paths(node,trail=()):
        if type(node)==bool:
            yield trail
        elif type(node)==dict:
            for k,x in node.items():
                yield from paths(x,trail+(k,))
    for path in paths(truth):
        doc=copy.deepcopy(truth)
        cursor=doc
        for key in path[:-1]:
            cursor=cursor[key]
        cursor[path[-1]]=not cursor[path[-1]]
        attack('verdict','.'.join(path),audit.verdict_check,doc,truth)
    original=audit.raw('PREREGISTRATION.json')
    for j,(before,after) in enumerate([('21017','21018'),('21043','21044'),('21089','21090'),
            ('1e-5','1e-3'),('1e-4','1e-2'),('595968','595969'),('604192','604193'),
            ('128,','127,'),('SHA','sha'),('0.65','0.06'),('1%','2%'),('100%','95%'),
            ('8192','8191'),('2048','4096'),('10000','10001'),('32 bytes','31 bytes')]):
        changed=original.replace(before.encode(),after.encode(),1)
        if changed!=original:
            json.loads(changed)
            attack('registration',j,audit.registration,changed)
    count=len(rejected)+len(survivors)
    if survivors or count<100:
        raise RuntimeError((count,survivors))
    return dict(count=count,killed=len(rejected),survivors=survivors,
                families=dict(Counter(k.split('/')[0] for k in rejected)),reasons=rejected)


if __name__=='__main__':
    print(json.dumps(exercise(),sort_keys=True))
