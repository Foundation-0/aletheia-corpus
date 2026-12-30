"""Sample or reproduce full memory cells. Run from the project root."""
import argparse
import concurrent.futures as cf
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / '.work/bench'
RESULTS = ROOT / 'results'
OUT = RESULTS / 'bench'
PROTOCOL = 'b6d796950073b1554dbf25aa9dc8b3f84080f4122eb27f11462c7b5b2ac1a55a'
STUDY = ['144-12-12','144-12-12-r','132-2-14','144-18-10',
         '154-6-11','180-4-14','180-12-12','126-12-10','180-12-12-b']


def digest(buf):
    return hashlib.sha256(buf).hexdigest()


def instrument(cpp,work):
    """Add a write-only outcome trace to a temporary copy of the frozen sampler."""
    body = cpp.read_text()
    after = 'both+=bad[0]&&bad[1];'
    if body.count(after)!=1:
        raise ValueError('instrumentation site')
    body = body.replace(after,after+"""
            std::fputc(unsigned(bad[0]) | (unsigned(bad[1])<<1) |
                       (unsigned(ans[0][i].osd)<<2) | (unsigned(ans[1][i].osd)<<3),stderr);""")
    tmp = Path(work)/'instrumented.cpp'
    tmp.write_text('#include <cstdio>\n'+body)
    return tmp


def bitmap(raw,bit):
    out = bytearray(len(raw)//8)
    for i,value in enumerate(raw):
        if value&(1<<bit):
            out[i//8] |= 1<<(i%8)
    # Hexadecimal bit vector with optional decimal zero-run lengths.
    return re.sub('0{6,}',lambda m:'{'+str(len(m[0]))+'}',out.hex())


def sample(task):
    slug, r, u = task
    c = json.loads((RESULTS / f'codes/{slug}.json').read_bytes())
    ticks = json.loads((RESULTS / f'schedules/{slug}.json').read_bytes())['ticks']
    if r == 0:
        r = c['d']
    seed = (((1000*c['n']+c['k'])*100+len(ticks))*100+r)*10+u
    args = [c['n'],len(c['hx']),len(c['hz']),len(ticks)]
    for row in c['hx']+c['hz']:
        args.extend([len(row),*row])
    for layer in ticks:
        args.append(len(layer))
        for gate in sorted(layer):
            args.extend(gate)
    data = (' '.join(map(str,args))+'\n').encode()
    before = time.monotonic()
    run = subprocess.run([exe,str(r),str(u),'131072',str(seed)],input=data,
                         capture_output=True,check=True)
    raw = run.stdout
    obj = json.loads(raw)
    priors = obj.pop('priors')
    obj.update(code=slug,protocol_sha256=PROTOCOL,source_sha256=source,
               columns=list(map(len,priors)),
               prior_sha256=digest(json.dumps(priors,separators=(',',':')).encode()),
               input_sha256=digest(data))
    output = (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    path = OUT / f'{slug}_{r}_{u}.json'
    if config.replay or path.exists():
        if path.read_bytes() != output:
            raise ValueError(f'replay mismatch {path.name}')
    else:
        path.write_bytes(output)
    print(slug,r,u,obj['fail'],obj['osd'],round(time.monotonic()-before,2),flush=True)
    if config.replay:
        if len(run.stderr)!=131072 or max(run.stderr)>15:
            raise ValueError('trace output')
        return path.name,digest(output),[bitmap(run.stderr,b) for b in range(4)]


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('codes',nargs='*')
    p.add_argument('--cycles',default='1,3,0',help='comma-separated, use 0 for d')
    p.add_argument('--replay',action='store_true',help='regenerate all saved observations and require byte equality')
    p.add_argument('--jobs',type=int,default=6)
    p.add_argument('--scalar',action='store_true',help='disable batch extension')
    config = p.parse_args()
    if digest((ROOT/'bench/protocol.md').read_bytes()) != PROTOCOL:
        raise ValueError('protocol digest')
    cpp = ROOT/'bench/memory.cpp'
    source = digest(cpp.read_bytes())
    WORK.mkdir(exist_ok=True,parents=True)
    OUT.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        exe = str(Path(tmp)/'memory')
        if config.replay:
            cpp = instrument(cpp,tmp)
        flags = [] if config.scalar else ['-march=native']
        subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-pedantic','-O3',*flags,
                        str(cpp),'-o',exe],env=dict(os.environ,TMPDIR=tmp),check=True)
        if config.replay:
            tasks = []
            for slug in STUDY:
                distance = json.loads((RESULTS/f'codes/{slug}.json').read_bytes())['d']
                tasks.extend((slug,r,u) for r in (1,3,distance) for u in (1,2,3,5))
            tasks.sort(key=lambda t: (not (OUT/f'{t[0]}_{t[1]}_{t[2]}.json').is_file(),
                                      -t[1]*(t[2]+4)))
        else:
            circuits = config.codes or STUDY
            tasks = [(slug,r,u) for r in map(int,config.cycles.split(','))
                     for u in (5,3,2,1) for slug in circuits]
        with cf.ThreadPoolExecutor(max_workers=config.jobs) as pool:
            records = list(pool.map(sample,tasks))
        if config.replay:
            with (OUT/'outcomes.csv').open('w',newline='') as f:
                writer = csv.writer(f,lineterminator='\n')
                writer.writerow(['cell','fail_x','fail_z','osd_x','osd_z'])
                writer.writerows([name,*bits] for name,h,bits in sorted(records))
            checksums = [(name,h) for name,h,bits in records]
            checksums.append(('outcomes.csv',digest((OUT/'outcomes.csv').read_bytes())))
            (OUT/'replay.sha256').write_text(''.join(f'{h}  {name}\n' for name,h in sorted(checksums)))
