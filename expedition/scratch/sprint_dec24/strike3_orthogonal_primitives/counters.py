from common import *
import csv,shutil,subprocess,urllib.request
from pathlib import Path
import equilibrium as eq

def measure():
    # Same shapes, fresh weights. Dense operator trace is data independent.
    dev=Path('/proc/driver/nvidia/params')
    flags=[line for line in dev.read_text().splitlines() if 'Profiling' in line] if dev.exists() else []
    cap=int(next(x.split()[1] for x in Path('/proc/self/status').read_text().splitlines() if x.startswith('CapEff')),16)
    restricted=any('ProfilingAdminOnly: 1' in line for line in flags) and not (cap & (1<<21))
    ncu=shutil.which('ncu')
    if restricted and not ncu:
        emit('ncu',available=False,flags=flags,admin=False,reason='driver restricts performance counters and ncu absent')
        return
    if not ncu:
        file='nsight-compute-2024.3.2_2024.3.2.3-1_amd64.deb'
        url='https://developer.download.nvidia.com/compute/cuda/repos/ubuntu2204/x86_64/'+file
        with urllib.request.urlopen(url,timeout=25) as r,open(file,'wb') as f:
            shutil.copyfileobj(r,f)
        assert hashlib.sha256(Path(file).read_bytes()).hexdigest()=='55be38ea4f345a7a81486232e315f2a81c206d9b8d36371b5cd38ce27ee97c16'
        subprocess.run(['dpkg-deb','-x',file,'nvidia'],check=True)
        ncu=str(next(Path('nvidia/opt').rglob('ncu')).resolve())
    counters={}
    for mode in ('transformer','64'):
        cmd=[ncu,'--profile-from-start','off','--cache-control','all','--metrics','dram__bytes_read.sum,dram__bytes_write.sum',
             '--csv','--page','raw','--print-units','base',sys.executable,'counters.py',mode]
        p=subprocess.run(cmd,capture_output=True,text=True,timeout=125)
        rows=list(csv.reader(p.stdout.splitlines()))
        header=next((r for r in rows if 'dram__bytes_read.sum' in r),None)
        if p.returncode or not header:
            emit('ncu',available=False,reason=(p.stdout+p.stderr)[-750:],flags=flags)
            return
        data=[r for r in rows if len(r)==len(header) and r[0].isdigit()]
        assert data
        counters[mode]=[sum(int(row[header.index('dram__bytes_'+k+'.sum')].replace(',','')) for row in data) for k in ('read','write')]
    emit('ncu',available=True,cold_bytes=counters,ratio=sum(counters['64'])/sum(counters['transformer']))
if __name__=='__main__':
    setup(17)
    with t.no_grad():
        inp=eq.family(2048,1)[0]
        m=(eq.Fixed() if sys.argv[1]=='transformer' else eq.Eq()).to(D).eval()
        m(*inp)
        sync()
        t.cuda.cudart().cudaProfilerStart()
        m(*inp)
        sync()
        t.cuda.cudart().cudaProfilerStop()
