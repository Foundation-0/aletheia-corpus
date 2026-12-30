"""Three independent, isolated runs. No dependency on caches or solver executables."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
MODES=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
STAGES=('r4s','meta','aud','ben','form','summary')
def command(stage,folder):
    if stage=='r4s':return ['verify_sectors.py',str(folder),'4']
    if stage=='meta':return ['verify_metacyclic.py',str(folder)]
    func={'aud':'audit','ben':'benchmark','summary':'summary','form':'formal'}[stage]
    arg='Path(sys.argv[1])' if stage=='summary' else ''
    return ['-c',"from pathlib import Path;import sys,runpy;runpy.run_path('verify_codesign_exact.py')['"+func+"']("+arg+")",str(folder)]

def part(tmp,stage,j):
    target=tmp/('m'+str(j))
    target.mkdir(exist_ok=True)
    run=subprocess.run([sys.executable,*MODES[j],*command(stage,target)],cwd=ROOT,capture_output=True,check=True)
    if run.stderr:raise ValueError(run.stderr.decode())
    (tmp/(stage+str(j))).write_bytes(run.stdout)

def inventory(lines):
    # Parse each inventory line into (case, side, count, digest). The sector
    # stage prints case and side as separate tokens; the metacyclic stage
    # concatenates them into one token. Both denote the same entry.
    rows=[]
    for line in lines:
        t=line.split()
        if len(t)==4:
            rows.append(tuple(t))
        elif len(t)==3:
            name,count,digest=t
            rows.append((name[:-1],name[-1:],count,digest))
        else:
            raise ValueError('inventory line format')
    return sorted(rows)

def compare(tmp):
    # Bind both the enumerations and the results computed from them.
    aggregate=[]
    for j in range(3):
        outputs=[(tmp/(stage+str(j))).read_bytes() for stage in STAGES]
        if any(not b for b in outputs):raise ValueError('empty transcript')
        if len(outputs[0].splitlines())!=24 or len(outputs[1].splitlines())!=2:raise ValueError('inventory')
        lines=outputs[0].splitlines()+outputs[1].splitlines()
        if inventory(lines)!=inventory(outputs[-1].splitlines()[:26]):
            raise ValueError('enumeration receipt')
        aggregate.append(b''.join(outputs))
    if len(set(aggregate))!=1:raise ValueError('mode-dependent result')
    print('Modes',', '.join(' '.join(mode) for mode in MODES))
    print('PASS byte-identical transcripts',len(aggregate[0]),'bytes each')
    print('Transcript SHA256',sha256(aggregate[0]).hexdigest())
    for stage in ['summary','aud','ben','form']:
        print((tmp/(stage+'0')).read_text(),end='')

def main():
    with tempfile.TemporaryDirectory(dir=ROOT) as directory:
        tmp=Path(directory)
        with ThreadPoolExecutor(max_workers=3) as pool:
            for stage in STAGES:
                runs=[pool.submit(part,tmp,stage,i) for i in range(3)]
                for job in runs:job.result()
        compare(tmp)
if __name__=='__main__':main()
